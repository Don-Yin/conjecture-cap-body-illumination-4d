#!/usr/bin/env bash
# Rebuild one checkout of this repository on a fresh Linux machine and recheck it:
# pinned Lean and Mathlib, every module compiled here without a warning, the committed
# axiom report and frame-mixture audits reproduced, every module replayed through the
# kernel, then the checks without Lean.
#   EXPECT_SHA=<commit> bash verify.sh <checkout>
set -euo pipefail
die() { echo "::error::$*" >&2; exit 1; }
subject=$(cd "$1" && pwd)
work=$(mktemp -d "${RUNNER_TEMP:-/tmp}/verify.XXXXXX")

[ "$(git -C "$subject" rev-parse HEAD)" = "${EXPECT_SHA:?}" ] || die "the checkout is not at $EXPECT_SHA"
[ -z "$(git -C "$subject" status --porcelain --ignored)" ] || die "the checkout is not pristine"

# The frame-mixture proof and its two audits date from v1.3.0. The v1.2.0 release, frozen
# at this commit, is the only tree checked without them.
frames=true
[ "$EXPECT_SHA" != 0e30b3ad2dba56747e82afa7fd17cbbed4418ee9 ] || frames=false

# The run writes about 12 GiB. Only GitHub's own disposable Ubuntu image may make room,
# by deleting two preinstalled SDKs it never uses; any other machine stops here.
need=13000
free() { df -Pm "$work" | awk 'NR == 2 { print $4 }'; }
if [ "$(free)" -lt "$need" ]; then
  if [ "${GITHUB_ACTIONS:-}" = true ] && [ "${RUNNER_OS:-}" = Linux ] \
    && [ "${RUNNER_ENVIRONMENT:-}" = github-hosted ] && grep -qx 'ID=ubuntu' /etc/os-release; then
    sudo rm -rf /usr/local/lib/android /usr/share/dotnet
  fi
  [ "$(free)" -ge "$need" ] || die "$need MiB of free disk are needed, $(free) MiB are available"
fi

# Lean, from the release archive pinned by SHA-256.
case $(uname -m) in
  x86_64) archive=lean-4.33.1-linux sum=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235 ;;
  aarch64) archive=lean-4.33.1-linux_aarch64 sum=f7353a8b2a8741c84558523e450556f9a1c45e3cafcf54399ce68c6a24c55f07 ;;
  *) die "no pinned Lean archive for $(uname -m)" ;;
esac
[ "$(cat "$subject/lean/lean-toolchain")" = leanprover/lean4:v4.33.1 ] || die "lean/lean-toolchain is not Lean 4.33.1"
curl -fsSL --retry 5 --retry-all-errors -o "$work/lean.tar.zst" \
  "https://github.com/leanprover/lean4/releases/download/v4.33.1/$archive.tar.zst"
echo "$sum  $work/lean.tar.zst" | sha256sum -c -
mkdir "$work/lean"
tar --zstd -xf "$work/lean.tar.zst" -C "$work/lean" --strip-components=1
rm "$work/lean.tar.zst"
export PATH="$work/lean/bin:$PATH"
lean --version

# Mathlib and its dependencies at the commits fixed by the manifest. Their compiled
# files come from the public Mathlib cache, and none may be left to build.
cd "$subject/lean"
echo "7420d4b7944b50b4bf486534004aa81b37def33b9bbe3a43b37695b14855b1d4  lake-manifest.json" | sha256sum -c -
lake exe cache get
lake build --no-build Mathlib

# Every tracked module is compiled in this run, none with a warning, and nothing else is.
git ls-files '*.lean' | sed 's/\.lean$//; s|/|.|g' | LC_ALL=C sort > "$work/modules"
LEAN_NUM_THREADS=1 lake build --wfail 2>&1 | tee "$work/build.log"
sed -nE 's#^[^ ]+ \[[0-9]+/[0-9]+\] Built ([^ ]+).*#\1#p' "$work/build.log" | LC_ALL=C sort > "$work/built"
diff "$work/modules" "$work/built" || die "the modules compiled here are not exactly the tracked sources"

# The fresh axiom report is the committed one and names only the three standard axioms.
reported=(CapBody/Audit.lean CapBody/TenDirections.lean)
if $frames; then reported+=(CapBody/TwoFrameAssembly.lean); fi
for file in "${reported[@]}"; do LEAN_NUM_THREADS=1 lake env lean "$file"; done > "$work/axioms.log"
diff ../docs/verification/axioms.log "$work/axioms.log" || die "the axiom report differs from docs/verification/axioms.log"
standard='(propext|Classical\.choice|Quot\.sound)'
if tr -s '\n ' ' ' < "$work/axioms.log" | grep -oE 'axioms: \[[^]]*\]' | grep -vxE "axioms: \[$standard(, $standard)*\]"; then
  die "the axiom report names an axiom other than propext, Classical.choice, Quot.sound"
fi

if $frames; then
  # The frame-mixture theorem states the target, written out with Mathlib's own notions.
  # No table row and no earlier ten-direction theorem is among the constants its proof
  # depends on, and the same detectors reject the table proof. Lean stops at the first
  # failed check. The fresh output of both audits is the committed one.
  LEAN_NUM_THREADS=1 lake env lean TwoFrameGeometryAudit.lean > "$work/two-frame-geometry-audit.log"
  LEAN_NUM_THREADS=1 lake env lean BoundaryAudit.lean > "$work/boundary-audit.log"
  for log in two-frame-geometry-audit boundary-audit; do
    diff "../docs/verification/$log.log" "$work/$log.log" || die "the audit differs from docs/verification/$log.log"
  done
  theorem='CapBody\.TwoFrames\.ten_directions_frame_mixture'
  grep -E "^(negative control: |statement: $theorem : |axioms of $theorem: )" \
    "$work/two-frame-geometry-audit.log" > "$work/verdict" || true
  cat "$work/verdict"
  [ "$(wc -l < "$work/verdict")" -eq 3 ] || die "the audit lacks its negative control, its statement or its axiom list"
  # The fourteen modules of that proof use no keyword that bypasses the kernel or adds an
  # assumption. The scan passes only with grep status 1: every file was read and no line
  # was selected.
  git ls-files 'CapBody/TwoFrame*' 'CapBody/LargeCap*' CapBody/DelsarteNine.lean > "$work/scanned"
  [ "$(wc -l < "$work/scanned")" -eq 14 ] || die "the frame-mixture proof no longer has fourteen modules"
  scan=0
  # shellcheck disable=SC2046
  grep -nE '(^|[^[:alnum:]_])(sorry|admit|native_decide|unsafe|extern|implemented_by|axiom)([^[:alnum:]_]|$)' \
    $(cat "$work/scanned") || scan=$?
  [ "$scan" -eq 1 ] || die "the source scan selected a line or failed (grep status $scan)"
fi

# The kernel accepts every module again.
# shellcheck disable=SC2046
LEAN_NUM_THREADS=1 lake env leanchecker -v $(cut -d. -f1 "$work/modules" | LC_ALL=C sort -u) > "$work/kernel.log"
sed 's/^replaying //' "$work/kernel.log" | LC_ALL=C sort > "$work/replayed"
diff "$work/modules" "$work/replayed" || die "the kernel replay did not cover exactly the tracked sources"
sed 's/^replaying //' ../docs/verification/kernel-replay.log | LC_ALL=C sort | diff - "$work/replayed" \
  || die "the replayed modules differ from docs/verification/kernel-replay.log"

# Checks that do not use Lean.
cd "$subject"
export PYTHONDONTWRITEBYTECODE=1
# python-flint and scipy as pinned in scripts/requirements.txt, plus numpy for scipy:
# CPython 3.12 Linux wheels for x86_64 and aarch64, each checked against its SHA-256.
grep -E '^[a-z-]+==' scripts/requirements.txt | diff - <(printf 'python-flint==0.9.0\nscipy==1.18.1\n') \
  || die "scripts/requirements.txt no longer matches the wheels pinned here"
python3 -m venv "$work/venv"
"$work/venv/bin/pip" install --disable-pip-version-check --no-deps --require-hashes --only-binary :all: -r /dev/stdin << 'WHEELS'
python-flint==0.9.0 --hash=sha256:376b88cacd30612479e839ffdba887599d3f9c8c0e214852bf80bb2b194e4d76 --hash=sha256:0e681705564a22367def0e026185af43783fd466839493baf7bc21c9e506bf15
scipy==1.18.1 --hash=sha256:f55fa87b6c612ecd6b058f167c53231b1d14e412efe361d3d6e38b3631c73218 --hash=sha256:3c085faa2cfa879c5141df483f836f4d691045a078224a670fa570fa01612d89
numpy==2.5.5 --hash=sha256:704d819265e5d1064d932968e9ee85fff2103ccc78c05b878c06943ba27b8507 --hash=sha256:a0750f2156d53446caca85663d0b65d67214e1664b9050454a731ea1418d176a
WHEELS
py=$work/venv/bin/python
# Hand proof: interval check of the frame mixture at 128 and 256 bits.
"$py" scripts/check-frame-mixture.py | diff docs/verification/frame-mixture.log - \
  || die "the frame-mixture check differs from docs/verification/frame-mixture.log"
# The coefficient table, regenerated at two precisions.
"$py" scripts/regenerate.py "$work/table"
cmp "$work/table/coefficients.csv" certificates/coefficients.csv
cmp "$work/table/Numbers.lean" lean/CapBody/Numbers.lean
# Separate quadrature of the Lean literals; two corrupted copies must be rejected.
"$py" scripts/test_certificate.py
grep -E '^[0-9a-f]{64}  ' docs/verification/regeneration.log | sha256sum -c -

[ -z "$(git -C "$subject" status --porcelain)" ] || die "the run changed tracked files"
echo "verified $EXPECT_SHA"

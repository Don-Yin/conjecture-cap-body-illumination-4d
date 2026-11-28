"""Regenerate and cross-check the cap coefficient tables in a chosen directory."""

import argparse
import logging
import os
from pathlib import Path


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
        os.environ[key] = "1"
    from capbody.audit import emit

    logging.basicConfig(level=logging.INFO, format="%(message)s")
    emit(args.output, Path(__file__).resolve().parents[1] / "lean/CapBody/Numbers.lean")


if __name__ == "__main__":
    main()

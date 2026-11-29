# Ten directions without the coefficient table

Choose **one** set of lights: the five unit vertex vectors of a regular simplex centered at the origin (each distinct pair has inner product $-1/4$) with probability $5/6$, or the eight signed coordinate vectors with probability $1/6$. Rotate the chosen set uniformly and add one inward radial direction per missed tip. The point of the choice is to average the **number of initial lights as well as the number of misses**, not to use both sets at once.

This is a hand proof for the same convex union of a ball and finitely many spikes as the [table proof](proof.md). It uses the rotation, spherical cap intersections and patching argument of [Arman, Kaire and Prymak, Proposition 4, Lemmas 5–7 and §3](https://arxiv.org/html/2510.25968v3). Their §3 takes a union with fixed frame counts; Theorem 1 gives eleven in dimension four. The argument here needs neither the 73-row table nor Lean. Since v1.3.0 [Lean checks it as well](#what-lean-checks).

## What one missed tip costs

Discard spikes contained in other spikes. For each remaining tip $p$, its open base cap has center $p/\lVert p\rVert$ and radius $r=\arccos(1/\lVert p\rVert)$. The [separation argument](proof.md#from-the-boundary-to-finitely-many-strict-tests) gives disjoint open caps, so their normalized areas $A(r)$ on $S^3$ sum to at most one. A ray from $p$ enters the open ball if its direction lies in the **open** cap of radius $\pi/2-r$ about $-p/\lVert p\rVert$. Both sets of initial directions span all of space by positive combinations, so they give an inward ray at every point of the unit sphere. Hitting each tip then lights the whole boundary by convexity. Tangency alone is not a hit.

Set $\tau=\tfrac12\arccos(1/8)$. We show that at most nine radii are at least $\tau$, and that for each tip

$$
\Pr(\mathrm{miss})\le \tfrac{27}{5} A(r)+\tfrac1{100}\mathbf1_{r\ge\tau}.
\tag{1}
$$

Summing (1) over the actual tips gives an expected total of at most

$$
\tfrac56\cdot5+\tfrac16\cdot8+\tfrac{27}{5}+\tfrac9{100}=\tfrac{1099}{100}<11.
$$

The total is an integer, so some choice uses at most ten directions. This needs no independence between tips and does not prove nine directions suffice.

## Why there are at most nine large caps

Their centers $x_i$ are unit vectors with $\langle x_i,x_j\rangle\le\cos(2\tau)=1/8$ for $i\ne j$. [Bachoc and Vallentin, Theorem 1.1](https://arxiv.org/html/0708.3947v2#S1.Thmdefi1) already rule out ten: among ten points on $S^3$ some inner product is at least $1/6$. Alternatively, here is a small certificate by the [Delsarte–Goethals–Seidel spherical code method](https://doi.org/10.1007/BF03187604).

Write $U_0=1$, $U_1=2t$, $U_2=4t^2-1$, $U_3=8t^3-4t$. The polynomial

$$
f(t)=(t+3/4)^2(t-1/8)=\tfrac{35}{128}U_0+\tfrac7{16}U_1+\tfrac{11}{32}U_2+\tfrac18U_3
$$

is nonpositive off the diagonal of the center Gram matrix. Each matrix with entries $U_j(\langle x_i,x_h\rangle)$ is positive semidefinite. For $j=1,2,3$ these are respectively $2,4,8$ times Gram matrices of $x$, $x\otimes x-I/4$ and the tensor with entries $x_a x_b x_c-(x_a\delta_{bc}+x_b\delta_{ac}+x_c\delta_{ab})/6$. The last tensor has inner product $t^3-t/2$. Summing over all ordered pairs gives $(35/128)N^2\le N f(1)=(343/128)N$. Thus $N\le49/5<10$ when $N>0$.

## Bounding the miss probability

A fixed tip sees a uniform target on $S^3$ in the rotated coordinates. For each frame, let $n$ count directions, $p$ count non-antipodal pairs, $\beta$ be half their common separation and $\psi$ be a clipping radius. Shrink the hit caps to $y=\min(\pi/2-r,\psi)$. Two-term inclusion–exclusion bounds the miss probability by $M_n=1-n A(y)+p H(y,\beta)$, where $H$ is the area of one lens. Antipodal caps do not overlap. The guaranteed hits below follow from the centered inradii of the frames' convex hulls. The strict tests in the last column guarantee a direction inside the **open** hit cap. At equality a boundary direction can be tangent, so we use the inclusion–exclusion bound at that endpoint.

| Frame | $n$ | $p$ | $b=\tan\beta$ | $\tan\psi$ | Set $M_n=0$ if |
|---|---:|---:|---:|---:|---|
| Regular simplex | 5 | 10 | $\sqrt{5/3}$ | $5/2$ | $\sin r<1/4$ |
| Signed axes | 8 | 24 | $1$ | $7/5$ | $\sin r<1/2$ |

The projection of $S^3$ onto the plane of two cap centers is uniform on the unit disk ([derivation](proof.md#where-the-spherical-formulas-come-from)). Set $a=\tan y$. The cap area satisfies $\pi A(y)=\arctan a-a/(1+a^2)$. The lens has zero area when $a\le b$. When $a>b$,

$$
\pi H(y,\beta)=\arctan a-\arctan b-\frac{a-b}{1+a^2}.
$$

Indeed, for $y>\beta$ the lens cuts an arc of width $2(\arccos(\cos y/\rho)-\beta)$ on each disk circle $\cos y/\cos\beta\le\rho\le1$; integrate that width with weight $\rho/\pi$ in $\rho$. Null cap boundaries do not alter the probabilities.

## Three inequalities check (1) by hand

Put $t=\tan r$, $D=\pi[(5M_5+M_8)/6-(27/5)A(r)-\mathbf1_{r\ge\tau}/100]$. We need $D\le0$. The eight intervals in $t$ have endpoints

$$
0,\quad1/\sqrt{15},\quad2/5,\quad1/\sqrt3,\quad5/7,\quad\sqrt{3/5},\quad\sqrt7/3,\quad1,\quad+\infty.
$$

On each interval, differentiation gives $D'(r)=2Q(t)/(1+t^2)$ with $Q(t)=-(27/5)t^2+Gt+L$. Only varying hit caps contribute: a frame of probability $q$ contributes $qhb$ to $G$ and $q(n-h)$ to $L$, with $h=p$ for overlapping pairs and $h=0$ otherwise. Set $g=(25/3)\sqrt{5/3}$. The eight pairs $(G,L)$ in order are

$$
(0,0),\ (0,0),\ (g,-25/6),\ (g,-25/6),\ (g+4,-41/6),\ (4,3/2),\ (4,3/2),\ (0,11/2).
$$

The first two pieces decrease. On the third, $Q$ increases, so $D$ has no interior maximum. On pieces four through seven, $Q$ is at least $1/10$ at both ends by substitution, hence positive throughout by concavity. At each coverage threshold the right-hand piece applies, including equality. The previous miss bound was zero; the new upper bound is nonnegative because it bounds an actual probability. The overlap and clipping transitions are continuous. At $t=\sqrt7/3$ the indicator includes equality, so $D$ drops by $\pi/100$ at the endpoint itself; the value just to its left must be checked separately. The last piece increases up to $t=\sqrt{55/54}$ and then decreases. Besides $D(0)=0$, this leaves just three values:

1. **Just above $t=1/\sqrt{15}$.** With $\alpha=\arcsin(1/4)$, $\delta=\arctan(2/5)$ and $b=\sqrt{5/3}$, substitution gives $D=(5/6)[\pi-5\delta-5\alpha+(40b-50)/29]-(27/5)(\alpha-\sqrt{15}/16)$. Use $\pi<22/7$, $\delta>0.38$ (four terms of its alternating series), $\alpha>1/4$, $b<1.291$ and $\sqrt{15}<3.874$. Then $D<-0.00135$.
2. **Just below $t=\sqrt7/3$.** Here $\sin\tau=\sqrt7/4$ and $\cos\tau=3/4$. Set $e=\pi/4-\tau=\arctan(8-3\sqrt7)\le8-3\sqrt7$. Substitution gives $D=7/4-69\pi/40+(39/10)e+207\sqrt7/160\le659/20-333\sqrt7/32-69\pi/40<-0.00157$.
3. **At $t=\sqrt{55/54}$.** Write $\arctan t=\pi/4+\arctan d$ with $d=109-2\sqrt{2970}$. Here $D=(\sqrt{2970}+\arctan d)/10-347\pi/200\le(109-\sqrt{2970})/10-347\pi/200<-0.00042$.

The last two comparisons use only $\sqrt7>2.64575$, $\sqrt{2970}>54.4977$ and $\pi>3.14159$. Squaring checks the radical bounds; the alternating series in $\pi=16\arctan(1/5)-4\arctan(1/239)$ suffices for both bounds on $\pi$. This proves (1) for all radii.

The optional [Arb checker](../scripts/check-frame-mixture.py) takes both ends of every piece and the larger root of $Q$ if it is interior. [Replay its eight bounds](reproduction.md#cross-check-the-hand-proof); it reads no coefficient table, does not sample radii and is not a premise of the hand proof.

## What Lean checks

[`ten_directions_frame_mixture`](../lean/CapBody/TwoFrameAssembly.lean) proves the target of the [table proof](proof.md#what-lean-checks) by this argument and has no hypotheses. The Arb checker is not an input.

| Step | Lean |
| --- | --- |
| At most nine large caps, equality at the cutoff included | The cubic certificate: [`card_le_nine`](../lean/CapBody/DelsarteNine.lean), [`large_tips_card`](../lean/CapBody/LargeCap.lean) |
| The miss bounds $M_5$ and $M_8$ | [`bonferroni_offDiag`](../lean/CapBody/TwoFrameGeometry/Bonferroni.lean), [`pair_lens_law`](../lean/CapBody/TwoFrameGeometry/PairLens.lean), [`frame_miss_le`](../lean/CapBody/TwoFrameGeometry/MissBound.lean), [`simplex_miss_le`, `axes_miss_le`](../lean/CapBody/TwoFrameGeometry/Frames.lean) |
| Inequality (1) for every radius | [`scalar_budget`](../lean/CapBody/TwoFrameScalar.lean) |
| Expected total at most $1099/100$ | [`mixture_budget`](../lean/CapBody/LargeCapBudget.lean), [`mixture_total`](../lean/CapBody/TwoFrameGeometry.lean) |
| One frame in one orientation needs at most ten directions | [`expected_frameMisses`, `patch_frame`, `ten_of_frame_mixture`](../lean/CapBody/TwoFrameGeometry/Patch.lean) |

Lean proves (1) piece by piece from monotonicity, convexity and rational bounds on the constants; it samples no radius. [`scalar_budget_closed`](../lean/CapBody/TwoFrameScalar.lean) gives it on the closed range $0\le r\le\pi/2$ with the charge of $1/100$ only strictly above $\tau$. At equality in the tests $\sin r<1/4$ and $\sin r<1/2$ a hit is no longer guaranteed: [`simplex_threshold_sharp` and `axes_threshold_sharp`](../lean/CapBody/TwoFrameGeometry/Checks.lean) exhibit a target in no open hit cap. For the packing bound Lean uses the cubic certificate alone. [Two audits](reproduction.md#audit-the-frame-mixture-proof) confirm that the proof depends on no row of the 73-row table and on no theorem of the table proof that concludes ten directions.

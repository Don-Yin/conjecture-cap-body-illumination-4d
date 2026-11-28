# The table proof: five initial directions and at most five more

This is the route formalized in Lean. The [hand proof](frame-mixture.md) chooses between two frames instead and uses no table.

Let $B$ be the closed unit ball in $\mathbb R^4$. A spike is the convex hull of $B$ and one point $p$ outside it. The target is a **convex union** of $B$ and finitely many such spikes. It is not the convex hull of an arbitrary list of apices. A unit vector illuminates a boundary point if its ray from that point enters the **interior** of the body. The ten directions may repeat. There is no symmetry assumption and no matching lower bound here.

| Step | Evidence |
| --- | --- |
| Remove redundant spikes; obtain angular separation, including tangency | [`normalized_presentation`](../lean/CapBody/Normalization.lean), [`center_separation`](../lean/CapBody/Radii.lean) |
| Strict hits and inward hemispheres suffice for the whole frontier | [`apexHit_illuminates`, `illuminate_body`](../lean/CapBody/Spikes.lean) |
| Use one orientation of five simplex directions; identify and patch its misses | [`simplex_cover`](../lean/CapBody/Simplex.lean), [`quaternion_orbit`](../lean/CapBody/RandomFrame.lean), [`miss_iff`, `patch_rotation`](../lean/CapBody/RandomReduction.lean) |
| Bound the chance of missing a single spike | [`miss_upper`](../lean/CapBody/SphereAnalysis.lean): two-term inclusion–exclusion, given the spherical integration laws below |
| Bound the sum of packing costs and apply both budgets to the same spikes | [`pointwiseGauge`](../lean/CapBody/Packing.lean), [`meanPacking`](../lean/CapBody/Mean.lean), [`region_budget`](../lean/CapBody/Bridge.lean) |
| Check the mesh and rational prices; pass from mean to existence | [`meshCoverage`, `packingDual`](../lean/CapBody/Dual.lean), [`existsAtMostFive`](../lean/CapBody/Angular.lean) |

## From the boundary to finitely many strict tests

For a spike with apex $p$, write $x=p/\lVert p\rVert$ and $r=\arccos(1/\lVert p\rVert)$. Its open base cap consists of unit normals $z$ with $\langle z,p\rangle>1$: the apex beats the whole ball in those directions. Distinct generators need not have disjoint open caps: the spike at $2e$ is contained in the one at $3e$ for every unit $e$. Simply removing duplicate points would not fix this.

Why can we nevertheless impose disjointness? If a supporting plane lies strictly above the unit ball, its face consists only of listed apices: any convex combination involving the ball with positive weight has smaller support value. A convex face contained in a finite set cannot contain two distinct apices. Thus on the connected cone of normals seeing any given apex there is a unique maximizing apex, locally constant and hence constant. Separation shows that the winning spike contains the given spike. Keeping just the winners preserves the body and makes the open base caps pairwise disjoint. The segment joining two retained apices must meet the **closed** ball; otherwise strict separation from the ball produces a normal seeing both. This gives $\langle x_i,x_j\rangle\le\cos(r_i+r_j)$, allowing equality.

For a unit direction $v$, the ray from $p$ enters the open ball precisely when $\langle p,v\rangle<-\sqrt{\lVert p\rVert^2-1}$. This follows by minimizing $\lVert p+tv\rVert^2$ over $t\ge0$. Equivalently $v$ belongs to the **open** cap of radius $\pi/2-r$ about $-x$. A tangent ray does not count as this hit. Applying the simplex covering bound to the negative of each unit sphere point supplies a strictly inward direction at that point. These two tests suffice for the entire boundary: a boundary point in the ball is on its sphere, and a point of a spike has the form $a p+(1-a)y$ with $y\in B$. If $a>0$ and $p+t v$ is interior, moving the point by $a t v$ gives a convex combination with positive weight on that interior point, hence an interior point. The case $a=0$ reduces to the ball.

At a retained apex, a ray tangent to the ball cannot slip into the body through a neighboring spike: [`illuminates_iff_apexHit`](../lean/CapBody/Tangent.lean) proves that a unit ray illuminates this apex **if and only if** it strictly hits the ball. The disjoint-open-cap hypothesis matters; it need not hold for redundant generators.

## One random orientation, two packing budgets

Identify $S^3$ with the unit quaternions and choose one uniform $q$. Apply the same right multiplication by $q^{-1}$ to all five simplex vertices. Pulling a fixed target $-x$ back gives $(-x)q$, uniformly distributed because left multiplication by a fixed unit quaternion preserves spherical measure. No independent orientations, or independence between spikes, are required. This adapts [Arman, Kaire and Prymak, Proposition 4, Lemmas 5 and 6, and §3](https://arxiv.org/html/2510.25968v3).

The regular simplex supplies an inner product **at least** $1/4$ with every unit target. For $r\le14^\circ$, $\sin r<1/4$, so one of the five hits is strict for *every* orientation. At $\sin r=1/4$ it need not be strict: [`threshold_miss`](../lean/CapBody/RandomReduction.lean) shows that a miss then occurs precisely when the apex center equals one of the five rotated vertices. This threshold is **inside** the mesh, not discarded. Each remaining radius is assigned to a bin $(l,u]$: the smaller **closed** cap of radius $l<r$ lies in the original **open** base cap. Consequently the lower-endpoint areas sum to at most one without any boundary-null convention. The true miss probability increases with $r$, so the upper endpoint $u$ suffices; monotonicity of a numerical approximation is not needed.

For the second budget retain lower endpoints $l_i\ge\arctan(2/3)$ and set $b_i=\max(0,(3\cos l_i-2\sin l_i)/\sqrt5)$. With $t_i=\min(l_i,\pi/2-\arctan(2/3))$, this is $(3\cos t_i-2\sin t_i)/\sqrt5$. Separation and the factorization

$$b_i b_j-\cos(t_i+t_j)=(3\sin t_i-2\cos t_i)(3\sin t_j-2\cos t_j)/5$$

give $\langle x_i,x_j\rangle\le b_i b_j$. Fix a unit $z$, put $m_i=\langle x_i,z\rangle$, and sum only over $m_i>b_i$. For $S=\sum m_i^2/(1-b_i^2)$ and $V=\sum b_i^2/(1-b_i^2)$, the squared norm of $\sum m_ix_i/(1-b_i^2)$ is at least $S^2$ by projection onto $z$ and at most $S+SV$ by the pairwise bound and Cauchy's inequality. Thus $S-V\le1$ (also if $S=0$). All other indices have zero score. Averaging this pointwise bound gives the second budget, at most one.

## Where the spherical formulas come from

Both analytic laws left explicit in Lean can be seen from one projection. In two orthogonal coordinate planes take polar radii $R\rho,R\sqrt{1-\rho^2}$ and angles $\theta,\phi$, with $0<R<1$ and $0<\rho<1$. The volume Jacobian in coordinates $(R,\rho,\theta,\phi)$ is $R^3\rho$: multiply the two planar polar Jacobians by $R/\sqrt{1-\rho^2}$ for the change of radii. Omitting zero radii and angular seams removes sets of volume zero. Integrating $R$ out of a cone and normalizing gives its spherical probability, exactly the convention of [`uniformSphere`](../lean/CapBody/Surface.lean). The projection of its direction onto the first plane is therefore uniform on the unit disk, with planar density $1/\pi$.

* **`PolarLaw uniformSphere`.** The first coordinate $s$ of that disk has density $2\sqrt{1-s^2}/\pi$ by vertical slices. With $s=\cos a$, the polar angle has density $(2/\pi)\sin^2 a$ on $[0,\pi]$. Orthogonal invariance allows any unit pole. This gives closed cap area $A(y)=(y-\sin y\cos y)/\pi$ and, upon integrating the score, the mean packing cost. An open cap is the complement of the opposite closed cap of radius $\pi-y$, so its area is $1-A(\pi-y)=A(y)$. Its boundary has probability zero; this does not turn a tangent ray into a strict hit.
* **`LensIntegralLaw uniformSphere`.** Choose the plane of two simplex vertices. Their angles from their bisector are $\pm\beta$, with $2\beta=\arccos(-1/4)$. For $\beta<y\le\pi/2$, a disk circle of radius $\rho$ meets the two caps in common on an arc of angular width $2(\arccos(\cos y/\rho)-\beta)$ when $\rho\ge\cos y/\cos\beta$, and otherwise not at all. Integrate that width with weight $\rho/\pi$ in $\rho$. The endpoint $\rho=0$ does not affect area. The geometric reduction to this integral is an input; [`eval_lens`](../lean/CapBody/LensIntegral.lean) **proves** its closed-form evaluation.

To bound the true miss at an upper endpoint, shrink the five open hit caps to radius $y=\min(\pi/2-u,1.20127138942692)$. This only enlarges the miss event. The two-term inclusion–exclusion bound is $1-5A(y)+10L(y)$, where $L(y)$ bounds one pair intersection. For $y\le\beta$ the **open** caps of a pair are disjoint, including tangency. Otherwise bound their intersection by the **closed** lens just evaluated. Triple overlaps do not invalidate this inequality; no optimizer for the clipping angle is assumed.

## The certificate and the strict mean bound

The 73 bins have endpoints in units of $1/64$ degree. At scale $10^8$, $M$ rounds the miss bound **up**, while $A,W$ round the lower-endpoint area and packing cost **down**. Lean checks the exact integer inequality $50M\le240A+59W$ in each bin. For a common orientation the miss count is the sum of the individual miss indicators, so its expectation is their probabilities summed over the *actual* retained apices. Applying each budget once gives

$$\mathbb E[\text{number missed}]\le (240+59)/50=299/50<6.$$

If every orientation missed at least six, the expectation would be at least six. Hence one orientation misses at most five. Add the inward radial unit direction at each of its missed apices, and use the frontier argument above. This constructs at most ten directions, not necessarily ten distinct ones.

## What Lean checks

The table is unchanged. The [kernel proof](../lean/CapBody/Audit.lean) now compares all three columns to the **real** formulas, not just to each other:

| Column | Certificate for every row |
| --- | --- |
| Area, lower | [Rational intervals](../lean/CapBody/AngleBounds.lean) bound $\pi$ and sine. Divide an angle by $3^{16}$, use $u-u^3/6\le\sin u\le u$, then apply the triple-angle identity with outward rounding. [`area_column`](../lean/CapBody/MissCertificate.lean) compares the resulting cap area to the row. |
| Miss probability, upper | [`miss_column`](../lean/CapBody/MissCertificate.lean) checks the clipped angle, both lens branches as needed, and the exact endpoint $u=\pi/2$. |
| Packing weight, lower | [`weight_column`](../lean/CapBody/WeightCertificate.lean) bounds a signed integral at a rational trial angle. The integrand is nonnegative up to $\arccos b$ and nonpositive afterwards, so the trial value cannot exceed the true maximum. The checker verifies the trial; it needs no accuracy assumption on how the angle was chosen. |

These give 219 bounds without numerical hypotheses, including the 146 comparisons still explicit in v1.0.0. The final theorem uses that certificate directly:

```lean
all_coefficients : CoefficientBounds
ten_from_spherical_laws : PolarLaw uniformSphere → LensIntegralLaw uniformSphere → TenDirectionTarget
```

The earlier interfaces `ten_from_analytic_inputs` and `ten_from_miss_weight` still take numerical arguments. Neither those arguments nor the separate [Arb replay](reproduction.md#regenerate-the-table) are inputs to `ten_from_spherical_laws`. The [axiom report](verification/axioms.log) lists only `propext`, `Classical.choice` and `Quot.sound`; the two spherical integration laws remain hypotheses of the implication, not entries in the axiom list.

**Why not nine?** [A limit of these two budgets](../lean/CapBody/NineObstruction.lean) is already visible at ten formal radii of $\pi/4$: both scalar budgets admit them, but the union bound makes the expected number of initial lights plus misses greater than ten for any positive number of initial lights. They are not a packing: $S^3$ admits at most eight centers with pairwise nonpositive inner products. This is an obstruction to a relaxation, not an example requiring ten directions.

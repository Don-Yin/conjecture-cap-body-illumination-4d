# The Lean proof: five initial directions and at most five more

This is the table proof. It rotates one regular simplex, pays for the missed apices with a 73-row table, and is checked by Lean from the definition of a cap body to the bound: [`ten_directions`](../lean/CapBody/TenDirections.lean) has no hypotheses. The [second proof](frame-mixture.md) chooses between two frames instead and uses no table. Since v1.3.0 Lean checks it too, as the separate theorem [`ten_directions_frame_mixture`](../lean/CapBody/TwoFrameAssembly.lean).

Let $B$ be the closed unit ball in $\mathbb R^4$. A spike is the convex hull of $B$ and one point $p$ outside it. The target is a **convex union** of $B$ and finitely many such spikes. It is not the convex hull of an arbitrary list of apices. A unit vector illuminates a boundary point if its ray from that point enters the **interior** of the body. The ten directions may repeat. There is no symmetry assumption and no matching lower bound here.

| Step | Evidence |
| --- | --- |
| Remove redundant spikes; obtain angular separation, including tangency | [`normalized_presentation`](../lean/CapBody/Normalization.lean), [`center_separation`](../lean/CapBody/Radii.lean) |
| Strict hits and inward hemispheres suffice for the whole frontier | [`apexHit_illuminates`, `illuminate_body`](../lean/CapBody/Spikes.lean) |
| Use one orientation of five simplex directions; identify and patch its misses | [`simplex_cover`](../lean/CapBody/Simplex.lean), [`quaternion_orbit`](../lean/CapBody/RandomFrame.lean), [`miss_iff`, `patch_rotation`](../lean/CapBody/RandomReduction.lean) |
| Prove the two spherical integration laws from the definition of surface measure | [`uniform_disk_projection`](../lean/CapBody/UniformDisk.lean), [`polar_of_disk`](../lean/CapBody/PolarFromDisk.lean), [`lensIntegralLaw_of_diskProjectionLaw`](../lean/CapBody/LensFromDisk.lean) |
| Bound the chance of missing a single spike | [`miss_upper`](../lean/CapBody/SphereAnalysis.lean): two-term inclusion–exclusion |
| Bound the sum of packing costs and apply both budgets to the same spikes | [`pointwiseGauge`](../lean/CapBody/Packing.lean), [`meanPacking`](../lean/CapBody/Mean.lean), [`region_budget`](../lean/CapBody/Bridge.lean) |
| Check the mesh and rational prices; pass from mean to existence | [`meshCoverage`, `packingDual`](../lean/CapBody/Dual.lean), [`existsAtMostFive`](../lean/CapBody/Angular.lean) |
| Check all 219 table bounds against the real formulas; conclude | [`all_coefficients`](../lean/CapBody/Audit.lean), [`ten_directions`](../lean/CapBody/TenDirections.lean) |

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

Two integration formulas on $S^3$ enter the argument: the distribution of the angle to a fixed pole, and the area common to two equal caps. Versions 1.0.0 and 1.1.0 left both as hypotheses of the Lean theorem. Version 1.2.0 proves them from the definition of the measure, through a single projection onto a plane.

**The measure.** [`uniformSphere`](../lean/CapBody/Surface.lean) is Mathlib's [surface measure](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean) for Lebesgue volume on $\mathbb R^4$, divided by its total mass. Mathlib assigns to a Borel set of the unit sphere four times the volume of its radial cone: the points $az$ with $0<a<1$ and $z$ in the set. Its probability is therefore the volume of that cone divided by the volume $\pi^2/2$ of the unit ball. The package postulates no density on the sphere. Write $\sigma$ for this probability.

**Step 1: slice volume by the squared radius.** Write a point of $\mathbb R^4$ as a pair of complex numbers $(\zeta,\omega)$, an identification that preserves volume, and put $h=\lvert\zeta\rvert^2+\lvert\omega\rvert^2$. For real $c$ and $k$, the $\omega$ with $c+\lvert\omega\rvert^2\le k$ form a disk of area $\pi(k-c)$ when $k\ge c$ and the empty set otherwise. A measure on the line that is finite on each half-line $(-\infty,k]$ is determined by its values on those half-lines, so $\omega\mapsto c+\lvert\omega\rvert^2$ carries planar area to $\pi$ times length on the half-line from $c$ ([`shiftedNormSq_map`](../lean/CapBody/UniformDiskSlices.lean)). Applying this for each fixed $\zeta$, the map $(\zeta,\omega)\mapsto(\zeta,h)$ carries four-dimensional volume to $\pi$ times the volume of the region $\lvert\zeta\rvert^2\le h$ ([`fst_energy_map`](../lean/CapBody/UniformDiskSlices.lean)). This step uses no angle in the second plane, so it has no seam or origin to remove.

**Step 2: the volume of a cone.** Let $D$ be the closed unit disk and $T$ a Borel set of the plane. The sphere points whose first complex coordinate lies in $T$ have as radial cone the points with $0<h<1$ and $\zeta/\sqrt h$ in $T$. In the coordinates of Step 1, the slice of this cone at height $h$ is $T\cap D$ scaled by $\sqrt h$, so its area is $h$ times the area of $T\cap D$. Integrating over $0<h<1$,

$$\mathrm{vol}(\mathrm{cone})=\pi\int_0^1 h\ dh\cdot\mathrm{area}(T\cap D)=\frac{\pi}{2}\ \mathrm{area}(T\cap D)$$

([`volume_conePatch`](../lean/CapBody/UniformDiskSlices.lean)). This holds for every Borel $T$, including sets that meet the boundary circle.

**Step 3: normalize.** Divide by $\pi^2/2$, the volume of the unit ball by Mathlib's [formula in even dimensions](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean). The first complex coordinate of a point drawn from $\sigma$ lies in $T$ with probability $\mathrm{area}(T\cap D)/\pi$ ([`standard_disk_projection`](../lean/CapBody/UniformDisk.lean)).

**Step 4: every plane.** Let $v,w$ be orthonormal and $e_1,e_2$ the first two coordinate vectors. The reflection in the hyperplane orthogonal to $e_1-v$ sends $e_1$ to $v$. A second reflection sends the image of $e_2$ to $w$ and fixes $v$, which is orthogonal to both ([`align_pair`](../lean/CapBody/DiskRotations.lean)); where two vectors already agree, the reflection is the identity. Orthogonal maps preserve $\sigma$ ([`uniform_back`](../lean/CapBody/Surface.lean), in the package since v1.0.0). Hence for every orthonormal pair, the map $z\mapsto(\langle v,z\rangle,\langle w,z\rangle)$ sends $\sigma$ to the uniform probability on $D$, of density $1/\pi$ ([`uniform_disk_projection`](../lean/CapBody/UniformDisk.lean)).

**The polar law.** Let $v$ be a unit vector, $0\le y\le\pi$ and $f$ a continuous function on the line. Then

$$\int_{\langle v,z\rangle\ge\cos y}f(\langle v,z\rangle)\ d\sigma(z)=\int_0^y\frac{2}{\pi}\sin^2a\ f(\cos a)\ da$$

([`uniform_polar_law`](../lean/CapBody/TenDirections.lean)). To prove it, choose a unit $w$ orthogonal to $v$, for instance $(-v_2,v_1,-v_4,v_3)$, and let $\xi=\langle v,z\rangle$. By Step 4 the left side is the integral of $f(\xi)$ over the part $\xi\ge\cos y$ of $D$, with density $1/\pi$. The chord of $D$ at abscissa $\xi$ has length $2\sqrt{1-\xi^2}$, so Fubini's theorem reduces this to the integral of $2\sqrt{1-\xi^2}f(\xi)/\pi$ over $\cos y\le\xi\le1$ ([`disk_first_slice`](../lean/CapBody/PolarFromDisk.lean)). The substitution $\xi=\cos a$ gives the right side, because $\sin a\ge0$ on $[0,\pi]$ ([`polar_of_disk`](../lean/CapBody/PolarFromDisk.lean)). The identity includes both ends, $y=0$ and $y=\pi$.

With $f=1$ this is the closed cap area $A(y)=(y-\sin y\cos y)/\pi$; with the packing score as $f$ it is the mean packing cost ([`closed_area`, `mean_weight`](../lean/CapBody/SphereAnalysis.lean)). An open cap is the complement of the opposite closed cap of radius $\pi-y$, so its area is $1-A(\pi-y)=A(y)$. Its boundary has probability zero; this does not turn a tangent ray into a strict hit.

**The lens law.** Two distinct simplex vertices $s_i,s_j$ have inner product $-1/4$. Let $2\beta=\arccos(-1/4)$. Then $s_i+s_j$ has norm $2\cos\beta$ and $s_i-s_j$ has norm $2\sin\beta$, so $v=(s_i+s_j)/(2\cos\beta)$ and $w=(s_i-s_j)/(2\sin\beta)$ are orthonormal. With $\xi=\langle v,z\rangle$ and $\eta=\langle w,z\rangle$,

$$\langle s_i,z\rangle=\xi\cos\beta+\eta\sin\beta,\qquad\langle s_j,z\rangle=\xi\cos\beta-\eta\sin\beta$$

([`exists_lens_axes`](../lean/CapBody/LensFromDiskGeometry.lean)). So the two **closed** caps of radius $y$ about $s_i$ and $s_j$ meet exactly where $(\xi,\eta)$ lies in both closed half-planes $\xi\cos\beta\pm\eta\sin\beta\ge\cos y$. By Step 4 the probability of that is the area of the part of $D$ in both half-planes, divided by $\pi$ ([`capPair_real_eq_diskCuts`](../lean/CapBody/LensFromDiskGeometry.lean)).

Now let $\beta<y\le\pi/2$ and use polar coordinates $\xi=\rho\cos\theta$, $\eta=\rho\sin\theta$ with $\rho>0$ and $-\pi<\theta<\pi$. A point of $D$ lies in both half-planes exactly when $\cos y/\cos\beta\le\rho\le1$ and $\lvert\theta\rvert\le\arccos(\cos y/\rho)-\beta$ ([`mem_lensRegion_polar`](../lean/CapBody/LensFromDisk.lean)). On this radial interval each positive-radius circle contributes an arc of angular width $2(\arccos(\cos y/\rho)-\beta)$. When $y\lt\pi/2$ the arc first touches at a single point. At $y=\pi/2$ the radial interval starts at zero; the origin has zero area. Mathlib's [polar change of variables](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/PolarCoord.lean) omits only the non-positive part of the first axis, a set of zero area. So the probability that a point drawn from $\sigma$ lies in both closed caps is

$$\int_{\cos y/\cos\beta}^1\frac{2}{\pi}\left(\arccos\frac{\cos y}{\rho}-\beta\right)\rho\ d\rho$$

([`diskMeasure_lensCuts`, `lensIntegralLaw_of_diskProjectionLaw`](../lean/CapBody/LensFromDisk.lean), [`uniform_lens_integral_law`](../lean/CapBody/TenDirections.lean)). This includes the hemisphere case $y=\pi/2$. [`eval_lens`](../lean/CapBody/LensIntegral.lean), unchanged since v1.0.0, evaluates the integral as $L(y)=(y-\beta-\cos y\sin y+\cos^2y\tan\beta)/\pi$.

**Sources.** The route is that of [Arman, Kaire and Prymak, proof of Lemma 5](https://arxiv.org/html/2510.25968v3#Thmtheorem5): project onto the plane of the two centers, then use polar coordinates in the disk. Their equation (5) gives the density of the projection in dimension $n\ge4$; for $n=4$ it is the constant $1/\pi$ of Step 4, and their formula (4) with $n=4$ is the lens law above. They obtain the projection from spherical coordinates. The Lean proof obtains it instead from Mathlib's cone definition by Steps 1 to 3, and treats closed boundaries, the endpoints and the omitted null sets explicitly. For $f=1$ the polar law is the cap area recalled in their §2.2; the packing cost, which does not come from their paper, needs the version for continuous $f$. Besides the definition of surface measure, the Lean proof takes from Mathlib the volume of balls, polar coordinates in the plane, [reflections](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/InnerProductSpace/Projection/Reflection.lean) and the Fubini and Tonelli theorems for product measures.

To bound the true miss at an upper endpoint, shrink the five open hit caps to radius $y=\min(\pi/2-u,1.20127138942692)$. This only enlarges the miss event. The two-term inclusion–exclusion bound is $1-5A(y)+10L(y)$, where $L(y)$ bounds one pair intersection. For $y\le\beta$ the **open** caps of a pair are disjoint, including tangency. Otherwise bound their intersection by the **closed** lens just evaluated. Triple overlaps do not invalidate this inequality; no optimizer for the clipping angle is assumed.

## The certificate and the strict mean bound

The 73 bins have endpoints in units of $1/64$ degree. At scale $10^8$, $M$ rounds the miss bound **up**, while $A,W$ round the lower-endpoint area and packing cost **down**. Lean checks the exact integer inequality $50M\le240A+59W$ in each bin. For a common orientation the miss count is the sum of the individual miss indicators, so its expectation is their probabilities summed over the *actual* retained apices. Applying each budget once gives

$$\mathbb E[\text{number missed}]\le (240+59)/50=299/50<6.$$

If every orientation missed at least six, the expectation would be at least six. Hence one orientation misses at most five. Add the inward radial unit direction at each of its missed apices, and use the frontier argument above. This constructs at most ten directions, not necessarily ten distinct ones.

## What Lean checks

The table is unchanged. The [kernel proof](../lean/CapBody/Audit.lean) compares all three columns to the **real** formulas, not just to each other:

| Column | Certificate for every row |
| --- | --- |
| Area, lower | [Rational intervals](../lean/CapBody/AngleBounds.lean) bound $\pi$ and sine. Divide an angle by $3^{16}$, use $u-u^3/6\le\sin u\le u$, then apply the triple-angle identity with outward rounding. [`area_column`](../lean/CapBody/MissCertificate.lean) compares the resulting cap area to the row. |
| Miss probability, upper | [`miss_column`](../lean/CapBody/MissCertificate.lean) checks the clipped angle, both lens branches as needed, and the exact endpoint $u=\pi/2$. |
| Packing weight, lower | [`weight_column`](../lean/CapBody/WeightCertificate.lean) bounds a signed integral at a rational trial angle. The integrand is nonnegative up to $\arccos b$ and nonpositive afterwards, so the trial value cannot exceed the true maximum. The checker verifies the trial; it needs no accuracy assumption on how the angle was chosen. |

These give 219 bounds without numerical hypotheses, including the 146 comparisons still explicit in v1.0.0. Version 1.2.0 adds the two integration laws, so the final theorem takes no arguments:

```lean
all_coefficients : CoefficientBounds
uniform_polar_law : PolarLaw uniformSphere
uniform_lens_integral_law : LensIntegralLaw uniformSphere
ten_directions : TenDirectionTarget
```

Here `ten_directions` is the v1.1.0 theorem `ten_from_spherical_laws` applied to the two laws. Its statement is the target defined in [`Targets.lean`](../lean/CapBody/Targets.lean), a file that is byte for byte the same in every version since v1.0.0:

```lean
abbrev E := EuclideanSpace ℝ (Fin 4)

def ball : Set E := Metric.closedBall 0 1

def IsCapBody (K : Set E) : Prop :=
  Convex ℝ K ∧ ∃ (n : ℕ) (p : Fin n → E), (∀ i, 1 < ‖p i‖) ∧
    K = ball ∪ ⋃ i, convexHull ℝ (insert (p i) ball)

def Illuminates (K : Set E) (x v : E) : Prop := ∃ t : ℝ, 0 < t ∧ x + t • v ∈ interior K

def TenDirectionTarget : Prop := ∀ K : Set E, IsCapBody K →
  ∃ v : Fin 10 → E, (∀ i, ‖v i‖ = 1) ∧ ∀ x ∈ frontier K, ∃ i, Illuminates K x (v i)
```

The eight modules added in v1.2.0 are `DiskProjection`, `UniformDiskSlices`, `UniformDisk`, `DiskRotations`, `PolarFromDisk`, `LensFromDiskGeometry`, `LensFromDisk` and `TenDirections`. The 26 modules of v1.1.0 under `lean/CapBody/` are unchanged. Where their comments call the two laws hypotheses or external inputs, they describe their own theorems, such as `ten_from_spherical_laws`. That theorem and the earlier interfaces `ten_from_analytic_inputs` and `ten_from_miss_weight` still take their arguments; the last two take numerical ones. The separate [Arb replay](reproduction.md#regenerate-the-table) is not an input to any of them. Version 1.3.0 leaves these 34 files unchanged. It adds fifteen modules and two audit files for the [second proof](frame-mixture.md#what-lean-checks).

The [axiom report](verification/axioms.log) lists only `propext`, `Classical.choice` and `Quot.sound` for the four declarations above, and the [kernel replay](verification/kernel-replay.log) covers all 52 modules: the 35 of v1.2.0, the fifteen new ones and the two audits. An axiom list does not show whether a theorem has hypotheses; read that from the statement of `ten_directions`. Lean does not check bodies with infinitely many apices or any lower bound.

**Why not nine?** [A limit of these two budgets](../lean/CapBody/NineObstruction.lean) is already visible at ten formal radii of $\pi/4$: both scalar budgets admit them, but the union bound makes the expected number of initial lights plus misses greater than ten for any positive number of initial lights. They are not a packing: $S^3$ admits at most eight centers with pairwise nonpositive inner products. This is an obstruction to a relaxation, not an example requiring ten directions.

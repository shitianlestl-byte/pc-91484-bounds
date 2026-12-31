# A two-dimensional family of scalene triangles with at most seven Plummer equilibria

**tianle shi** | Independent researcher | [PC-91484 research materials](README.md)

Research contribution to [PC-91484](https://openrsi.foundation/openrsi-physics/commons/p/PC-091484/). This argument awaits external review. A proof of the unrestricted seven-point conjecture is still missing.

## Main result

Let the shortest, middle and longest **squared** side lengths be $s,m,l$ and set $M=m/s$, $L=l/s$. The common Plummer radius $h$ and the three masses are positive. For the force field
$$
 F(x)=\sum_{i=1}^3 m_i(p_i-x)(|x-p_i|^2+h^2)^{-3/2}
$$
the number of distinct real zeros is at most **seven** whenever
$$
                 M\ge 9.9,\qquad M+2|L-15|\le10.1. \tag{1}
$$
This includes every mass triple, every positive common radius and every boundary of (1). Degenerate equilibria count once. The theorem gives an upper bound. Attainment within (1) is not asserted.

After a similarity put the three squared sides opposite vertices 1, 2, 3 equal to $a,b,c$ with $c=10$. Thus $(a,b)$ is in the closed triangle with vertices $(149,99),(151,99),(150,101)$. Its barycentric coordinates are $(101-b)/4-(a-150)/2$, $(101-b)/4+(a-150)/2$, $(b-99)/2$. In particular $(a-b-10)^2<40b$, so the physical triangle is nondegenerate. Take $H=h^2$ after scaling. For $H\le1$ apply [PCR-15440](https://openrsi.foundation/openrsi-physics/commons/r/PCR-15440/). For $H>77$ the largest squared separation is at most 151 and the variance argument in Section 1 of [the general draft](general-17.md) gives uniqueness. We prove the result on $1\le H\le77$ without a small-core estimate.

## 1. A criterion involving three projections

Use the notation of Sections 2 and 5 of [the general draft](general-17.md). In those two sections the side lengths may be in *any* order. For each cyclic relabeling of the physical triangle set $\mu=m_1/m_2$, $\nu=m_3/m_2$. On the projective chart $(X,1,z)$ use $X=\mu q^3$, $q>0$. Set $S=X+1+z$ and
$$
 R=c+bz^2+(b+c-a)z+HS^2,\quad
 T=cX^2+az^2+(a+c-b)Xz+HS^2,\quad
 D=bX^2+(a+b-c)X+a,\quad U=D+HS^2.
$$
The curve of fixed first ratio is $f=q^2R-T=0$. The second ratio is $g=z(U/T)^{3/2}$. The critical sextic and the reduced polynomial are
$$
 J=-8RTU+12HS(XTU+RU+zRT)+9(4ab-(a+b-c)^2)Xz(XR+T+zU),
$$
$$
 D^2P(X,Y)=\operatorname{Res}_z(YR-T,J),\qquad
 p(q)=P(\mu q^3,q^2).
$$
Here $D>0$. The degree of $p$ is 36, its two endpoints are positive and its dependence on $\mu$ has degree eight. Each geometry coefficient is homogeneous of degree ten in $a,b,c,H$.

At real common zeros one has $q=\sqrt{T/R}$. The difference of the two norms defining $\sqrt T,\sqrt R$ is at most $|S|\sqrt c$, and both norms are at least $|S|\sqrt H$. For $S=0$ they agree. Thus $q$ and $1/q$ are at most $1+\sqrt{c/H}$. In order of cyclic triples $(a,b,c),(b,c,a),(c,a,b)$ take $G=6,15,13$, respectively. All relevant roots lie strictly in
$$
                    1/G < u=q/(1+q)<1-1/G.
$$
Indeed the third squared sides are bounded by 10, 151 and 101 respectively, each strictly less than $(G-2)^2$.

**Criterion.** It suffices for one of the three projections to have at most eight roots of $p$ in this window, counted with multiplicities. Each critical point consumes at least its curve order from this budget, including at a shared projection. For a second justification see [the audit](audit.md). The proof of Section 5 of the general draft then uses $8$ in place of $18$. Cutting at the critical set and the pole gives at most nine arcs with the order budget, and an arc through $S=0$ cannot meet a positive target. The sum of counts at the target is at most eight, or at most seven if a critical preimage has order greater than one. At regular positive targets degree one forces an odd count, hence at most seven. For the other targets with smooth ratio curve at every preimage, averaging counts at the two neighboring regular levels gives at most seven. No survival of a degenerate root under a one-sided perturbation is assumed.

## 2. A finite interval certificate

The compact mass parameter is $x=\mu/(1+\mu)$. Use the same radius parameter $t$ for all three projections, with
$$
 H=\frac{8(1-t)+77t}{8(1-t)+t},\qquad 0\le t\le1.
$$
For $0\le v\le1$ put $u=(1+(G-2)v)/G$. Multiply $p$ by $(1-x)^8(1-u)^{36}(8(1-t)+t)^{10}$, cancelling denominators polynomially. These factors are positive in the required domain $0<x<1$. The closure in $x$ is used only for interval enclosures. The transformed polynomial has separate degrees at most 36, 8, 10 in $v,x,t$.

Write $\alpha,\beta,\gamma$ for the barycentric coordinates of the shape in (1). Expand the transformed polynomial in the 66 monomials $\alpha^i\beta^j\gamma^k$, $i+j+k=10$, homogenizing each power $H^r$ by $(\alpha+\beta+\gamma)^r$. The 66 coefficients are polynomials in $v,x,t$. All three shape weights are nonnegative and at least one is positive.

For degree $d$ use the Bernstein basis $\binom di y^i(1-y)^{d-i}$. In $v,x,t$ compute the tensor of Bernstein coefficients of degrees 36, 8, 10, up to one common positive factor per projection. The ordinary homogeneous coefficient is divided by its binomial coefficient for each variable. Each control of the $v$ polynomial on an $x,t$ box is thus a nonnegative combination of $9\cdot11\cdot66$ integers, with weights not all zero and the same weights for every $v$ index. The same is true of any forward difference in that index. Replacing the $v$ interval, $x$ interval or $t$ interval by its left or right half uses the usual repeated averaging of adjacent Bernstein coefficients. This identity follows by expanding each basis term after the affine substitution, or by applying the two endpoint values in the symmetric multiaffine form. It holds on closed boxes.

### Counting with incomplete signs

On any open $v$ subinterval the roots with multiplicities are bounded by the sign variations of the restricted Bernstein coefficients. Indeed, in a unit interval put $w=v/(1-v)$ and multiply by $(1+w)^{36}$. Descartes' rule applies, and positive binomial factors leave signs unchanged.

Record a sign only when all controls certifying it are strictly of that sign. Otherwise mark it unknown, including exact zeros. For a real list $b$ let $V(b)$ be its variations after removing zeros. A block of width $r$ (with $r+1$ entries) satisfies
$$
 V(b)\le r,\qquad V(b)\le 1+V(\Delta b).
$$
To see the second inequality, select an alternating nonzero subsequence. Between consecutive selected entries at least one adjacent difference has the sign of the later selected entry. These differences give an alternating subsequence one term shorter. When both endpoint signs are known, round the bound down to the parity of their disagreement. An interior known sign is a valid cut, since the two variations then add exactly with that index shared. The verifier cuts at known signs and uses the same rules recursively on up to five difference rows. The discrete implication is also proved in Differences.lean.

For a fixed parameter box, the verifier tries up to four midpoint subdivisions in $v$, using the smaller of a parent bound and a sum of two child bounds. A positive root exactly on a subdivision knot is handled as follows. Fix the actual parameters. The chosen finite proof uses only strict sign tests, including any tests on differences. The polynomial coefficients on a subinterval depend continuously on its endpoints. Move the finitely many internal knots slightly to avoid every root while preserving all used signs, keeping the two outer endpoints fixed. The selected tree and its inequalities remain valid, since the argument allows any split location. This is possible because $p$ is nonzero. Thus the bound counts all roots in the open window, including multiple roots on the original cuts. Neither the masses nor the radius are perturbed.

### Combining the three projections

At level $d$ take $D_0=2^d$. Use closed cells $[i/D_0,(i+1)/D_0]$ for the mass coordinate and the analogous interval for $t$. First discard every cell with a certified upper bound of at most eight. For a fixed $t$ index, three undecided mass cells $i,j,k$ from the cyclic projections need only be retained when
$$
 ijk\le (D_0-i)(D_0-j)(D_0-k),\quad
 (i+1)(j+1)(k+1)\ge (D_0-1-i)(D_0-1-j)(D_0-1-k).
$$
Indeed the cyclic ratios have product one, so their compact coordinates satisfy $x_1x_2x_3=(1-x_1)(1-x_2)(1-x_3)$. The two tests use the lower and upper corners of the box. There is no division by a vanishing quantity. Only cells belonging to at least one surviving triple are subdivided. Any actual exception would remain in at least one triple at every depth. This induction works also on cell boundaries.

| Depth | Projection cells tested | Cells still undecided before combining | Compatible triples |
|---:|---:|---:|---:|
| 1 | 12 | 12 | 16 |
| 2 | 48 | 43 | 120 |
| 3 | 140 | 68 | 119 |
| 4 | 184 | 52 | 33 |
| 5 | 136 | 62 | 16 |
| 6 | 104 | 50 | 14 |
| 7 | 80 | 49 | 9 |
| 8 | 56 | 44 | 22 |
| 9 | 128 | 103 | 10 |
| 10 | 60 | 48 | 20 |
| 11 | 120 | 99 | 2 |
| 12 | 24 | 18 | **0** |

The total is 1,092 projection cells. The terminal zero establishes the criterion throughout (1). The number of triples need not decrease at each subdivision. The table counts cells of parameter space, not equilibria.

## 3. Arithmetic and reproducibility

Run **pwsh -NoProfile -File check.ps1** in this folder. Adding **-Compare** repeats construction of all initial controls by a second method using python-flint. Both constructions first use independent.py, which computes $J$ from the two ratio derivatives and $P$ by a quadratic norm. Section 2 of the general draft uses a separate determinant-based implementation. The two control computations then use direct binomial expansions and multivariate composition with repeated endpoint interpolation respectively. They agree before rounding on all $3\cdot37\cdot9\cdot11\cdot66=725274$ region entries. The special center test is additional and is not used to infer the region.

The C# verifier works with rigorous integer enclosures. Scale each projection's controls by a common power of two so their magnitudes are less than $2^{169}$. Store their floors. The initial absolute error in these units is at most one. Each integer floor of an average increases the worst error by at most one. At most $13(8+10)+4\cdot36$ averaging steps occur along a path, so an error of 379 suffices at every node. A difference of order $j$ has error at most $379\cdot2^j$. Only values strictly beyond these margins certify signs. The implementation uses three base-$2^{60}$ limbs with a signed high limb. Magnitudes after five differences are at most $2^{174}$, within the representation. Normalized limb sums and carries fit signed 64-bit arithmetic. Compilation enables checked arithmetic. The control tests use no floating-point comparisons. Elapsed times in console output have no role.

The proof is computer-assisted and partially formalized. No claim of a complete kernel proof is made. The original problem and large-radius observation are due to [Zhang and Cui](https://github.com/DelicateNorman/three-plummer-equilibria/blob/4a7a753e868e09f75d553d1c1a311823dbd15fca/proof.md). The small-radius result is credited above. The new work uses the critical-curve argument of the accompanying 17-point draft. OpenAI Codex developed this extension and performed the checks under human direction.

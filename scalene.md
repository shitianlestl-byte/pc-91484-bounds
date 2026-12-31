# Subtracting exterior critical points before combining three projections

**tianle shi** | Independent researcher | [PC-91484 research materials](README.md)

Research contribution to [PC-91484](https://openrsi.foundation/openrsi-physics/commons/p/PC-091484/). Developed with OpenAI Codex under human direction. This argument awaits external review.

**Result.** Let $a,b,c$ denote the squared sides opposite vertices $1,2,3$, and $H=h^2$ the common squared core radius. For
$$
               (a:b:c:H)=(100:103:106:11)
$$
and all three positive masses, there are at most seven distinct equilibria. In fact the proof applies on some open neighborhood of that ratio, with the same quantifier on masses. No width is asserted. Sections 1–3 give general sufficient tests. The final finite cover is specific to the stated parameters. This does not prove the universal conjecture.

The starting point is the barycentric description in [Zhang and Cui](https://github.com/DelicateNorman/three-plummer-equilibria/blob/4a7a753e868e09f75d553d1c1a311823dbd15fca/proof.md). We reuse the critical polynomial and the variation bounds of the companion arguments. The exterior degree test is new to this draft. All needed arguments are given below.

## 1. The critical polynomial

Take noncollinear centers $p_i$, masses $m_i>0$ and $H>0$. For a real homogeneous barycentric lift $\ell$ put
$$
 S=\sum\ell_i,\quad W=\sum\ell_i p_i,\quad
 Q_i=|W-Sp_i|^2+HS^2,\quad u_i=\ell_i Q_i^{3/2}.
$$
The $Q_i$ are strictly positive by affine independence. At a force equilibrium the barycentric weights are proportional to $m_i Q_i^{-3/2}$ with $S=1$. Hence equilibria are exactly the preimages of the mass ratios under the ratio map $[u_1:u_2:u_3]$. All lie in the open triangle.

Fix $\mu=m_1/m_2$, $\nu=m_3/m_2$. On the locus $u_1/u_2=\mu$ take $\ell=(X,1,z)$ with $X=\mu q^3$, $q>0$. Write
$$
\begin{aligned}
 R=Q_1&=c+bz^2+(b+c-a)z+HS^2,\\
 T=Q_2&=cX^2+az^2+(a+c-b)Xz+HS^2,\\
 L=Q_3&=D+HS^2,\qquad D=bX^2+(a+b-c)X+a.
\end{aligned}
$$
The first ratio equation is $f=q^2R-T=0$. The second is $g=z(L/T)^{3/2}=\nu$. By differentiation, the determinant of $(u_1/u_2,g)$ in $(X,z)$ has the sign and zeros of
$$
 J=-8RTL+12HS(XTL+RL+zRT)+9[4ab-(a+b-c)^2]Xz(XR+T+zL).
$$
Indeed, the determinant is $J\sqrt{RL}/(4T^4)$, as follows by factoring $\sqrt R/(2T^{5/2})$ and $\sqrt L/(2T^{5/2})$ from the two rows. The remaining determinant is $TJ$. Thus off $J=0$ the first ratio locus is smooth and $g$ is strictly monotone on each connected open arc.

Define the polynomial $P$ and its specialization by
$$
 D^2 P(X,Y)=\operatorname{Res}_z(YR-T,J),\qquad p(q)=P(\mu q^3,q^2).
$$
The factor $D$ is positive for real $X$. The leading coefficient of $J$ in $z$ is $4H(a+H)(b+H)>0$. The program independent.py differentiates, forms the quadratic norm, checks exact division and checks both endpoint coefficients of the degree-36 polynomial. In particular the constant coefficient is
$144a^3H^2(a+H)(a+4H)(ac^2+H(a-b+c)^2)>0$.

At any common real zero $q=\sqrt{T/R}$. The reverse triangle inequality gives $|\sqrt T-\sqrt R|\le |S|\sqrt c$. Both norms are at least $|S|\sqrt H$ and they agree for $S=0$. Thus $q,1/q\le1+\sqrt{c/H}$. When $c<16H$ we may use the open window $1/5<q<5$. Otherwise any larger open window containing the indicated closed range will do. Write $N$ for the number of roots of $p$ there, with multiplicities.

### Multiple points over the same projection

For every real common zero $w=(q_0,z_0)$ let $r_w$ be the order of $f$ at $w$, i.e. its least nonzero total Taylor degree. There are finitely many such points. Let $M_w$ be the vanishing order in $q$ of the product of $f$ over the cluster of roots of $J$ near $z_0$, counting repetitions. These products are holomorphic locally. For example, the power sums of the roots in the cluster are contour integrals of $z^j J_z/J$ divided by $2\pi i$, and the product is symmetric. The resultant is a nonzero constant times the product over all clusters. Thus $\sum M_w\le N$, even if several points share $q_0$.

If $z_0$ has multiplicity $s$ in $J(q_0,z)$, the $s$ roots in its cluster have distance $O(|q-q_0|^{1/s})$ from $z_0$ by factoring $J(q_0,z)$ and comparing it to $J(q,z)$. Therefore $M_w\ge r_w$.

In addition $M_w$ bounds the absolute real local Brouwer degree of $(f,J)$ at $w$. Choose a small complex disk about $q_0$ isolating the zero of the cluster product, with a fixed separating contour in $z$. Replace $f,J$ by $f-\eta,J-\xi$ for small real constants. The number of zeros of the cluster product, with multiplicity in the disk, stays $M_w$ by the argument principle. At each such projected root every distinct common point contributes at least one order, by separating its own cluster as above. Taking arbitrarily small regular targets by Sard's theorem, the absolute local degree is bounded by the number of these nearby real points, proving the claim. This works independently at each point and does not require distinct projections.

## 2. Counting inside the triangle

Let $I=\sum_{w:z>0} r_w$ over common points. **It suffices that $I\le6$.**

On the physical part of the first ratio locus cut at all its critical points $J=0$. Its closure has one end at the third vertex. In the chart $\ell_3=1$ both ratios $u_1/u_3,u_2/u_3$ have a diagonal positive derivative there, so a positive ray has just one incoming branch. No other vertex is in the closure. At the opposite edge $z=0$ the equation reduces to
$$
 w\left(\frac{c+H(1+w)^2}{cw^2+H(1+w)^2}\right)^{3/2}=\mu,\qquad w=X.
$$
This has total multiplicity at most three. The derivative, up to a positive factor, has coefficients
$H(c+H),H(4H-c),6H^2-2c(c+2H),H(4H-c),H(c+H)$ in ascending order. There are at most two changes since negative odd coefficients force the middle negative. Apply Descartes and Rolle. On nearby parallel slices $z=\delta>0$ each edge root admits at most its multiplicity in nearby roots, by the argument principle. Hence at most three edge ends occur.

The cut set with the boundary is finite. The closure is compact and semialgebraic, so it is a finite graph with possible isolated points. Off the cuts the local coordinate $g$ excludes closed circles. An interior cut $w$ has at most $2r_w$ ends. Choose a line through it avoiding the tangent cone of $f$. Restriction has order $r_w$ there. Each of two sufficiently close parallel lines, on opposite sides, meets the nearby curve in at most $r_w$ points. Every incident half-arc meets one of them by continuity and finiteness of the graph.

Let $n$ count noncritical preimages of a positive level, $t$ the critical ones, $b_0$ the sum of orders at those $t$ points. An open arc contains at most one level point. Its two ends cannot belong to the selected critical points by strict monotonicity. Thus
$$
             2n\le 2(I-b_0)+1+3,\qquad t\le b_0 .
$$
This gives seven if $I\le5$ or $I\le6$ and $b_0>t$. For regular levels the number is odd. The normalized map $u/\sum u_i$ preserves faces on the closed triangle, so its degree at an interior target is one by straight-line homotopy to the identity. Hence at most eight implies at most seven. If $b_0=t$, all level points are smooth on the first ratio curve, even when $g$ is critical. Each isolated zero of $g-\nu$ on a local analytic parameter contributes at least two points in total to two sufficiently close regular levels on opposite sides of $\nu$. An odd order gives one on each, an even order gives two on one side. Choose disjoint neighborhoods and average the two bounds of seven. This counts distinct equilibria at the original level.

## 3. An exterior subtraction test

Use $\ell=(v,1-v,k)$, $0<v<1$, with $X=v/(1-v)$ and $z=k/(1-v)$. Put
$$
 B=v^2 Q_1^3-\mu^2(1-v)^2 Q_2^3.
$$
Use $J$ in its homogeneous degree-six form, replacing $X,1,z$ by the components of $\ell$ in the homogeneous expressions. In this chart $B$ has the sign of $f$ and the two differ by a strictly positive smooth factor on the interior, by the difference-of-cubes identity. The lift changes $J$ by a positive factor. The coordinate change preserves orientation.

For a horizontal slice with no common zero of $B,J$, define $d(k)$ as the signed crossing count of $B=0$ along the parts where $J>0$, traversed in increasing $v$. On each such interval this is half the final sign of $B$ minus half the initial sign. The boundary signs are negative at $v=0$, positive at $v=1$.

On the open strip between any two such slices, the sum of $M_w$ is at least the absolute difference of the two $d$ values. Indeed the boundary winding of $(B,J)$ around zero is computed by crossings of the positive vertical ray. The vertical sides contribute none since $B$ has fixed nonzero signs. Opposite horizontal sides are taken with opposite orientations. Tangencies have zero signed contribution, as also follows by slightly moving the ray. Additivity of planar degree and Section 1 give the bound. For a side at sufficiently large negative $k$, $d=1$ since $J>0$ uniformly after rescaling toward the third vertex. At $k=-1$, $S=0$, all $Q_i$ agree, $J<0$ and $d=0$.

* **Ordinary test.** At least one exterior order occurs below $-1$. If there is a critical point on $k=0$ it consumes at least one more. Otherwise all roots on the edge are simple, since the second ratio vanishes on that edge and its normal derivative is positive. The sign of $J$ is then the sign of the first ratio's tangential derivative. There is at least one upcrossing, so $d(0)\ge1$ and the strip $(-1,0)$ consumes at least one more order. Thus $I\le N-2$ and $N\le8$ suffices.
* **Stronger test.** If $d(-1/2)=-1$ and $d(0)=2$, with neither slice containing a common zero, the consecutive values $1,0,-1,2$ force at least $1+1+3=5$ exterior orders. Now $I\le N-5$ and $N\le10$ suffices. The counts are orders, not necessarily different projected roots.

## 4. Exact certificate

Use cyclic order $(a,b,c),(b,c,a),(c,a,b)$ and the corresponding ratios $m_1/m_2,m_2/m_3,m_3/m_1$. The stronger test holds in the following closed intervals. The last two columns give left endpoints of root brackets of width $10^{-5}$ on $k=-1/2$.

| Projection | $\mu$ interval | First $v$ | Second $v$ |
|---|---|---:|---:|
| 1 | $[0.910,1.100]$ | 0.40385 | 0.59066 |
| 2 | $[0.900,1.070]$ | 0.39372 | 0.59946 |
| 3 | $[0.950,1.100]$ | 0.40508 | 0.60746 |

Indeed the edge ratio is above the whole interval at $v=1/4$ and below at $3/4$. Thus there are three simple edge roots with signs of derivative $+,-,+$ and $d(0)=2$. On $k=-1/2$ evaluate at lift $(2v,2-2v,-1)$. The degree-six Bernstein coefficients of $J$ have one variation on each half of $[0,1]$ and opposite endpoint signs. Direct substitution brackets the two simple roots as shown. The degree-eight Bernstein coefficients of $B$ are strictly positive throughout the first bracket at the largest allowed ratio and strictly negative throughout the second at the smallest. Thus $J$ is positive in the middle interval only, giving $d(-1/2)=-1$. The function exterior in scalene.py checks these inequalities with integers.

### Root bounds

Put $x=\mu/(1+\mu)$ and $q=(1+4t)/(5-4t)$. Use the polynomial
$$
 (1-x)^8 (5-4t)^{36} p\big((1+4t)/(5-4t)\big)
$$
of degrees at most 8 and 36 on $0\le x,t\le1$. For $0<x<1$ the multiplier is positive. For each variable of degree $n$, divide the coefficients in the homogeneous basis $t^i(1-t)^{n-i}$ by $\binom ni$ to obtain Bernstein controls. The routine restriction expands the linear substitutions. Each control is multiplied by a common positive integer to eliminate denominators. Subdividing at a midpoint uses repeated averaging, clearing a common $2^n$. All operations are exact. The packing in scalene.py uses a digit per control. Each mass split adds at most eight bits to absolute size, each root split 36, each difference one. The initial size plus $8\cdot25+36\cdot12+5+3$ bits therefore allows the sign masks without overflow or cross-digit carries.

On a mass interval the controls of the $t$ polynomial are convex combinations of nine entries, with identical weights across the $t$ indices. The same applies to their forward differences. Record strict signs only when all nine agree. The variations after removing zeros bound roots with multiplicity on an open interval by Descartes after $t=w/(1+w)$. On a block of width $s$ the variations are at most $s$ and at most one plus the variations of the forward differences. Indeed, between each successive pair of an alternating subsequence there is an adjacent difference with the sign of the later element. Cut at known signs and repeat through five difference rows. Where endpoint signs are known, round a bound down to their disagreement parity. The same parity rule applies to a root count obtained by adding the bounds for two subintervals.

The program uses the minimum of a parent bound and child sums to depth at most 12. To handle a zero at a cut, fix the actual parameters. All recorded signs are strict. Move the finite internal knots sufficiently little to retain every sign used in the tree and avoid all roots. The outer endpoints stay fixed. All the inequalities hold on arbitrary subintervals, so no root is missed. This changes no problem parameter. Recursive early returns keep a valid upper bound even when it is too large to certify the interval.

### Joint exclusion

At depth $d$ partition each mass coordinate into closed cells $[i/D,(i+1)/D]$, $D=2^d$. Clear a cell if its bound is at most eight, or at most ten with the full cell in the stronger range. Any possible exception needs three uncleared cells. Since the mass ratios have product one, their indices $i,j,k$ must satisfy
$$
 ijk\le(D-i)(D-j)(D-k),\qquad
 (D-1-i)(D-1-j)(D-1-k)\le(i+1)(j+1)(k+1).
$$
These compare opposite corners of the box. Subdivide only cells occurring in a surviving triple. Any actual exception would have a path of compatible children at every depth. Closed boundaries cause no difficulty.

The 320 projection tests in scalene.py leave one compatible triple at depth 24 and none at depth 25. At the last depth, each direction individually still has one uncleared cell. The program checks the exact cleared-cell table used in Cover.lean. That file proves within Lean that the table excludes every path. The integer generation of the table, analytic argument and its application to the original equations are outside that Lean proof.

The strict tests defining this finite certificate persist on a common neighborhood of the specified geometry and radius. The same windows still apply, because $c<16H$ strictly in all directions. This proves the stated openness uniformly in masses.

**Why the stronger test matters.** For masses $(104,102,100)$ at the indicated shape and radius, stress in scalene.py verifies ten disjoint sign changes of $p$ in every projection window. Even exact root counts cannot meet the old cutoff of eight in any direction. For a different mass ratio $m_1/m_2=103638320518/100000000000$ the same program certifies at least twelve roots in the first projection window alone. One cannot assume a uniform cutoff of ten for a predetermined direction. These sign changes concern the eliminated critical equations and do not count physical equilibria.

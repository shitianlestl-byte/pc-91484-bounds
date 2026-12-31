# Arbitrary masses on an isosceles triangle of Plummer centers

**tianle shi** | Independent researcher | [PC-91484 research materials](README.md)

Research contribution to [PC-91484](https://openrsi.foundation/openrsi-physics/commons/p/PC-091484/). Developed with OpenAI Codex under human direction. The arguments and finite calculations below still need independent mathematical review.

## Result

Place the centers at $(1,0),(-1,0),(0,\sqrt L)$ with $L>0$, and put $H=h^2>0$ for the common squared radius in these units. All three masses are arbitrary and positive. The number of distinct equilibria is at most **nine**. Any one of the following conditions gives the sharper bound of **seven**.
 
* $L\le27/10$,
* $H\le27/25$ or $H\ge32/25$,
* $2.82\le L\le2.98$ and $1.115\le H\le1.125$,
* the larger base mass divided by the smaller one is at least $103/100$,
* the two base masses coincide,
* $L=3$.

The last two statements are proved separately in [isosceles.md](isosceles.md) and [equilateral.md](equilateral.md). The new result concerns unequal base masses. In scale-free terms, if the base length is $b$ and the altitude is $a$, then $L=4(a/b)^2$ and $H=4(h/b)^2$. Put $\mu=\max(m_1,m_2)/\min(m_1,m_2)$. The unresolved part of this isosceles problem is confined to $L>27/10$, $27/100<(h/b)^2<32/100$ and $1<\mu<103/100$, with the special cases above removed. This does not assert the existence of nine points.

The method bounds the number of stationary points of a mass ratio on the **critical curve**. This puts both masses in the base pair outside the finite parameter search. It uses the barycentric observation of [Zhang and Cui](https://github.com/DelicateNorman/three-plummer-equilibria/blob/4a7a753e868e09f75d553d1c1a311823dbd15fca/proof.md) and the small-radius result [PCR-15440](https://openrsi.foundation/openrsi-physics/commons/r/PCR-15440/).

## 1. Two graphs, even for unequal masses

A point of the triangle has physical coordinates $(x,\sqrt L\,y)$ and barycentric weights
$$
 \lambda_1=(1-y+x)/2,\quad \lambda_2=(1-y-x)/2,\quad \lambda_3=y.
$$
At any zero of $\sum_i m_i(p_i-P)(|P-p_i|^2+H)^{-3/2}$ the normalized weights are proportional to $m_i (|P-p_i|^2+H)^{-3/2}$, so the point is in the open triangle. Conversely with $R_i=|P-p_i|^2+H$ and $u_i=\lambda_i R_i^{3/2}$, the required points are exactly the preimages of the target mass ratios. Set
$$
 m=\log(u_1/u_2),\qquad g=\log(u_3^2/(u_1u_2)).
$$
An exchange of the base centers changes $m$ to $-m$ and preserves $g$. Suppose the first target is $\alpha=\log(m_1/m_2)>0$ after relabeling. It suffices to study levels $+\alpha$ and $-\alpha$ in the single half triangle
$$
                   x>0,\qquad y>0,\qquad x+y<1.
$$
There is no preimage on the axis $x=0$.

Write $s=x^2$, $d=1-y$, $r=1+s+Ly^2+H$, $U=s+Ld^2+H$, $D=r^2-4s$, $W=d^2-s$. Then $R_1=r-2x,\ R_2=r+2x,\ R_3=U$. Define
$$
 M=dD+3(2s-r)W,\qquad N=D+6LyW.
$$
Directly
$$
             m_x=2M/(WD),\qquad m_y=2xN/(WD)>0 .
$$
Thus each level is a graph over $x$. At fixed $0<x<1$, $m$ increases from $m(x,0)$ to infinity at the sloping edge. Along the base the sign of its derivative is the sign of
$$
 M(s,0)=-2s^2+(4+5H)s+(1+H)(H-2),
$$
strictly increasing on $0\le s\le1$. Since $m(0,0)=0$ and $m(x,0)\to+\infty$ as $x\uparrow1$, the sublevel set $m(x,0)<\pm\alpha$ is a single open interval or empty. Consequently each graph is connected and analytic. Each nonempty graph has a right endpoint at $y=0$ with $0<x<1$, where $g\to-\infty$, so $g$ is nonconstant.

## 2. Intersecting the critical curve

Define a cubic in $s$ by
$$
 J=-2DU+3H\big[(dr+2s)U+yD\big]+9LyW(H+d-s+Lyd).
$$
The Jacobian determinant of $(m,g)$ with respect to $(x,y)$ is $4J/(yWDU)$. The polynomial identities, including the sign and nonzero factors, are checked by project.py. Thus stationary points of $g$ on either graph are precisely its intersections with $J=0$.

On $J=0$ in the open half triangle, a stationary point of $m$ must satisfy
$$
 C=M J_y-2sN J_s=0.
$$
The derivatives of $J$ here are in the independent variables $s,y$. A singularity of $J=0$ would satisfy this test too. Write $K$ for the number of common points in the open half triangle.

For the moment take generic $L,H$. The explicit generic requirements are justified in Sections 3 and 4. They give a smooth critical curve, transverse to each boundary at its boundary points, and a finite set of stationary points. Cut that curve at the boundary, at the $K$ stationary points of $m$, and at all interior points where $m=0$. The following bounds count ends of the resulting arcs.

* On the base $y=0$, $J=MU$, hence at most one end, none if $H>2$.
* On the sloping edge the two nonzero weights form a two-center problem with squared separation $c=1+L$. There are at most two ends, none for $2H>c$. Indeed along that edge the normalized map $u/\sum_i u_i$ has positive transverse derivative in the missing weight. The tangential derivative vanishes just at the stationary points of the two-center ratio. Equivalently, with $p=y(1-y)$ the edge condition is
$$
 (H+c y^2)(H+c(1-y)^2)-3cp(H+cp)
 =H^2+cH-5cHp-2c^2p^2=0 .
$$
It is strictly decreasing on $0\le p\le1/4$ and its value at $1/4$ is $(H-c/2)(H+c/4)$. Direct substitution gives $J$ equal to this polynomial times the strictly positive missing distance. Degeneracy at $2H=c$ is avoided at this stage.
* On the axis the factors are $Ly^2+3y+H-2$ and the quartic for the axis ratio derivative. The first gives at most one endpoint, none for $H>2$. For the second put $k=y/(1-y)$. The coefficients in ascending order, up to one positive common factor, are
$$
 2(L+H)(H+1),\quad 2H(4H+5-L),\quad
 -4L^2-8LH+12H^2+8H,\quad 2H(4H-L),\quad 2H(L+H).
$$
They have at most two variations since a negative linear coefficient forces a negative quadratic coefficient. For $H\ge L$ all are positive. Hence there are at most three axis ends, at most one for $H\ge L$, and at most two for $H>2$.
* In the interior there is at most one cut at $m=0$ apart from the axis, hence at most two ends from that cut. This follows from Section 3 of [the symmetric proof](isosceles.md). There the base is rescaled to one, the common squared radius is $H/4$ and four times the common squared leg is $1+L$. The off-axis level $m=0$ has at most one stationary point of its second ratio in the half triangle. Indeed its critical-height function is strictly monotone and its parameter $t=q+q^{-1}-1$ is a regular parameter when $q>1$. The level is absent for $H>2$, also immediate from Section 1.
* The stationary points of $m$ contribute at most $2K$ more ends. Double counting a cut only increases the bound.

The finite-arc assertion follows either from compact smooth curves with transverse boundary, or from semialgebraic triangulation. The zero-ratio condition can be squared without a sign ambiguity. An uncut circle is impossible, since $m$ would have an extremum. On each open arc $m$ has one strict sign and is strictly monotone. It can meet at most one of the two reflected levels, at most once. Choose $\alpha$ away from the finitely many critical values here and their negatives. Boundary and zero cuts are never interior points at either level.

Thus the combined number of stationary points of $g$ on the two graphs is at most half the end bound. By Rolle the number of preimages is at most that number plus two. For a regular mass target the number of preimages is odd. Indeed the normalized map $u/\sum u_i$ takes each face of the closed triangle to itself, and the straight-line homotopy to the identity avoids an interior target on the boundary. Its Brouwer degree there is one and every regular preimage has local degree $+1$ or $-1$.

| Sufficient conditions | Ends at most | Regular preimages at most |
|---|---:|---:|
| $K\le2$ | $1+2+3+2+4=12$ | 7 |
| $K\le3$ and $H\ge L$ | $1+2+1+2+6=12$ | 7 |
| $K\le3$ and $2H>1+L$ | $1+0+3+2+6=12$ | 7 |
| $K\le4$ and $H>2$ | $0+2+2+0+8=12$ | 7 |
| $K\le4$ without extra restrictions | $1+2+3+2+8=16$ | 9 |

In the first four lines the preliminary bound is eight, which rounds down to seven by oddness. In the last line it is ten. Budget.lean checks the implications from the end and intersection hypotheses.

## 3. Removing an extraneous factor of degree seven

The following exact eliminations yield three univariate bounds for $K$ with parameters $L,H$. Use the projections
$$
              y,\qquad w=y+s,\qquad w=y+s/2.
$$
All take values in $(0,1)$ since $0<s<(1-y)^2$. For the first, eliminate $s$. For the other two write $s=b(w-y)$ for $b=1,2$ and eliminate $y$. In each chart denote the substituted $J,C,sN$ by $P,Q,E$. The degree of $P$ in the eliminated variable is respectively 3, 6, 6. Its leading coefficient is constant in the retained coordinate and nonzero ($-2$ or $-2L^3$).

For each chart project.py verifies the following identities and degree facts by exact integer polynomial operations.

1. $B=\operatorname{Res}(P,Q)$ has degree 21 in the retained variable. At $L=2,H=1$ it has that degree with no multiple root. Hence the same holds off the zero set of a nonzero polynomial in $L,H$.
2. $B$ is a parameter factor times $F T$, with $F$ of degree 14 and $T$ of degree 7 in the retained variable. For each integer $j=1,\ldots,\deg P$, $T$ divides $\operatorname{Res}(P,Q+jE)$. Here $\deg P$ refers to the eliminated variable.
3. The degree-six polynomial $J(0,y)$ also has a squarefree specialization at $L=2,H=1$. The edge conditions in Section 2 and the nonzero values at vertices for positive $H$ ensure transverse, separate boundary cuts at generic parameters. For the base midpoint exclude $H=2$.

For generic parameters, a simple root of $B$ permits only one common point over it, and the two gradients there are independent.

In the Sylvester matrix a common finite root gives an evaluation functional killing its image. Two distinct common roots give independent functionals, hence a zero of the determinant of order at least two. If the two derivatives in the eliminated variable vanish, the derivative evaluation is a second independent functional. Otherwise dependent gradients give a first-order lift of the common root as the retained coordinate varies. Solve for its derivative using either nonzero derivative. Evaluation at the lifted root kills the matrix modulo the square of the coordinate increment, with one evaluation entry equal to one. Completing this row to an invertible matrix shows again that the determinant vanishes to order at least two. This proves the asserted uniqueness and transversality. In particular $J$ cannot be singular in the open half triangle since any singular point is also on $C=0$.

At a root of $T$, for each $j=0,\ldots,\deg P$ some root of $P$ must satisfy $Q+jE=0$. There are more choices of $j$ than roots of $P$. At least one root must satisfy two of the shifted equations, hence $Q=E=0$. By uniqueness over the projection it is the only common point. In the physical half triangle $E=sN>0$. Consequently all physical stationary points project to distinct roots of $F$. This proves the reduction without assuming that roots of the other factor are numerically separated. We use the same conclusion simultaneously for all three projections.

## 4. Parameter cover

The verification in check.py constructs all the polynomials from the displayed definitions. The following ranges are closed for stating the result. For the algebraic certificate we use dense open interiors, including the interiors of subdivision cells. Section 7 treats boundaries.

* If $10H\le\min(4,1+L)$ the [small-radius theorem](https://openrsi.foundation/openrsi-physics/commons/r/PCR-15440/) applies. If $2H>\max(4,1+L)$ there is one point by the variance argument in Section 4 of the symmetric proof.
* Chart A covers $0\le L\le27/10$ and $1/10\le H\le2$. Use $w=y+s$ and bound $K$ by two. A cell lying entirely in $H\ge L$ or $2H\ge1+L$ may instead use three.
* Chart B covers $H\ge2,\ L\ge2H-1$. Write $H=2+v,\ L=3+2v+(1+v)u$ with $u,v\ge0$. The projection $w=y+s$ gives $K\le4$. This handles arbitrarily large $H$ outside the uniqueness region.
* In the remaining range $L\ge27/10$, it suffices to cover $1/3\le H\le2$ by the small-radius theorem. Use the following three bands.

| Band | Squared radius $H$ | Bound on $K$ |
|---|---|---:|
| C | $[1/3,27/25]$ | 2 |
| D | $[32/25,2]$ | 2 |
| E | $[27/25,32/25]$ | 4 |

Each band uses five calculations. The first three cover the intervals $[27/10,6]$, $[6,16]$, $[16,100]$ in $L$. Use $w=y+s$ except in D1, where $w=y+s/2$ provides a better bound. The last two calculations cover $L\ge100$ together. Calculation 4 uses $L=100+v,\ v\ge0$ and certifies that $F$ for $w=y+s$ has no root in $(2/3,1)$. Thus a physical point must have $y<2/3$. Calculation 5 bounds the $y$ projection on that smaller window. Put $r=1/\sqrt L\in(0,1/10]$ and take $y=2rz/(3(1+rz))$ with $z>0$. Multiply by $r^{14}3^{14}(1+rz)^{14}$. For a monomial $y^i L^k H^m$ this gives
$$
        2^i3^{14-i}r^{14+i-2k}z^i(1+rz)^{14-i}H^m.
$$
All powers are nonnegative, checked in swapy. The factor is strictly positive. This avoids an artificial coalescence at the thin-triangle limit.

### Reproducing the root counts

In each bounded variable of degree $n$, substitute the affine interval and express the result in the Bernstein basis $\binom ni v^i(1-v)^{n-i}$. In a positive half-line variable use $v/(1-v)$ and clear $(1-v)^n$ in the denominator. The Bernstein coefficient is the homogeneous coefficient divided by the binomial. Multiply by the least common multiple of the binomials. The matrix routine in exactbox.py performs precisely these integer transforms. The last variable is the retained root coordinate of degree 14. Repeated averaging with denominators cleared subdivides Bernstein controls into halves.

Inside an open parameter box, each root control is a combination of the parameter controls with strictly positive weights. The weights are the same for all root indices, hence also for their forward differences. A nonzero column with all entries nonnegative or all nonpositive certifies a strict sign. Anything else is unknown. The variations of the root controls bound roots with multiplicity on the open interval by Descartes after $v=z/(1+z)$. For any consecutive list of width $r$ the variations are at most $r$ and at most one plus the variations of its forward differences. Indeed, between successive entries of an alternating nonzero subsequence some difference has the sign of the later entry. Split at known signs and use this inequality through five difference rows. When both endpoint signs are known, reduce to the parity of their disagreement. The same parity applies to the actual root count when adding child bounds. Differences.lean checks the discrete sign argument.

The verifier uses the minimum of valid parent and child-sum bounds, through six levels of subdivision in the root variable. For any fixed generic parameters all signs used in the finite proof are strict. Move internal cuts slightly to avoid roots and preserve the recorded signs. All arguments apply to arbitrary subintervals, so this counts roots on original cuts too. A second chart multiplies the $i$th control by $2^i$, corresponding to doubling the positive variable $v/(1-v)$, which preserves the root count.

Integer packing has one signed digit per control. If the initial absolute bit length is $b$ and parameter degrees are $l,h$, each digit has at least $b+12(l+h)+14(6+1)+5+3$ bits. The terms account for the maximum parameter subdivisions, root subdivisions and second chart, and forward differences. The sign masks add the half-base separately to each digit. No carry crosses a digit. The program fails if any box remains open after depth 12. It recomputes the successful leaves and compares them with Mesh.lean. Each subdivision has four children numbered $4p,\ldots,4p+3$ starting with root 1. The Lean kernel checks that none of the 17 trees has an uncovered path. The run used 580 cell tests and 452 accepted leaves. These finite checks do not formalize the full calculus or topology.

## 5. Separating two turning values inside band E

Throughout the closed rectangle $2.82\le L\le2.98,\ 1.115\le H\le1.125$, the axis has at most one end. Indeed separation.py bounds the five axis quartic coefficients from below by evaluating each term at its minimizing corner. For the products in the odd coefficients both factors are positive throughout and are bounded separately. Multiplying the lower quartic by $(1+k)^{150}$ gives all coefficients strictly positive. With $K\le4$, the preliminary number of ends is at most $1+2+1+2+8=14$.

In this rectangle $m$ restricted to $J=0$ has a positive local maximum below $\log(53/50)$ and a positive local minimum above $\log(53/50)$ on the right half triangle. These are **local** extrema, potentially on different arcs. For $\alpha\ge\log(53/50)$ neither incidence of the indicated maximum can be used. The adjacent cut arcs are positive and monotone away from this maximum to lower values. For smaller $\alpha$ neither incidence of the indicated minimum can be used. Thus at least two ends cannot support intersections in either case. At most twelve remain and the seven-point bound follows as in Section 2.

Here are exact details of the two witnesses. In $(s,y)$ use the tangent vector $(J_y,-J_s)$. The derivative of $m$ along this vector is $C/(xWD)$. At $J=C=0$ its second derivative along the tangent flow is
$$
             -T/(xWD),\qquad T=J_s C_y-J_y C_s.
$$
Write $(d+x)^2(r-2x)^3=p+xq$ by reducing $x^2=s$. Then $(d-x)^2(r+2x)^3=p-xq$ and both expressions are positive. If $q>0$, then $m>0$ and the sign of $m-\log(53/50)$ is that of
$$
       Z=s q^2(53^2+50^2)^2-p^2(53^2-50^2)^2 .
$$
This comparison uses $e^{2m}=(p+xq)/(p-xq)$ and the two positive sides of the resulting inequality.

The four rows in separation.py encode integer constants $(s_0,y_0,a,b,c,d_0,A,B,F,G,\sigma,\tau)$. For the first two set $L=2.9+0.080\,v,\ H=1.12+0.005\,w$, with $v,w\in[-1,1]$. For each fixed parameter pair use the two unknowns $\xi,\eta\in[-1,1]$ and set
$$
 10^6s=s_0+2500\xi+80av+5bw,\qquad
 10^6y=y_0+2500\eta+80cv+5d_0w.
$$
The program verifies that $AJ+BC$ has the strict sign of $\xi$ on its two opposite faces and $FJ+GC$ has the strict sign of $\eta$ on its two faces. The row transformation is invertible. By the rectangle intermediate value theorem there is a common zero inside. Equivalently, the straight-line homotopy of this pair to $(\xi,\eta)$ has no boundary zero and its degree is one. The seven expressions $\sigma T,q,\tau Z,s,y,W,1-y$ are strictly positive on the entire box. Each polynomial sign is checked by clearing positive denominators and bounding the absolute contribution of all nonconstant terms by the sum of their absolute coefficients. The first row has $(\sigma,\tau)=(1,-1)$ and the second has $(-1,1)$, proving the two assertions.

At the central pair $L=2.9,H=1.12$, two additional rows use the same test with the parameter half-widths zero and unknown half-widths $10/10^6$. The four boxes have disjoint $y$ ranges there. Thus at least four actual physical stationary points of the ratio on the critical curve occur. Simply replacing the upper bound four by two throughout E would be false. These stationary points are not themselves a count of equilibria.

## 6. Separating the two mass windows

We now prove seven for $\mu\ge103/100$. It suffices to consider $L\ge27/10$ and $27/25\le H\le32/25$ by Section 4. Use the two graphs from Section 1. In both, $\lambda_1>\lambda_2$ and $R_2>R_1$. Write $X=\lambda_1/\lambda_2>1$, $z=\lambda_3/\lambda_2>0$, $q=\sqrt{R_2/R_1}>1$ and $t=\mu^{1/3}$. The two choices of mass ratio give different positive intervals.

* On the $+\alpha$ graph, $X=\mu q^3$. Use $q=1+w$ with $w>0$.
* On the $-\alpha$ graph, $X=q^3/\mu>1$, hence $q>t$. Use $q=t(1+w)$, so $X=(1+w)^3$ with $w>0$.

Here is the polynomial for counting the intersections with the critical curve. We include its construction so that no distinctness assumption on projected roots is needed. Set $a=1+L$, $c=4$, $S=X+1+z$ and use the squared distances with denominators cleared
$$
 R=c+az^2+cz+HS^2,\qquad T=cX^2+az^2+cXz+HS^2,\qquad
 D_*=aX^2+(2a-c)X+a,\qquad V=D_*+HS^2.
$$
They equal $S^2 R_1,S^2 R_2,S^2 R_3$, respectively. The map of ratios in these coordinates is $(X(R/T)^{3/2},z(V/T)^{3/2})$. Its Jacobian determinant is $\sqrt{RV}\,J_*/(4T^4)$, where
$$
 J_*=-8RTV+12HS(XTV+RV+zRT)+9(4a^2-(2a-c)^2)Xz(XR+T+zV).
$$
This has the same zero set as $J$ in the interior, since both coordinate charts and the change from the two positive ratios to the two logarithmic coordinates are nonsingular. The program independent.py checks this determinant by differentiation, in the general squared-side notation with the first two squared sides set equal here. It computes
$$
 D_*^2 P(X,Y)=\operatorname{Res}_z(YR-T,J_*).
$$
The routine uses the quadratic norm, reducing the power sums of two roots by their quadratic recurrence. The coefficient of $z^6$ in $J_*$ is $4H(a+H)^2>0$, and $D_*=(X-1)^2+L(X+1)^2>0$. Each distinct common $z$ over one $w$ contributes at least one to the order of the resultant there. Indeed the evaluations at those distinct roots give independent left null vectors of the Sylvester matrix, as in Section 3. Row reduction by a constant invertible matrix makes that many rows vanish at the selected $w$. The substitution of $X$ and $q$ is polynomial in $w$, and $q^2 R-T$ has nonzero quadratic coefficient $(q^2-1)(a+H)$ on both open intervals. Thus counting roots with multiplicity bounds the number of distinct intersections even in a repeated fiber.

The program windows.py proves the following bounds for the two degree-36 polynomials in $w$ on generic interiors. The parameters denoted by $u$ in the two rows are independent when verifying the two upper bounds.

| Graph | Polynomial | Parameter range | Positive roots at most |
|---|---|---|---:|
| $+\alpha$ | $P(u(1+w)^3,(1+w)^2)$ | $u=\mu\ge1.03$ | 5 |
| $-\alpha$ | $P((1+w)^3,u(1+w)^2)$ | $u=t^2\ge1.019$ | 2 |

The second threshold follows from $1.03^2>1.019^3$. For the finite check use $a=3.7+2.5A$, $H=(108+128B)/(100(1+B))$, and $u=u_0+0.2C$ with $u_0$ equal to the indicated lower limit. The variables $A,B,C$ run over the positive half-line, and the denominator in $H$ is cleared to its degree. The degrees in $A,B,C$ are $6,5,8$ or $6,5,6$. As in Section 4 convert each positive variable to a bounded Bernstein variable. The factor $2^{36-i}$ on root control $i$ starts with $w$ scaled by $1/2$. Other trials scale the positive variable by $2^j$ for $j=0,1,-1,2,-2,3$, clearing a common denominator. This preserves the number of positive roots. The same forward-difference and subdivision bounds of Section 4 apply. Each parameter is bisected at most twelve times. Root subdivision uses at most four levels. With initial bit length $b$ after the first scaling and sum of parameter degrees $d$, the packing allows at least $b+12d+36(4+3)+5+3$ bits per entry. The two binary trees contain 455 and 23 tests and have 228 and 12 accepted leaves. The program checks their codes against Windows.lean, where the no-hole assertion uses children $2p,2p+1$.

There is a further saving from the signs at the ends of the two graphs. Take generic $\alpha$ as in Section 2 and exclude a tangency on the base. Every intersection with $J=0$ is then transverse and changes the sign of $J$.

* On the $+\alpha$ graph the left end as $x\downarrow0$ tends to the apex, since any other limit on the axis has $m=0$. At the apex $J=HD>0$. At the right end on the base, $m(x,0)$ is strictly increasing with positive derivative, so $J=MU>0$. The number of intersections is even and at most five, hence at most four.
* If the $-\alpha$ graph is present, its two ends on the base have negative and positive derivatives of $m(x,0)$ respectively. The signs of $J$ are opposite. The number of intersections is odd and at most two, hence at most one.

Rolle gives at most $4+1$ solutions on the first graph and $1+1$ on the second. An empty second graph contributes zero. Windows.lean proves the sign parity and the conditional counting step. The argument below includes the mass threshold and all cuts of the two parameter trees.

## 7. Nongeneric cases

For fixed unequal masses in the base, the two analytic graphs in Section 1 exist without genericity. On each nonempty graph the equation for $g$ has isolated zeros because $g$ is nonconstant. There are finitely many physical preimages. For example, the map $u/\sum u_i$ on the closed triangle preserves each face, so the preimage of an interior target is compact and avoids the boundary and, here, the symmetry axis.

First consider any finite set of regular preimages at any parameters in a stated region. They persist locally under small changes by the implicit function theorem. In every region used above the generic interior points are dense. The exclusions are algebraic zero sets, finitely many cuts, and finitely many critical target levels for each generic geometric choice. The same applies to limiting endpoints of the seven-point regions by approaching from within. Thus counts of regular preimages at the actual parameters obey the asserted bound even if other preimages there are singular.

Now hold $L,H,\alpha$ fixed. Each zero of $g-\beta$ on either graph has finite positive order in the graph parameter $x$. In disjoint small neighborhoods, the two nearby levels $\beta\pm\delta$ together have at least two regular preimages per old point. Odd order gives one on each side, even order gives two on one side. This follows by factoring the nonzero leading term and applying strict monotonicity on each punctured half-neighborhood. Each of the two regular-preimage counts is bounded by the preceding paragraph. Averaging proves the same bound for the original number of distinct points. Equal base masses are covered directly by the symmetric proof. No persistence of a particular degenerate point under a one-sided perturbation is required.

For $1<\mu<1.03$ in band E, outside the additional rectangle and the previously proved special cases, the general count still uses up to sixteen arc ends and gives nine. A uniform exclusion of simultaneous intersections there is missing.

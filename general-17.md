# At most seventeen equilibria for three Plummer spheres at arbitrary common radius

**tianle shi** | Independent researcher | [PC-91484 research materials](README.md)

Research contribution to [Physics Commons PC-91484](https://openrsi.foundation/openrsi-physics/commons/p/PC-091484/). 31 December 2026. Submitted for independent review.

## Theorem and scope

Let $p_1,p_2,p_3$ be three noncollinear fixed points in Euclidean space, let $m_i>0$, and let $h>0$ be common to the three sources. Put $H=h^2$ and $R_i(x)=|x-p_i|^2+H$. Then the system
$$
  \sum_{i=1}^3 m_i(p_i-x)R_i(x)^{-3/2}=0
$$
has at most **17 distinct real solutions**, counting every degenerate point once.

The conjectured bound is seven. This draft does not establish it. Section 1 of [Zhang and Cui's note](https://github.com/DelicateNorman/three-plummer-equilibria/blob/4a7a753e868e09f75d553d1c1a311823dbd15fca/proof.md) gives a general upper bound of 43 using two octics. We use their barycentric starting point and their large-radius observation. For small cores the sharper bound seven is available in [Xie's solution](https://openrsi.foundation/openrsi-physics/commons/r/PCR-15359/) and [PCR-15440](https://openrsi.foundation/openrsi-physics/commons/r/PCR-15440/). The [community review of PCR-15440](https://github.com/OpenRSI-Foundation/physics-commons/issues/15440#issuecomment-8228278022) describes a further extension and a limitation of the disk method. None of the small-core arguments is needed here.

Our approach fixes one mass ratio and counts critical points of the other ratio on a real curve. The key calculation bounds the number of positive roots of a degree-36 polynomial by 18. A sign constraint involving three coefficients is essential. The last step uses an arc outside the physical triangle and degree one on the triangle. The finite coefficient tests in Section 4 are reproducible by running **python verify.py** with python-flint 0.9.0.

## 1. A region where the equilibrium is unique

Label the vertices so that
$$
 b=|p_1-p_3|^2\ \le\ a=|p_2-p_3|^2\ \le\ c=|p_1-p_2|^2.
$$
Write $\mu=m_1/m_2$ and $\nu=m_3/m_2$. An equilibrium is in the open triangle, because its barycentric coordinates are
$$
 \lambda_i=\frac{m_iR_i^{-3/2}}{\sum_jm_j R_j^{-3/2}}.
$$
We therefore work on its plane. Set $U(x)=\sum_i m_i/\sqrt{R_i(x)}$. At any equilibrium where the planar Hessian of $U$ is not negative definite, there is a unit vector $e$ for which, with $Y_i=(p_i-x)\cdot e$,
$$
 \frac13\le \sum_i \lambda_i \frac{Y_i^2}{R_i}
 \le \frac{\sum_i\lambda_i Y_i^2}{H+\sum_i\lambda_i Y_i^2}.
$$
The first inequality follows by differentiating twice, the second from $R_i\ge H+Y_i^2$ and concavity of $s/(H+s)$. In particular the projected variance is at least $H/2$. It is at most $c/4$ by comparison with the midpoint of the projected range. Hence $H>c/2$ rules out any such point.

If every equilibrium is a nondegenerate planar maximum, there is precisely one. They are isolated and contained in a compact triangle, so there are finitely many. The gradient points inward on a sufficiently large circle and has winding number one. Every such maximum contributes index one.

We will also use uniqueness under the following more specific conditions:
$$
 7c/16\le H\le c/2,\qquad c\le a+b,\qquad a\ge6b,\qquad \mu\ge8. \tag{1}
$$
To prove it suppose there is an equilibrium with a nonnegative curvature direction. Let $s=\lambda_2$. Bounding the projected variance by the total variance gives
$$
 \frac{7c}{32}\le\frac H2\le
 \sum_{i<j}\lambda_i\lambda_j |p_i-p_j|^2
 \le s(1-s)c+(1-s)^2 b/4.
$$
Thus $s>1/5$, since $4/25+1/24<7/32$. If $s\ge1/2$ then
$$
 \mu=\frac{\lambda_1}{s}(R_1/R_2)^{3/2}\le(1+16/7)^{3/2}<8.
$$
Otherwise let $y$ be the barycenter of $p_1,p_3$ with their relative weights. Then $x=s p_2+(1-s)y$. We have
$$
 |x-p_1|^2\le (s\sqrt c+(1-s)\sqrt b)^2
 \le c(1+1/\sqrt6)^2/4<c/2.
$$
The two-point variance identity gives $|p_2-y|^2\ge a-b/4$. Since $a\ge6c/7$,
$$
 |x-p_2|^2\ge(1-s)^2(a-b/4)>c/5 .
$$
Consequently $R_1/R_2<(H+c/2)/(H+c/5)<3/2$, hence $\mu<4(3/2)^{3/2}<8$. Both cases contradict (1).

## 2. The ratio curve and its critical points

Use projective barycentric coordinates $[\ell_1:\ell_2:\ell_3]$ over the reals and define
$$
 S=\sum_i\ell_i,\quad W=\sum_i\ell_i p_i,\qquad
 Q_i=|W-Sp_i|^2+H S^2,\quad u_i=\ell_i Q_i^{3/2}.
$$
The $Q_i$ are positive for all nonzero real lifts by affine independence. Scaling the lift multiplies all $u_i$ by the same nonzero factor. The fiber over $[m_1:m_2:m_3]$ consists exactly of equilibria, since all the $\ell_i$ must have the same sign and we can normalize $S=1$.

Let $\Delta=\det(p_2-p_1,p_3-p_1)$ in an orthonormal frame. The critical locus of $[\ell]\mapsto[u]$ is given by
$$
 J=-8Q_1Q_2Q_3+12H S\sum_i\ell_i Q_j Q_k
       +36\Delta^2\ell_1\ell_2\ell_3\sum_i\ell_iQ_i=0, \tag{2}
$$
where $j,k$ are the indices other than $i$. In fact dividing the $i$th row of the derivative of $u$ by $\sqrt{Q_i}/2$ gives the row
$2Q_i\delta_{ij}+3\ell_i\partial_jQ_i$. Its determinant is $8J$ by expansion, checked in the verifier using $4\Delta^2=4ab-(a+b-c)^2$. The radial vector maps to $4u$, which proves the projective claim.

Let $\mathcal X$ be the real projective curve $u_1=\mu u_2$. The only point on it with $u_2=0$ is $e_3=[0:0:1]$. The map is regular there since $J(e_3)>0$. On the rest put $g=u_3/u_2$ and use the chart
$$
 \ell_1=X=\mu q^3,\quad\ell_2=1,\quad\ell_3=z,\qquad q>0.
$$
Write
$$
 \begin{aligned}
 R=Q_1&=c+bz^2+(b+c-a)z+H S^2,\\
 T=Q_2&=cX^2+az^2+(a+c-b)Xz+H S^2,\\
 L=Q_3&=bX^2+a+(a+b-c)X+H S^2.
 \end{aligned}
$$
The curve equation is $f(q,z)=q^2R-T=0$, equivalent to $u_1/u_2=\mu$ without introducing any sign ambiguity. Off $J=0$ the coordinates $(u_1/u_2,g)$ are locally regular, so the curve is smooth there and $g$ has nonzero derivative along it.

For indeterminates $X,Y$ compute
$$
 \operatorname{Res}_z(YR-T,J)=[bX^2+(a+b-c)X+a]^2 P(X,Y). \tag{3}
$$
The bracket is strictly positive for real $X$ by the strict triangle inequality in the form $4ab>(a+b-c)^2$. The verifier checks the polynomial identity, also by direct expansion of the Sylvester determinant. The coefficient of $z^6$ in $J$ is $4H(a+H)(b+H)>0$.

Let $V$ consist of the points on $\mathcal X$ with $J=0$. For $p\in V$ let $r_p$ be the lowest total degree of a nonzero term in the Taylor polynomial of $f$ at $p$. We claim
$$
 \sum_{p\in V} r_p \ \le\
 \#\{\text{positive roots of }P(\mu q^3,q^2)\text{ with multiplicity}\}. \tag{4}
$$
Here is a direct justification that allows several points at the same $q$. At $q=q_0$ let a root $z_0$ of $J$ have multiplicity $m$. Its $m$ nearby complex roots satisfy $|z-z_0|=O(|q-q_0|^{1/m})$, by factoring $J(q_0,z)$ locally and using $J(q_0,z)-J(q,z)=O(|q-q_0|)$. For a common real zero $p=(q_0,z_0)$ the product of $f$ on this cluster is therefore $O(|q-q_0|^{r_p})$. All other clusters have bounded products. The resultant is the product on the six roots times a nonzero constant, including when the degree of $f$ drops at $q_0$. Thus (4) follows. In particular $V$ is finite once the nonzero constant term below is checked.

## 3. From the resultant to a bound of 18 critical points

It remains to treat $0<H\le c/2$ outside (1). Write
$$
 P(\mu q^3,q^2)=\sum_{k=0}^{36} c_k q^k,\quad
 c_k=\sum_{3i+2j=k}p_{ij}\mu^i,\qquad P=\sum_{i,j}p_{ij}X^iY^j .
$$
Every nonzero $p_{ij}$ is homogeneous of degree 10 in $a,b,c,H$. The only missing powers in the generic expansion are 1 and 35. In particular
$$
 c_0=144a^3H^2(a+H)(a+4H)\big[ac^2+H(a-b+c)^2\big]>0 .
$$
The leading coefficient is $\mu^8$ times the same expression with $a,b$ exchanged.

Let $r=\mu^2$. Write $(-1)^k c_k=\mu^{i_k}d_k(r)$, taking $i_k$ to be the smallest occurring $i$ for that $k$. Each row $d_k$ can be read from (3) by listing the signed coefficients $(-1)^k p_{ij}$ in order of increasing $i$ in steps of two. For the linear rows use $d_k=A_k+B_k r$ and set $D_{ij}=A_i B_j-A_j B_i$. Write $d_{18}=L_0+M_0 r+K_0r^2$.

First work in the interiors of the parameter regions of Section 4 and avoid zeros of the nontrivial coefficients $c_k$. The following sign assertions are finite polynomial inequalities verified in Section 4.

* The signs of $c_k$ for $k=0,2,3,4,5,6,7$ are $+,-,-,+,+,*,-$. For $k=29,30,31,32,33,34,36$ they are $-,*,+,+,-,-,+$. Here $*$ permits either sign.
* $d_7,d_{10},d_{26},d_{29}$ are positive.
* The following pairs of rows cannot have the indicated common sign.

| Indices | Forbidden common sign |
|---|---|
| 12 and 14, 22 and 24, 27 and 28 | positive |
| 14 and 16, 20 and 22 | negative |
| additionally if $c<a+b$, 8 and 9 | positive |
| additionally if $c>a+b$, 9 and 14, 9 and 11 | positive |
| additionally if $c>a+b$, 11 and 13 | negative |

* $d_{16},d_{18},d_{20}$ cannot all be positive.

These assertions force at least ten changes of sign in the **alternatingly adjusted** sequence $d_7,\ldots,d_{29}$. Here are the details. The final block from 26 to 29 contributes at least two, since one of 27 and 28 is negative. The block from 10 to 26 contains three separated groups of negatives. Indeed there is a negative in $\{12,14\}$, one in $\{16,18,20\}$ and one in $\{22,24\}$. At the first boundary at least one of 14 and 16 is positive. At the second boundary at least one of 20 and 22 is positive. Both ends are positive. This accounts for at least six changes.

If $c<a+b$, the interval from 7 to 10 contributes at least two more. For $c>a+b$ the same follows when $d_9<0$. If instead $d_9>0$, both 11 and 14 are negative and 13 is positive. Thus there is an extra negative group at 11, separated from the group containing 14. This again gives at least ten changes in total.

On the 22 transitions from 7 to 29, a sign change in $d$ is precisely a non-change in $c$. Hence $c_7,\ldots,c_{29}$ have at most 12 changes. Each of the two exterior blocks contributes three. By Descartes' rule there are at most **18** positive roots with multiplicity.

This also holds at the boundaries and for vanishing intermediate coefficients. The parameters outside the closed exceptional region (1) with $H\le c/2$ can be approximated by interior parameters satisfying the proof, retaining the order $b\le a\le c$. The finite set of nontrivial coefficient polynomials can simultaneously be made nonzero by arbitrarily small perturbations. Each nonzero coefficient at the limit keeps its sign in nearby polynomials. Deleting entries cannot increase sign variation. In particular the argument concerns the coefficient sequence at the actual parameters, and does not assume that degenerate real equilibria persist under perturbation.

## 4. Exact sign certificate

The following gives all the inequalities and how to reproduce them. For both geometric regions we test the coefficient signs of the exterior blocks and $d_{10},d_{26}$ term by term in $\mu$. In the linear rows we check
$$
 \begin{aligned}
 &A_9,A_{12},A_{16},A_{22}<0,\qquad A_{14},A_{20},A_{24}>0,\\
 &B_{16},B_{28}>0,\qquad B_{20},B_{27}<0,\\
 &D_{12,14},D_{14,16},D_{20,22},D_{22,24}>0,\qquad D_{27,28}<0 .
 \end{aligned}
$$
The forbidden pairs follow directly from
$$
 rD_{ij}=A_i d_j-A_j d_i,\qquad D_{ij}=d_i B_j-d_j B_i.
$$
For instance $d_{12},d_{14}>0$ would make $rD_{12,14}<0$. For 27 and 28 use the second identity. We also check
$$
 K_0>0,\qquad L_0 B_i^2-M_0 A_i B_i+K_0 A_i^2<0\quad(i=16,20).
$$
If $d_{16},d_{20}>0$, then $r$ lies strictly between the roots of these two linear polynomials. The displayed tests say that the convex quadratic $d_{18}$ is negative at both endpoints, as required.

The two main substitutions below give the ordered tuple $(b,a,c)$ up to scale, with $u,v,w>0$.
$$
\begin{aligned}
 N&=(2u+v,\ 2u+v+w,\ 2u+2v+w),\\
 O&=(u^2(1+w),\ (u+v)^2(1+w),\
       [u^2+(u+v)^2](1+w)+2u(u+v)w).
\end{aligned}
$$
For $N$ take $u=(a+b-c)/2$, $v=c-a$, $w=a-b$. For $O$, set $w/(1+w)=(c-a-b)/(2\sqrt{ab})$ and set $u=\sqrt{b/(1+w)}$ and $v=\sqrt{a/(1+w)}-u$. This covers all strict orderings on either side of $c=a+b$.

For a tuple $(B,A,C)$ in the table use the actual substitution
$$
 (b,a,c,H)=(DB,DA,DC,CN_0),
$$
where $N_0/D$ is the stated ratio $H/c$ with $t>0$. Homogeneity makes the overall scale irrelevant. The main charts use $H/c=t/[2(1+t)]$.

In region $O$ additionally check
$$
 A_{11}>0,\ B_{11}<0,\ B_{13}>0,\qquad D_{9,14},D_{9,11},D_{11,13}>0 .
$$
The same two identities give the three additional pair constraints there.

In region $N$ check $A_8>0$. To rule out $d_8,d_9>0$ it suffices to have $D_{8,9}<0$. This determinant test is used only in the first three subregions below. For the last subregion we use (1). Write $s=u+v+w$.

| Chart | Tuple $(B,A,C)$ | $H/c$ | Check |
|---|---|---|---|
| N-low | $N$ | $7t/[16(1+t)]$ | $D_{8,9}<0$ |
| N-1 | $(s,s+5v,s+6v+w)$ | $t/[2(1+t)]$ | $D_{8,9}<0$ |
| N-2 | $(s,s+5(v+w),s+6v+5w)$ | $t/[2(1+t)]$ | $D_{8,9}<0$ |
| N-high | $(u+v,6(u+v)+w,6(u+v)+v+w)$ | $(7+8t)/[16(1+t)]$ | $A_9+64B_9<0$ |

N-1 and N-2 cover $a<6b$ by ordering $(a-b)/5$ and $c-a$, both between zero and $b$. Take $s=b$, $v$ the smaller, $w$ their difference and $u$ the remaining distance to $b$. In N-high the only case still needed has $r<64$ by Section 1. Since $A_9<0$ as well, linear interpolation gives $d_9<0$. This exception matters. For example $a=c=100,b=1,H=50,\mu=20000$ gives 20 changes in the full coefficient sequence. A universal 18-change assertion without any exception would be false.

**How the signs are checked.** Expand each polynomial over the integers after its indicated substitution. Multiply by the asserted sign. Each transformed polynomial is nonzero with every nonzero coefficient positive, proving strict positivity in the interior. No fitting, floating-point threshold or grid sampling is used. The table counts coefficients with repetition across tests. The check of the polynomial resultant uses both the library algorithm and an explicit determinant expansion.

| Chart | Polynomials | Nonzero coefficients tested |
|---|---:|---:|
| N | 34 | 69,026 |
| O | 39 | 266,333 |
| N-low | 1 | 4,557 |
| N-1 | 1 | 4,620 |
| N-2 | 1 | 4,620 |
| N-high | 1 | 715 |

The verifier also enumerates the signs of just the rows used in the argument of Section 3. There are 207 permitted short patterns in $N$ and 237 in $O$, both with a minimum of ten changes.

## 5. Counting distinct equilibria, including singular ones

By (4) the sum of $r_p$ over $V$ is at most 18. Cut $\mathcal X$ at $V$ and at $e_3$. The remaining components are finitely many smooth open arcs. Indeed the curve is compact and semialgebraic (use the squared equation together with the sign constraint). Semialgebraic triangulation compatible with the finite cut set gives the finite graph structure, allowing isolated vertices. There is no uncut circle since $g$ has no stationary point away from the cuts. Each open arc has two ends, counted with incidence, and $g$ is strictly monotone along it.

At $e_3$ the valence is two by local invertibility. At $p\in V$ the valence is at most $2r_p$. Choose a line through $p$ in the $(q,z)$ chart whose direction does not annihilate the lowest nonzero homogeneous part of $f$ at $p$. Its restriction has a root of multiplicity $r_p$ at $p$. On each of two sufficiently close parallels on opposite sides, at most $r_p$ roots lie near $p$ by continuity of polynomial roots (or the argument principle on a small complex disk). Every incident half-arc must meet one of these parallels. Indeed the central line meets the curve locally only at $p$, and there are finitely many incident half-arcs.

**An arc that cannot be used.** On $\mathcal X$ away from $e_3$ renormalize $\ell=(v,1-v,k)$ with $0<v<1$. For $k=-1$ all $Q_i$ agree, so exactly one point of the curve is there, at $v=\mu/(1+\mu)$. At this point $J=-8Q_1Q_2Q_3<0$ since $\sum_i\ell_iQ_i=0$. The curve is locally parametrized by $k$ since $u_1/u_2=v/(1-v)$ on that line. There
$$
 g=-(1+\mu),\qquad \frac{dg}{dk}=-2(1+\mu).
$$
In detail, with $W=v(p_1-p_2)+(p_2-p_3)$ at the crossing, differentiation at fixed $u_1/u_2=\mu$ yields
$$
 v'=3v(1-v)\frac{W\cdot(p_1-p_2)}{|W|^2},\qquad
 (\log |g|)'=-1+\frac{v'}{1-v}+3\frac{W\cdot(p_2-p_3)}{|W|^2}=2.
$$
On the side starting with increasing $k$, $g$ starts decreasing and stays strictly decreasing to the end of the arc. In the other direction $k<-1$ throughout, as there is just one crossing. Thus $g<0$ on this whole arc. Neither endpoint can be a positive target, by continuity there or because it is $e_3$.

Let $T_*$ be the subset of $V$ at which $g=\nu$. Write $n$ for the number of points of this level on open arcs. At most one occurs on each arc, and none on an arc incident to $T_*$ by strict monotonicity. The unused arc above saves two ends outside $T_*$. Hence
$$
 2n\le 2+2\sum_{p\in V\setminus T_*}r_p-2,\qquad
 n+|T_*|\le18-\sum_{p\in T_*}(r_p-1).
$$
If any point of $T_*$ has $r_p\ge2$ the result follows.

For a regular positive target the number is odd. The map $\ell\mapsto u/\sum_i u_i$ on the closed barycentric triangle preserves each face. Its straight-line homotopy to the identity keeps the boundary disjoint from the target. Brouwer degree at an interior target is therefore one. Every regular preimage contributes $+1$ or $-1$, giving at most 17 preimages.

It remains to treat a level with every $r_p=1$ at points of $T_*$. At each preimage the curve is then smooth analytic. The function $g-\nu$ on a local analytic parameter is nonconstant, because a constant arc would be critical throughout. A zero of any finite order contributes two preimages in total to the two nearby levels $\nu-\varepsilon$ and $\nu+\varepsilon$ for all sufficiently small $\varepsilon>0$. For odd order there is one on each level. For even order there are two on one level and none on the other. Choose disjoint neighborhoods of the finitely many preimages and avoid the finite set $g(V)$ with both positive nearby levels. Each has at most 17 preimages by the regular case. Averaging bounds the number of distinct points at the original level by 17 as well. This completes the argument.

## Verification boundary and attribution

The code checks the identities and the coefficient inequalities in Sections 2–4. The geometric reduction, multiplicity bound, topological count and interpretation of those checks require mathematical review. Both the derivation and the code were produced in one OpenAI Codex session under human direction. The two determinant calculations are cross-checks within that session. No external review, formal proof or priority claim is implied.

The problem, the earlier 43-point bound and the variance observation for large radii come from Zhang and Cui as cited above. The present draft combines a real projective critical-curve argument with a positive-root elimination and the signed-coefficient constraints. No licensed third-party source code is included.

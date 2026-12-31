# A seven-point bound for every reflection-symmetric configuration

**tianle shi** | Independent researcher | [PC-91484 research materials](README.md)

Research contribution to [PC-91484](https://openrsi.foundation/openrsi-physics/commons/p/PC-091484/). Prepared with OpenAI Codex under human direction. The full conjecture for arbitrary configurations is still unresolved here.

**Theorem.** Let three noncollinear centers form any isosceles triangle. If the masses at the two base vertices are equal, the mass at the apex and the common Plummer radius being arbitrary and positive, there are at most **seven** equilibria. There are at most three on the symmetry axis and at most two on each side of it. The local complex orders defined below sum to at most seven, including where branches meet.

This is sharp by the equal-mass equilateral example in [the companion proof](equilateral.md). The barycentric setup and that special example are related to [Zhang and Cui's problem note](https://github.com/DelicateNorman/three-plummer-equilibria/blob/4a7a753e868e09f75d553d1c1a311823dbd15fca/proof.md). This argument treats all apex angles.

## 1. The two branches

Scale the base to length one. Write $a$ for the common squared leg, $u=4a>1$, $d=u-1$ and $H=h^2>0$. Use vertices $(-1/2,0),(1/2,0),(0,\sqrt d/2)$. At a point $P$ put $R_i=H+|P-p_i|^2$. The force equation is equivalent to positive barycentric weights $\lambda_i$ of $P$ satisfying $\lambda_i R_i^{3/2}\propto m_i$, since the force equation uniquely determines the normalized weights. Put
$$
 (\lambda_1,\lambda_2,\lambda_3)=\frac{(v,1-v,k)}{1+k},\quad
 v=\frac{q^3}{1+q^3},\quad q,k>0,\qquad
 t=q+q^{-1}-1\ge1 .
$$
Then
$$
\begin{aligned}
 (1+k)^2R_1&=(1-v)^2+k(1-v)+ak^2+H(1+k)^2,\\
 (1+k)^2R_2&=v^2+kv+ak^2+H(1+k)^2,\\
 (1+k)^2R_3&=a-v(1-v)+H(1+k)^2 .
\end{aligned}
$$
The first mass ratio is one, so $q^2R_1=R_2$. With $C=t^2(t+3)$ and
$$
 \mathcal H(t,k)=\frac{4(t(k+1)+1)-uCk^2}{4C(1+k)^2}
$$
this equation factors exactly as
$$
 q^2R_1-R_2=(q^2-1)(H-\mathcal H(t,k)).
$$
For the second ratio use the symmetric positive quantity
$$
 B=\frac{(\lambda_3R_3^{3/2})^2}
         {(\lambda_1R_1^{3/2})(\lambda_2R_2^{3/2})},
 \qquad B=(m_3/m_1)^2 .
$$
We shall count intersections with this constant level separately on the two factors.

## 2. The axis $q=1$

On this branch the positive square root of $B$ equals
$$
 2k\left(\frac{d+4H(1+k)^2}{1+dk^2+4H(1+k)^2}\right)^{3/2}.
$$
Up to a positive factor, the derivative is a quartic with the following coefficients in ascending order.
$$
 2(d+4H)(4H+1),\quad 8H(16H+5-d),\quad
 -4d^2-32dH+192H^2+32H,\quad 8H(16H-d),\quad 8H(d+4H).
$$
Four sign changes would require a negative linear coefficient and a positive quadratic coefficient. But $d>16H+5$ makes the quadratic coefficient negative. The two ends are positive, so there are at most two variations after zeros are deleted. Descartes and Rolle give at most three intersections, counted with multiplicity.

## 3. The other branch $H=\mathcal H(t,k)$

On this branch put $W=4+u\,t(t+3)(1-k)$. Since $v(1-v)=1/C$, substitution gives
$$
 q R_1=\frac{t+2}{t(t+3)(1+k)},\qquad
 R_3=\frac{W}{4t(t+3)(1+k)},\qquad
 B(t,k)=\frac{k^2 C W^3}{64(t+2)^3}.
$$
The first formula follows by subtracting the two base distances and dividing by $q^2-1$ off the axis. It also follows by direct substitution at $t=1$. In particular $W>0$ wherever the branch is physical.

Define
$$
 N=2kt^2+3kt+2t^2+6t+6,\qquad M=2ukC+4(kt+t+2).
$$
Direct differentiation gives
$$
 \mathcal H_t=-\frac{N}{t^3(t+3)^2(1+k)^2},\qquad
 \mathcal H_k=-\frac{M}{4C(1+k)^3}.
$$
Both are negative. For each $t\ge1$ there is a unique $K(t)>0$ with $\mathcal H(t,K)=0$. This follows from $\mathcal H(t,0)=(t+1)/C>0$ and the limit $-u/4$ at infinity. At fixed $H>0$ the possible $t$ form a single interval given by $H<\mathcal H(t,0)$, possibly empty, with a unique $k=k(t)$ in $(0,K(t))$. The left endpoint is 1 when nonempty. Its slope satisfies
$$
             k'(t)=-\frac{4(1+k)N}{t(t+3)M}.
$$

**Critical points on each height level.** Define the following polynomials, with derivatives taken before restriction to the level:
$$
\begin{aligned}
 L&=k\big[(t+2)((3t+6)W+3t(t+3)W_t)-3t(t+3)W\big],\\
 R&=2W+3kW_k,\\
 G&=ML-4(t+2)(1+k)NR,\\
 V&=4(1+k)N G_k-t(t+3)M G_t .
\end{aligned}
$$
Differentiating $B$ on the level gives
$$
 \frac{dB}{dt}=\frac{k W^2 C}{64(t+2)^4 t(t+3)M}\,G,\qquad
 \frac{dG}{dt}=-\frac{V}{t(t+3)M}.
$$
The first prefactor is strictly positive. The following three exact polynomial checks are reproduced by isosceles.py.

1. In $k$, $G$ is cubic with negative leading and constant coefficients for $t\ge1,u>1$. After $t=1+x,u=1+y$, their negatives have positive constant terms and nonnegative remaining coefficients.
2. $G(t,K(t))>0$. To verify this, put $u=4(t(k+1)+1)/(Ck^2)$ from the zero-height equation. Multiply $G$ by $(Ck^2)^2$. The resulting nonzero polynomial in $t,k$ has only positive nonzero coefficients.
3. $G$ and $V$ have no simultaneous zero for $t\ge1,u>1$. In fact
$$
   -\operatorname{Res}_k(G,V)\big|_{t=1+x,\,u=1+y}
$$
has 726 nonzero integer coefficients, all positive, and the coefficient of $x^0 y^1$ is positive. Its degrees in $x,y$ are 51 and 13. This proves strict positivity for $x\ge0,y>0$, including $x=0$. The integer program expands the seven by seven Sylvester determinant. A second calculation in Iso.lean is described below.

For each $t\ge1$ the cubic has a root between $0$ and $K$, a root above $K$ and one below zero, by the signs at the two ends and at $0,K$. These are three different roots, hence all simple. Let $k_*(t)$ be the unique physical one. It is an analytic graph. Its height $H_*(t)=\mathcal H(t,k_*(t))$ has nowhere vanishing derivative. Indeed a stationary height would give $k_*'=-\mathcal H_t/\mathcal H_k$, and differentiating $G(t,k_*(t))=0$ would give $V=0$, contrary to check 3. Thus $H_*$ is strictly monotone on the whole connected interval $[1,\infty)$.

Each fixed positive height therefore encounters at most one stationary point of $B$, and it is simple as a zero of its derivative since $V\ne0$. Rolle's theorem gives at most two intersections in $t$ with the prescribed level, counting orders and including a possible intersection at $t=1$. For $t>1$ the two values of $q$ are reciprocal, one on each side of the axis. This gives at most two off-axis points per side and proves the distinct-point bound $3+2+2=7$.

## 4. Branch meetings and stability

At $t=1$, $t-1=(q-1)^2/q$ has order two. Thus an endpoint intersection of order $j$ on the second branch contributes $2j$ in $q$. All quantities have local holomorphic extensions at physical points, using the positive germs of square roots. The coordinates $q,k$ are regular there. The first ratio equation differs from its displayed factorization only by a nonvanishing analytic factor if one uses the original mass ratios. On the axis the first factor is simple. The second factor is regular in $k$ because $\mathcal H_k<0$. Where both vanish, they give two distinct smooth arcs. Perturb the target of $B$ alone by a small generic complex constant. The one-variable argument principle on each arc gives exactly its order in nearby simple solutions, away from the meeting point. This identifies the local complex mapping degree with the sum of these orders. The two bounds above give at most $3+2\cdot2=7$ even with these orders.

The same upper bound therefore holds throughout some open neighborhood of the symmetric shapes and base mass ratios on any compact range $1/4<a_{\min}\le a\le a_{\max}<\infty$, uniformly in the third mass and positive radius. More precisely, with squared base 1 write $a_1,a_2$ for the squared legs. There is an $\eta>0$ such that if for some $a$ in that compact range
$$
        |a_1-a|+|a_2-a|+|m_1/m_2-1|<\eta,
$$
then there are at most seven equilibria. No numerical $\eta$ is asserted.

Here are details of this consequence. If it failed, choose a violating sequence tending to the compact symmetric set and normalize the mass sum to 1. The [small-radius bound](https://openrsi.foundation/openrsi-physics/commons/r/PCR-15440/) and the large-radius variance bound keep $H$ in a compact subinterval of $(0,\infty)$. For the latter, at an equilibrium a nonnegative direction of the potential Hessian would imply $1/3\le\sum\lambda_i Y_i^2/R_i\le s/(s+H)$ with $Y_i$ the projected displacements and $s=\sum\lambda_iY_i^2\le\max_{i,j}|p_i-p_j|^2/4$. The middle inequality is Jensen's inequality. For $H$ above half the largest squared distance, all equilibria are isolated maxima, hence there is one by the inward winding of the force on a large circle.

Use equations $\lambda_i R_i^{3/2}=C_0 m_i$ with $\sum\lambda_i=1$. For positive masses elimination of $C_0$ and use of the two ratio coordinates are locally invertible changes. At a limiting zero mass its own coordinate is regular at zero. The remaining one- or two-center system has total order at most three by Section 5 of [the equilateral proof](equilateral.md), which uses only the remaining separation in that step. By compactness, eight distinct equilibria would have limits, possibly repeated, at these limiting physical solutions. The local complex degree bound of seven rules this out by the perturbation argument in that same section. This reasoning needs no assumption that a degenerate root survives a chosen real perturbation.

## 5. Independent check of the largest sign calculation

Iso.lean checks the arithmetic by kernel reduction. Its hard-coded coefficients are those of $G=\sum_{j=0}^3 g_j k^j$ and their partial derivatives in $t$. It constructs the coefficients of $V=\sum_{j=0}^4 v_j k^j$ using the formula above. In place of the full Sylvester expansion it forms
$$
 S=g_3^2 V-(g_3 v_4 k+g_3v_3-g_2v_4)G,
$$
a quadratic. The determinant of the three by three coefficient matrix of $(G(x)S(y)-S(x)G(y))/(x-y)$ equals $-g_3\operatorname{Res}(G,S)=-g_3^5\operatorname{Res}(G,V)$. The first identity follows by expansion, or evaluation at the three roots of the cubic and cancellation of the Vandermonde factors. The second follows by evaluating $S$ at those roots. Division by $g_3^5$ is exact.

Set $b=2^{192}$ and evaluate at $t=1+b$, $u=1+b^{62}$. Every determinant monomial has four factors from $G$ and three from $V$. After translation the separate degrees are bounded by $4\cdot7+3\cdot11=61$ and $4\cdot2+3\cdot3=17$. The sums of absolute coefficients of $G,V$ are below $2^{19},2^{30}$, checked by isosceles.py. Thus every absolute determinant coefficient is below $7!\,2^{4\cdot19+3\cdot30}<b/2$. Each exponent $i+62j$ has a separate signed digit in the evaluated integer. Adding $b/2$ in each of the $62\cdot18$ places makes all digits nonnegative with no carries. The high bit in every digit is set precisely when all original coefficients are nonnegative. Iso.maskOK checks that bit test. Iso.strictTerm checks positivity in position 62 after nonnegativity, and Iso.determinantPositive checks the sign of the evaluated integer.

The translation between these finite calculations and the mathematical definitions, the analytic counting argument and compactness still require human review. This is partial formal verification.

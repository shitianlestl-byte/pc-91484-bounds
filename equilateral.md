# Three Plummer centers with arbitrary masses near the equilateral shape

**tianle shi** | Independent researcher | [PC-91484 research materials](README.md)

Research contribution to [PC-91484](https://openrsi.foundation/openrsi-physics/commons/p/PC-091484/). The general conjecture is still open in this work. Some polynomial and counting steps have machine checks. No external review or priority claim is implied.

## Statements

For three equilateral centers, arbitrary positive masses and any common radius $h>0$, there are at most **seven distinct force equilibria**. Seven is attained. In fact, the sum of local complex multiplicities at the physical equilibria, in the analytic equations specified below, is at most seven.

Consequently there is an $\epsilon>0$ such that for **all** noncollinear triangles with longest side less than $(1+\epsilon)$ times their shortest side, all positive masses and all common radii, the same seven-point bound holds. The proof does not give a numerical value of $\epsilon$.

[Zhang and Cui, Section 5](https://github.com/DelicateNorman/three-plummer-equilibria/blob/4a7a753e868e09f75d553d1c1a311823dbd15fca/proof.md) treat equal masses on the equilateral triangle. Their original problem and large-core observation, and [PCR-15440](https://openrsi.foundation/openrsi-physics/commons/r/PCR-15440/) for small cores, supply the background and the compactness reduction. The equilateral proof below needs no radius cutoff. The variables and branch counting here differ from the earlier projection argument.

## 1. Three scalar inverse problems

Use barycentric weights $\lambda_i$ of the point $P$ in the triangle. Write $H=h^2$ and $R_i=H+|P-p_i|^2$ for centers $p_i$. The force equation
$$
             \sum_i m_i(p_i-P) R_i^{-3/2}=0
$$
is equivalent to positive weights summing to one and $\lambda_i R_i^{3/2}$ proportional to $m_i$, by affine independence. In particular all equilibria are planar. Scale the equilateral side to $\sqrt2$. Then
$$
 R_i=1+H+\sum_j\lambda_j^2-2\lambda_i.
$$
Put $T=2/(1+H+\sum_j\lambda_j^2)$ and $x_i=T\lambda_i$. All $0<x_i<1$, since $TR_i/2=1-x_i$. The equivalent system with one positive scalar $C$ is
$$
 \phi(x_i)=C m_i,\qquad \phi(x)=x(1-x)^{3/2},\qquad
 H=\mathcal H(x)=\frac{2T-\sum_i x_i^2}{T^2}-1,\qquad T=\sum_i x_i.
 \tag{1}
$$
Conversely the last equation implies the defining relation for $T$ with $\lambda_i=x_i/T$, so the first three equations recover the required mass ratios. We regard (1) as four equations for three $x_i$ and $C$ at the target $H$.

Set $a=2/5$, $b=3/5$. Label $m_1\ge m_2\ge m_3$. On $0<C<C_*=\phi(a)/m_1$ each inverse has branches L in $(0,a)$ and U in $(a,1)$. They meet at their respective turning masses, with only the heaviest indices turning at $C_*$. We count intersections of the resulting height curves with a positive horizontal level. We include orders of contact.

Define $\tau=a\log C$, $y_i=x_i/(a-x_i)$, $Y=\sum y_i$, $A=1-\sum x_i^2/T$ and
$$
 E=\frac{aT}{b(A+a)},\quad G=Y+E,\quad
 f(p)=p(3p+5)(p+1)/2,\quad g(u)=u(3u-5)(u-1)/2 .
$$
Here $0<A<1$. Differentiation in $\tau$ gives
$$
 x_i'=\frac{x_i(1-x_i)}{a-x_i}=x_i+b y_i,\qquad y_i'=f(y_i),
 \qquad T'=T+bY,\qquad A'=(1-2a-A)T'/T+2A .
$$
In particular
$$
 \mathcal H=(1+A)/T-1,\quad \partial_{x_i}\mathcal H=-2(A+x_i)/T^2<0,
 \qquad \mathcal H'=-2b(A+a)G/T^2 . \tag{2}
$$
At a zero of $G$,
$$
 T'/T=A/(A+a),\quad A'=A(1+A)/(A+a),\quad
 E'/E=-\delta,\qquad \delta=bA/(A+a)^2\le3/8. \tag{3}
$$
At a simultaneous zero of $G,G'$ one also has
$$
 E''/E=\delta^2-\kappa,\qquad
 \kappa=b(a-A)A(1+A)/(A+a)^4,\quad |\kappa|<1.
$$
To justify differentiating a stationary-point identity, $T'/T=A/(A+a)+bG/T$. Thus the errors in $A'$ and $E'/E$ relative to (3) are smooth multiples of $G$ and vanish to first order at a simultaneous zero.

## 2. The difficult case of exactly one U coordinate

Write the three $y_i$ as $-u,p,v$ with $u>5/3$ and $p\ge v>0$, and $R=p+v$. Thus
$$
 x=\frac{au}{u-1},\quad z=\frac{ap}{1+p},\quad w=\frac{av}{1+v},
 \qquad G=R-u+E .
$$
Here $x$ is the U coordinate. For fixed $p,v$, $G$ decreases strictly in $u$. Indeed $\partial_x E$ has the sign of $2A+2x+a-1>0$ and $x$ decreases in $u$. The limiting $G$ is positive at $u=5/3$ and negative at infinity. There is exactly one smooth zero $u=U(p,v)$. The polynomial checks of Section 6 give
$$
 U<5/3+11R^2/20\quad(0<R\le1),\qquad
 U<R+1\quad(R\ge1). \tag{4}
$$
At $G=0$ write $D=G'$ for the derivative in the actual flow $u'=g(u), p'=f(p), v'=f(v)$. By (3)
$$
                  D=f(p)+f(v)-g(u)-\delta E . \tag{5}
$$

**Where a downward crossing is impossible.** For $R\le1$, $5/3-R<E<5/3$, $T\le1+aR$ and $bE<T$. Consequently
$$
 \delta E=\frac9{10}\frac{E^2}{T}\left(1-\frac{bE}{T}\right)
 \le\frac52\frac{R}{1+aR}.
$$
Convexity of $f$ on nonnegative arguments, monotonicity of $g$ above $5/3$ and the positive polynomial check
$$
 2 f(R/2)-g(5/3+11R^2/20)-\frac52\frac R{1+aR}>0
$$
give $D>0$.

For $R\ge1$, $E<1$. Put $d=u-p=v+E$. Then
$$
 D=(8-9d/2)pu-g(d)+f(v)-\delta E .
$$
If $d\le4/3$, the first term is at least $10/9$ while $g(d)\le5/8$. If $4/3\le d\le16/9$, the first term is nonnegative, $g(d)\le1/4$ and $v>1/3$. Both give $D>0$. In particular $D\le0$ requires $R>1$ and $u-p>16/9$.

For the same value of $\phi$, the paired high and low values $x,z_0$ satisfy
$$
 z_0=\frac{1+t}{1+t+t^2+t^3+t^4},\qquad x=t^3 z_0,\qquad t>1 .
$$
This follows on setting $t=(x/z_0)^{1/3}$. The high value increases with $t$. Section 6 checks
$$
 \frac{x}{x-a}-\frac{z_0}{a-z_0}<16/9,\qquad
 \mathcal H(x,x,z_0)<1/3,\qquad
 \mathcal H(x,z_0,z_0)>1/3\ \ (1<t<2). \tag{6}
$$
If the U mass is not strictly the largest, some L mass is at least as large, so $z\ge z_0$, giving $u-p<16/9$. Thus every zero of $G$ in that case has $D>0$, a strict, nondegenerate maximum of height. There is at most one such zero.

If $D\le0$, the U mass is strictly largest and $u>16/9+1/2$. Thus $x<24/31=x(2)$, and both low coordinates are at most $z_0$. Equations (2) and (6) give
$$
                     G=0,\quad D\le0\quad\Longrightarrow\quad
                     \mathcal H>1/3 . \tag{7}
$$

**At most two stationary points with multiplicity.** First show that $G''<0$ at $G=G'=0$. Put $P=u^2+p^2+v^2\ge25/9$. The first three power sums of $-u,p,v$ at such a point are $-E,P,(2/3)(\delta E-4P+5E/2)$. Computing the fourth and fifth by Newton's identities in $G''=\sum f'(y_i)f(y_i)+E''$ gives
$$
 24G''=BP+Q,
$$
$$
\begin{aligned}
 B={}&90\delta E+135E^3-1080E^2+2785E-2288,\\
 Q={}&24\delta^2 E+90\delta E^3-640\delta E^2+752\delta E-27E^5\\
 &+120E^4+225E^3-1600E^2-24E\kappa+1730E .
\end{aligned}
$$
Here $0<E<1$ by (4) and the small-$R$ slope test. On $0\le E\le1$, $0\le\delta\le3/8$, $|\kappa|\le1$, we have $B<-400$ and $Q<900$. These elementary inequalities and identities are checked in obligations.py. This proves strict negativity.

A local second derivative alone would not bound the total number of crossings. To do that, follow the actual two low branches $p(\tau),v(\tau)$ over the whole open interval. Evaluate the right hand side of (5) on the *auxiliary* graph $u=U(p(\tau),v(\tau))$ and call the result $D_*(\tau)$. At any zero of $D_*$ the vector field is tangent to that graph. Indeed differentiating $G(U,p,v)=0$ and using $G_u<0$ gives $U'=g(U)$ there. Consequently $D_*'=G''<0$ at every zero of $D_*$. The calculation is pointwise in the vector field and does not require $U$ to be the actual U branch. Hence $D_*$ has at most one zero, necessarily crossing from positive to negative.

At each zero of the actual $G$ its derivative equals $D_*$. Thus any simple upward crossings precede all simple downward crossings. If the derivative is zero, the zero is a strict quadratic maximum of $G$, with negative sign on both sides. Consecutive zeros must have matching signs on the intervening interval. The only possible two simple zeros are an upward crossing followed by a downward crossing. A double zero can have no companion. This proves the stated bound including multiplicity. By Rolle's theorem the height has at most three intersections with a level on the open branch, with multiplicity.

## 3. Two high coordinates

Now $y_i=-u,-v,p$ where $u,v>5/3$ and $p>0$. Whenever $\mathcal H\ge0$, $T\le1+A$ and $E<5/3$. If the low mass is no larger than a high mass, the matching inequality (6) gives $p<u$ or $p<v$ respectively. Then $G<0$ at every nonnegative height, so every positive level crossing is strictly upward.

For any two-high branch, at a point with $\mathcal H\ge0,G\ge0$ one has $p>u+v-5/3$. This last region is forward invariant. On its closure,
$$
 (p-u-v)'=f(p)-g(u)-g(v)>20 .
$$
One may substitute $u=5/3+r$, $v=5/3+s$, $p=u+v-5/3+t$ with $r,s,t\ge0$ and expand. There $T>2a+1/4>1$, $Y\ge-5/3$, $T'>0$, and $E'/E\ge-2$ by (2) and the formula for $A'$. Since $E<5$ globally, $G'>10$ throughout this region, even when the height becomes negative. Once a nonnegative height has $G\ge0$, the height is strictly decreasing thereafter. Thus there is at most one positive maximum and it is nondegenerate. In particular, on a branch starting below a positive level there are at most two crossings with multiplicity. If the final height lies above the level there is only one.

## 4. Counting, including coincident turning masses

At $C\downarrow0$, the all-low height tends to infinity and a branch with $j\ge1$ high coordinates tends to $1/j-1\le0$. The all-low height decreases strictly and the all-high height increases strictly. At an interior intersection we count the order of the height difference. In this section, a simple turning of the coordinate at $C_*$ is treated by an analytic local parameter, as justified in Section 5.

**Unique largest mass.** Pair branches by fixing the L or U choices of indices 2 and 3 and letting the first coordinate turn. At the common endpoint the full curve is smooth, with nonzero height derivative in $x_1$ by (2), since the two other coordinates there have derivative zero in $x_1$.

* LL gives at most three. The all-low side is decreasing. The other side has at most three roots with multiplicity, at most two if the common endpoint is below the level since both ends are then below. If the common endpoint is itself a root it is simple in the local parameter. Rolle's theorem still bounds the other side including that endpoint by three. If $H<1/3$, the endpoint is at least $1/3$, and (7) rules out a minimum at or below the target height. There is exactly one crossing. Indeed any extra crossing or tangency from below would require such a minimum before reaching the higher endpoint.
* LU and UL each give at most two. The side with first coordinate low has at most one stationary point, a nondegenerate maximum. The other side crosses every positive level strictly upwards as a function of $C$. If the endpoint is below the target only the former side can contribute. If it is above, each contributes at most one. Equality at the endpoint contributes once, with at most one additional interior crossing.
* UU gives at most two by Section 3 and the all-high monotonicity. It gives none for $H\ge1/3$. With first coordinate low, both high values are at least the high value matched to that low coordinate. Use (6) and the decrease of height in each coordinate. At the endpoint at least one high coordinate exceeds $a$. On the all-high branch the height is below $1/3$.

Thus the budgets are $1+2+2+2$ below $1/3$ and $3+2+2+0$ at and above it.

**Two equal largest masses.** Suppose $m_1=m_2>m_3$. Fix the third coordinate on one branch. At $C_*$ put $\sigma=\sqrt{\tau_*-\tau}$. The first two coordinates have two analytic continuations each, $a\pm\sqrt{2ab}\,\sigma+O(\sigma^2)$. Reversing $\sigma$ reverses both choices. The equal choices give one arc with nonzero height derivative. The opposite choices give one arc with even height in $\sigma$. For this latter arc the limiting $G$ is
$$
 G_0=y_3-16/9+E_* ,
$$
since the difference of the paired high and low absolute $y$ values tends to $16/9$ by (6)'s rational parametrization. From (2), $d\mathcal H/d\sigma=4\sigma b(A+a)G/T^2$. Thus when $G_0\ne0$, the height at the endpoint has order two on this arc.

With the third coordinate low, $E_*\le4/5$. If $G_0=0$, then $y_3\ge16/9-4/5$. At the limit $f(p)-g(u)\ge-g(16/9)$ in the sense of a lower limit, by the identity with $d=u-p$ and (6). Also $E'\to-\delta_*E_*$ since $G\to0$. Hence $G'$ has strictly positive limit, bounded below by $f(y_3)-g(16/9)-\delta_*E_*>1$. The limit exists because the paired sum and $G$ are even analytic in $\sigma$. In this case $G<0$ near the endpoint and the height has order four on the opposite-choice arc. With the third coordinate high, $G_0<0$ since $y_3<-5/3$ and $E_*<3$.

The following counts include these orders.
* Third low, first two equal choices. The all-low and two-high branches together contribute at most one, by monotonicity at positive heights and their shared endpoint.
* Third low, first two opposite. There are two identical height functions in the open interval, each with at most one maximum, nondegenerate. Together they contribute at most four. If the endpoint is the target and $G_0>0$, each has at most one other root and the endpoint contributes two. If $G_0\le0$, they increase near the endpoint, hence have no other root at that level. Its order is at most four. For $H<1/3$, the endpoint lies above the target, so the contribution is only two.
* Third high, first two equal. The one-high and all-high branches together contribute at most two. The endpoint is simple on the joined arc.
* Third high, first two opposite. Both increase at nonnegative heights by Section 3. They give at most two including a possible double endpoint. The height is strictly below $1/3$ by comparison with the matched pair and (6).

The two totals are again at most seven.

**All masses equal.** All eight branches meet at $C_*$. The four arcs after pairing under reversal of $\sigma$ all have nonzero height slope there, as a sum of three signs cannot vanish. The endpoint contributes four only when $H=1/3$. Each one-high branch has at most one maximum and approaches $1/3$ from above. Each two-high branch is below $1/3$ and increases at nonnegative heights. For $H<1/3$ there are at most three one-high, three two-high and one all-high intersections. For $H>1/3$ there are at most six one-high and one all-low intersections. For equality there are at most three additional one-high intersections. This proves the bound. At $H=1/4$ the intermediate value theorem gives all seven from the indicated endpoint values, including the equal-coordinate center.

## 5. Local multiplicities and uniform stability

For a general triangle denote the squared side opposite vertex $i$ by $d_i$, and define $r_i=(d_j+d_k-d_i)/2$. One has
$$
 R_i=H+\sum_j r_j\lambda_j^2+r_i(1-2\lambda_i).
$$
Keep the variables of (1) and the height equation unchanged. With $\lambda_i=x_i/T$ replace $1-x_i$ by
$$
 Q_i=1-x_i+\frac T2\left(\sum_j(r_j-1)\lambda_j^2+(r_i-1)(1-2\lambda_i)\right)
$$
in $x_i Q_i^{3/2}=C m_i$. On the height equation $Q_i=TR_i/2$. This is an equivalent local analytic system, holomorphic after choosing the positive square-root germs. It includes a zero mass by setting the corresponding coordinate to zero. The physical force equation gives this system with a unique $x,C$ even at nearby nonequilateral shapes.

At an equilateral zero the first three equations decouple. At a nonturning coordinate they uniquely solve for $x_i$ as a holomorphic function of $C$. At each of $k$ turning coordinates the change to a signed square root of $\tau_*-\tau$ is a valid analytic local coordinate because the maximum of $\phi$ is nondegenerate. The first three equations therefore give $2^{k-1}$ smooth arcs over the complex numbers for $k>0$, with signs taken modulo simultaneous reversal. They only meet at the turning point. Off that point all three coordinates are nonturning. With no turns there is just the ordinary graph over $C$.

The local complex mapping degree equals the sum of the orders on these arcs. Indeed, perturb just the last equation by a small generic complex constant. The one-variable argument principle gives exactly that many nearby roots, all simple, off the common endpoint. Their full Jacobians are invertible by elimination. Each contributes $+1$ to real degree in complex coordinates. This also proves isolation. Sections 2–4 count precisely this sum at all physical points.

If a limiting mass vanishes, its equation is regular at $x_i=0$. With two positive masses the remaining equations have total local multiplicity at most three. In the coordinates $\lambda_1+\lambda_2=1$, $T$, $C$, the height determines $T$ regularly via $2/T=1+H+\sum\lambda_i^2$ and one mass equation determines $C$. For $w=\lambda_1/\lambda_2>0$ the remaining ratio function for squared separation $c$ is
$$
 B(w)=w\left(\frac{c+H(1+w)^2}{c w^2+H(1+w)^2}\right)^{3/2}.
$$
Its derivative has, up to a positive factor, coefficients in ascending order
$$
 H(c+H),\quad H(4H-c),\quad 6H^2-2c(c+2H),\quad H(4H-c),\quad H(c+H).
$$
There are at most two variations as negative odd coefficients force the middle negative. Descartes and Rolle give the assertion including multiplicities. With just one positive mass the solution is simple.

For clarity, the local degree controls the number of *distinct* nearby zeros under small holomorphic perturbations. Choose disjoint small complex balls with no boundary zeros. The degree on each ball is unchanged under sufficiently small perturbations. Given any finite selection of distinct interior zeros of the perturbed map, a further arbitrarily small polynomial perturbation can keep them fixed and make their derivatives invertible. For a selected point, multiply a linear correction vanishing there by the product of squares of affine forms vanishing at each other selected point and equal to one there. Sum these corrections and choose arbitrarily small generic scalar multiples of the identity for their prescribed derivative changes. A sufficiently small regular target then has at least one preimage near each selected point by local invertibility. Every preimage has positive orientation and a regular target exists by Sard's theorem. Their number cannot exceed the unchanged degree. This argument does not presuppose simplicity or even isolation after perturbation.

If no uniform neighborhood existed, take triangles tending to equilateral with at least eight distinct equilibria, rescaling the shortest squared separation to 2 and the mass sum to one. The small-core theorem excludes $H\le1/5$ and the variance bound excludes $H>\max d_i/2$. Thus a subsequence has convergent radii and masses, the latter possibly zero in the limit. Select eight equilibria per system. After extraction their barycentric coordinates converge, and $T$ stays bounded above and away from zero. The corresponding $C=\sum_i x_i Q_i^{3/2}$ stays positive in the limit. All eight converge, with repetitions allowed, to physical solutions of the limiting analytic system. Local degree bounds the total by seven, a contradiction. This proves the uniform neighborhood assertion.

## 6. Verification notes

Run coefficients.py for the nine exact coefficient checks. For (4) put $p=Rh/(1+h)$, $v=R/(1+h)$ with $h>0$ an auxiliary variable independent of radius. Use $R=t$, $R=t/(1+t)$ or $R=1+t$ as indicated by the test, with $t>0$. Test the sign of
$$
 (R-u)\big((1+a)T-\sum x_i^2\big)+(2/3)T^2
$$
after clearing positive denominators. It has the sign of $G$. The small-$R$ slope uses $R=t/(1+t)$. For (6) take the pair parameter $1+t$ for the full interval and $(1+2t)/(1+t)$ for the shorter interval. All nonzero coefficients in each asserted positive numerator are positive integers. At $R=1$ use the leading coefficients from the bounded substitution or the constant row from the larger interval.

The scripts and Lean theorems check specified algebraic and counting implications. The analytic continuation, branch bookkeeping, local degree and compactness arguments require mathematical review. This draft was developed with OpenAI Codex under human direction. It is not a fully formalized proof.

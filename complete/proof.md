# A sharp bound of seven force equilibria for three Plummer spheres

**Tianle Shi**

Independent researcher

Research manuscript for [Physics Commons PC-91484](https://openrsi.foundation/openrsi-physics/commons/p/PC-091484/). Prepared for independent review.

**Abstract.** For three fixed noncollinear centers, arbitrary positive masses and one common positive Plummer radius, we prove that the number of distinct real force equilibria is at most seven. We count zeros of a holomorphic polynomial system inside a product of three sectors. A zero on a sector boundary forces one mass to dominate so strongly that the real equilibrium is unique at that radius and every larger radius. This permits continuation from a limit with just one nonvanishing mass. The limit gives the count $1+2+2+2$. The argument includes degenerate equilibria and uses no numerical root counts. A Lean 4 proof verifies both the upper bound and its attainment.

## 1. Statement and plan

Let $p_1,p_2,p_3$ be noncollinear points of $\mathbb R^3$, let $m_1,m_2,m_3>0$, and put $H=h^2>0$. The sources are fixed. There is no rotation or additional field. Write

$$
U(P)=\sum_{j=1}^3\frac{m_j}{\sqrt{H+|P-p_j|^2}}.
$$

**Theorem.** The equation

$$
\nabla U(P)=\sum_{j=1}^3\frac{m_j(p_j-P)}{(H+|P-p_j|^2)^{3/2}}=0
\tag{1}
$$

has at most seven distinct real solutions. This bound is attained.

Every solution is a strictly positive barycentric combination of the three centers. In fact the coefficients are proportional to $m_j(H+|P-p_j|^2)^{-3/2}$. We identify their plane isometrically with $\mathbb R^2$. All real solutions can be counted there.

The starting point is the algebraic formulation of Zhang and Cui [1]. We use a normalized form in which each barycentric coordinate has a chosen cube root. We count all complex zeros with these cube roots in an open sector of angle $2\pi/3$. At a boundary zero the phases and the common softening length impose two quantitative inequalities on the masses. These inequalities are the key to the argument.

The boundary analysis is in Sections 3 and 4. Sections 5 and 6 justify continuation and evaluate the starting count. Section 7 assembles the proof and shows sharpness. Section 8 records the relation to earlier results. The appendix describes the formal proof.

## 2. A polynomial system and a real uniqueness test

### 2.1. The sector

Normalize the masses by $m_3$ and let $b_j=(m_j/m_3)^{2/3}$, so $b_3=1$. Use complex coordinates $s=(s_1,s_2,s_3)$ and set

$$
\lambda_j=s_j^3,\qquad P=\sum_j\lambda_j p_j,\qquad
R_j=H+(P-p_j)\cdot(P-p_j).
$$

The dot product is extended **bilinearly**. Consider the polynomial map

$$
F(s)=\left(\sum_j s_j^3-1,\
s_1^2 R_1-b_1s_3^2R_3,\
s_2^2 R_2-b_2s_3^2R_3\right).
\tag{2}
$$

Thus at a zero, $s_j^2R_j=b_j K$ with $K=s_3^2R_3$. Let

$$
\mathcal S=\{z\ne0:|\arg z|<\pi/3\}.
$$

Each solution of (1) gives exactly one positive real zero of (2), by taking positive cube roots of the normalized weights $m_jR_j^{-3/2}$. Conversely every positive real zero of (2) gives (1). Noncollinearity makes the barycentric coordinates unique.

At a zero of (2) with positive masses, $K\ne0$ and every $s_j\ne0$. Indeed if $K=0$, every index with $\lambda_j\ne0$ has $R_j=0$. For a single active index this would give $H=0$. For two active indices $P$ lies on their complex line and equal squared distances force the real midpoint. For three, subtracting the squared distances gives a real nonsingular linear system with the real circumcenter as solution. Each possibility contradicts $H>0$. This same argument rules out $K=0$ even if $b_1,b_2$ vanish.

### 2.2. Dominant mass

Let $D$ be the diameter of the centers. For some index $j$ let $\rho=\sum_{i\ne j}m_i/m_j$. We will use the following sufficient conditions for uniqueness,

$$
\rho<\frac18,\qquad \rho\,\frac{D^2}{H}<\frac54 .
\tag{3}
$$

The ratios in (3) do not depend on the choice of units. Both inequalities persist if $H$ increases with centers and masses fixed.

**Lemma 1.** Under (3), equation (1) has exactly one solution.

**Proof.** Scale lengths by $h$ and masses by $m_j$. Write $r$ for the distance from an equilibrium to the dominant center in these units. The function $f(r)=r/(1+r^2)^{3/2}$ has maximum $2/(3\sqrt3)$ at $1/\sqrt2$. Balance of forces gives

$$
f(r)\le \frac{2\rho}{3\sqrt3}.
$$

On $[1/2,\sqrt2]$ even the smaller endpoint value exceeds the right side, and $f$ has no interior minimum. For $r\ge\sqrt2$ use the convex hull property $r\le D/h$ to get

$$
(2/3)^{3/2}\le r^2 f(r)
\le \frac{2\rho D^2}{3\sqrt3 H}< \frac{5}{6\sqrt3},
$$

which is impossible since $4\sqrt2>5$. Thus all equilibria have $r<1/2$.

For one unit mass at distance $r$, the largest Hessian eigenvalue is $(2r^2-1)/(1+r^2)^{5/2}$. This is at most $1$ everywhere and less than $-1/4$ for $r<1/2$. Hence $U$ is strictly concave in that ball, so there is at most one equilibrium. Existence follows since $U$ is positive and decays to zero at infinity. $\square$

## 3. What a boundary zero must look like

**Lemma 2 (boundary lemma).** Suppose the masses are positive and $F$ has a zero in $\overline{\mathcal S}^{\,3}$ with at least one coordinate on the boundary. Then a mass satisfies both inequalities (3).

The proof occupies this section and Section 4. All changes of scale in these sections preserve (3).

### 3.1. Coordinates at the boundary

Relabel the masses and centers together, rescaling the common multiplier $K$ if needed, so the boundary coordinate is $s_1$ and conjugate if necessary so that $\arg s_1=\pi/3$. Then $\lambda_1=-r$ for some $r>0$. The other two barycentric coordinates cannot both be real. Otherwise $P$ would be real, all $R_j$ positive, and at least one $\lambda_j$ positive, giving incompatible phases of $s_j^2R_j$. Since the sum of the $\lambda_j$ is one, their remaining imaginary parts are nonzero and opposite. Label them so that

$$
a=\arg\lambda_2\in(0,\pi),\qquad
-b=\arg\lambda_3\in(-\pi,0).
$$

The use of $b$ without a subscript denotes an angle. Set $A=\cot a$, $B=\cot b$. Then $A+B>0$ since $\lambda_2+\lambda_3=1+r>0$. In particular $a+b<\pi$.

The imaginary part of $P$ is $(\operatorname{Im}\lambda_2)(p_2-p_3)$. Translate by $-\operatorname{Re}P$, rotate and rescale so that $P=(i,0)$. The centers now have the form

$$
p_1=(d,(1+r)\ell),\quad p_2=(e,r\ell),\quad
p_3=(f,r\ell),\qquad e>f,\quad \ell\ne0 .
$$

Indeed the last two vertical coordinates agree, and the vertical barycentric equation gives their value in terms of the signed altitude $\ell$. Put $L=e-f$. The horizontal equations give

$$
\lambda_2=\frac{A+i}{L},\qquad \lambda_3=\frac{B-i}{L},\qquad
A=r d-(1+r)f,\qquad B=(1+r)e-r d.
\tag{4}
$$

Use $H$ for the squared radius in these rescaled units, and set

$$
t=H+r^2\ell^2-1,\qquad T=t+(1+2r)\ell^2>t.
$$

Then the conjugates $Z_j=\overline{R_j}$ are

$$
Z_1=d^2+T+2id,\quad Z_2=e^2+t+2ie,\quad Z_3=f^2+t+2if.
\tag{5}
$$

Let $\psi_j$ denote their principal arguments. The arguments of $s_1,s_2,s_3$ are $\pi/3,a/3,-b/3$. Since $\psi_j\equiv 2\arg s_j-\arg K$ by (2), the following congruences hold modulo $2\pi$,

$$
\psi_2-\psi_3\equiv p=\frac{2(a+b)}3,\qquad
\psi_1-\psi_2\equiv \delta=\frac{2(\pi-a)}3.
\tag{6}
$$

Both $p,\delta$ lie strictly between zero and $2\pi/3$. In particular

$$
0<\operatorname{Im}(Z_2\overline{Z_3})=2(e-f)(t-ef),
\qquad t>ef .
\tag{7}
$$

### 3.2. The sign of $t$

We claim $t>0$. Suppose $t\le0$. By (7), $e>0>f$. Put $u=\psi_2$, $v=-\psi_3$. Both are in $(0,\pi)$, and $u+v=p$ since their sum is less than $2\pi$. Here $\operatorname{arccot}$ takes values in $(0,\pi)$. Formula (5) implies

$$
u>\operatorname{arccot}e,\qquad v>\operatorname{arccot}(-f).
\tag{8}
$$

For example $\cot u=(e^2+t)/(2e)<e$. For $s>0$ the angle $\arg(s^2+t+2is)$ is strictly decreasing in $s$ when $t\le0$, by differentiation. Increasing $t$ also strictly decreases this angle at fixed $s>0$.

If $d\ge0$, then $A>-f$ by (4), so $a<v$. Hence $u=2(a+b)/3-v<b$. By (8), $B<e$ and (4) gives $d>e$. For $s>0$ the partial derivatives of the angle in $s$ and in $t$ have numerators $2(t-s^2)$ and $-2s$ over the common positive denominator $(s^2+t)^2+4s^2$. Thus the comparisons imply $0<\psi_1<u$, contrary to (6).

If $d<0$, then $B>e$, so $b<u$ and $v<a$. Now $A<-f$ and (4) gives $d<f$. Applying the angle comparisons to $-d>-f>0$ yields $-v<\psi_1<0$. Thus $-p<\psi_1-\psi_2<0$, again contrary to (6). This proves $t>0$.

### 3.3. The three angles

All $Z_j$ have positive real part. Both congruences in (6) therefore hold as equalities for the principal arguments. In particular

$$
\psi_1-\psi_3=\frac{2\pi}3+\frac{2b}3<\pi .
$$

It follows that $b<\pi/2$, $\psi_1>\pi/6$, $\psi_3<-\pi/6$. Consequently $d>0$, $f<0$ and $A>-f>0$. Also $B>0$, so $e>0$ by (4).

Write $x=-f>0$ and set $w=\psi_1$, $u=\psi_2$, $v=-\psi_3$. All three angles are in $(0,\pi/2)$. Since $a<\pi/2$,

$$
w>\pi/3+u,\qquad 0<u<\pi/6,\qquad
b=\tfrac32(w+v)-\pi<v .
\tag{9}
$$

By (5),

$$
T=2d\cot w-d^2,\quad
t=2e\cot u-e^2=2x\cot v-x^2 .
\tag{10}
$$

In particular $0<t<T\le\cot^2w<1/3$ and $d<2\cot w$.

We have $B>\cot v\ge\sqrt t$. If $e\le\sqrt t$, then $B>e$ forces $0<d<e$. The function $s\mapsto\arg(s^2+t+2is)$ is increasing on $(0,\sqrt t]$ since its derivative has the sign of $t-s^2$. Increasing $t$ to $T$ at $d$ decreases the angle further. This contradicts $w>u$. Therefore $e>\sqrt t$, and (10) gives

$$
e=\cot u+\sqrt{\cot^2u-t}>\sqrt3\cot u>3 .
\tag{11}
$$

Indeed $t<1/3$ and $\cot^2 u>3$, so $\sqrt{\cot^2u-t}>\sqrt{8/9}\cot u$. Since $d<2/\sqrt3<e$, (4) gives $B>e>\cot u$, hence $b<u$. Using (6) and (9) now yields

$$
\pi/6<v=2\pi/3+2b/3-w<\pi/3,\qquad
a=\tfrac32(u+v)-b>v .
$$

Thus $x<A<\cot v$ and by (10)

$$
x=\frac{t}{2\cot v-x}<t\tan v<\sqrt3\cot^2 w.
\tag{12}
$$

The diameter is $D=L=e+x$. Indeed $\ell^2<T<1/3$ and $d+x<2/\sqrt3+1$, so $|p_1-p_3|<3$. Also $(e-d)^2+\ell^2<e^2$ since $\ell^2<T=2d\cot w-d^2$ and $e>\cot w$.

## 4. From angles to masses

We finish Lemma 2. Three elementary estimates keep track of the constants. First, (9), (11) and (12) give

$$
\frac{x}{e}<\cot^2 w\,\tan(w-\pi/3)
=\frac{j^2(1-j)}{\sqrt3(3+j)}<\frac1{30},
\qquad j=\sqrt3\cot w\in(0,1).
\tag{13}
$$

Use $4-27j^2(1-j)=(3j+1)(3j-2)^2$ for the last step.

Next put $z=\cos w\in(0,1/2)$. Since $a=\pi-\tfrac32(w-u)>\pi-3w/2$ and $a<\pi/2$,

$$
\cot a\cot w<-\cot(3w/2)\cot w
=\frac{z(1-2z)}{(1+2z)(1-z)}\le\frac19 .
\tag{14}
$$

The last inequality reduces to $(1-4z)^2\ge0$. As $A=rd+(1+r)x$, we have

$$
r^2\ell^2<rT/2<rd\cot w<1/9,\qquad H=1+t-r^2\ell^2>8/9 .
\tag{15}
$$

Finally the following two quantities are each less than one,

$$
C_1=\frac{\cos a\,|Z_1|^{3/2}}{d},
\qquad
C_3=\frac{\cos a\,|Z_3|^{3/2}}{x\cos b}.
\tag{16}
$$

In fact $|Z_1|=2d/\sin w$ and $d<2\cot w$, so

$$
C_1^2<\frac{16\cos^2a\cos w}{\sin^4 w}
\le\frac{8z(1-2z)^2}{(1+z)(1-z)^2}\le\frac34.
$$

The middle bound uses $\cos a<-\cos(3w/2)$. The last one follows from

$$
3(1+z)(1-z)^2-32z(1-2z)^2=(1-5z)^2(3-5z)\ge0 .
$$

For $C_3$, use $|Z_3|=2x/\sin v$ and (12) to get

$$
C_3^2<\frac{8\cos^2 a\,\cot^2w}{\sin^2v\cos v\cos^2b}<1 .
$$

Indeed $\cos a\cot w\le\cot a\cot w<1/9$, $\sin v,\cos v>1/2$ and $\cos b>8/9$ since $\cot b=B>3$.

Taking absolute values in (2) shows $m_j\propto|\lambda_j||Z_j|^{3/2}$. From (4), $|\lambda_2|=1/(D\sin a)$ and $|\lambda_3|=1/(D\sin b)$. Moreover

$$
\frac{1}{D\sin b}=\frac{B}{D\cos b}<\frac{1+r}{\cos b},
\qquad |Z_2|>e^2 .
$$

For $\rho=(m_1+m_3)/m_2$ it follows that

$$
\begin{aligned}
\rho D^2
&< (1+x/e)^3\sin a
 \left(r|Z_1|^{3/2}+\frac{1+r}{\cos b}|Z_3|^{3/2}\right)\\
&=(1+x/e)^3\tan a\left(rd\,C_1+(1+r)x\,C_3\right)\\
&<(31/30)^3\tan a\,\big(rd+(1+r)x\big)
=(31/30)^3<10/9 .
\end{aligned}
$$

Since $D>3$ and $H>8/9$, this proves $\rho<10/81<1/8$ and $\rho D^2/H<5/4$. Both ratios are invariant under our rescaling. This completes Lemma 2. $\square$

## 5. Compactness and counting, including degenerate zeros

### 5.1. Finiteness for positive data

Here is the finiteness argument in the variables of (2), following [1, Section 1]. In homogeneous coordinates let

$$
S=\sum s_i^3,\qquad W=\sum s_i^3p_i,\qquad
Q_i=(W-Sp_i)\cdot(W-Sp_i)+HS^2 .
$$

The two projective equations are $s_i^2Q_i=b_i s_3^2Q_3$ for $i=1,2$. They have no common point on $s_3=0$. If $S\ne0$ normalize $S=1$ and apply the support argument of Section 2.1. If $S=0$, then $W=s_1^3(p_1-p_2)$ is a nonzero complex multiple of a nonzero real vector, so $Q_1=W\cdot W\ne0$.

Thus the two forms have no common curve, since every positive-degree projective plane curve meets that line over $\mathbb C$. Equivalently, a common homogeneous factor would restrict to a binary form having a projective zero, or vanish on the whole line. The plane Bézout theorem gives finiteness. Each projective point with $S\ne0$ has just three lifts with $S=1$.

### 5.2. No escape to infinity in the closed sectors

**Lemma 3.** On compact sets of noncollinear configurations with $H>0$, $b_1,b_2\ge0$ and $b_3=1$, all zeros of (2) in $\overline{\mathcal S}^{\,3}$ are uniformly bounded.

**Proof.** Suppose otherwise and take a convergent subsequence of the data along which $M=\max_j|s_j|\to\infty$. Write $\sigma_j=s_j/M$ and $W=\sum \sigma_j^3p_j$. Pass to limits $\sigma_j\to q_j$, $W\to W_0$. Then $\max |q_j|=1$, $\sum q_j^3=0$. Use the limiting data in expressions involving the $q_j$.

Some coefficient $q_i^2-b_i q_3^2$ is nonzero. Otherwise $q_3\ne0$ and each $q_i$ is a nonnegative real multiple of $q_3$, since opposite nonzero vectors cannot both lie in the closed sector. That contradicts $\sum q_j^3=0$.

Set $\beta=M^3 W\cdot W$. Since $P=M^3W$, division of the equations by $M^5$ gives

$$
\sigma_i^2\left(\beta-2p_i\cdot W+\frac{|p_i|^2+H}{M^3}\right)
=b_i\sigma_3^2\left(\beta-2p_3\cdot W+\frac{|p_3|^2+H}{M^3}\right).
$$

The nonzero limiting coefficient just found makes $\beta$ bounded. Take a subsequence with limit $\beta_0$. In particular $W_0\cdot W_0=0$. Affine independence gives $W_0\ne0$ since $\sum q_i^3=0$ and the $q_i$ do not all vanish. Every $q_i$ is nonzero, since with only two active indices $W_0$ would be a nonzero multiple of a real difference vector and could not be null.

In the limit we have, for some $\tau\in\mathbb C$,

$$
q_i^2(\beta_0-2p_i\cdot W_0)=b_i\tau\qquad (i=1,2,3).
$$

Multiply by $q_i$ and sum. The left side is zero and $\operatorname{Re}\sum b_i q_i>0$ because $b_3=1$ and $q_3\ne0$. Thus $\tau=0$. Subtraction shows $W_0$ is orthogonal to both independent differences of the centers in the complexified plane. Hence $W_0=0$, a contradiction. $\square$

### 5.3. Degree

For positive data with no zero on the sector boundary, take an open ball large enough to contain all closed-sector zeros in its interior. Intersect the ball with $\mathcal S^3$ and take the Brouwer degree of $F$ there at zero, identifying $\mathbb C^3$ with $\mathbb R^6$. Lemma 3 gives one ball for any compact path of data under consideration. In the absence of boundary zeros the degree is constant along the path.

Every isolated zero contributes at least one to this degree. We give the details to include singular zeros. The complex Jacobian determinant of $F$ is a nonzero polynomial. At $(u,u,1)$ its expansion starts with

$$
12u^2(H+|p_3-p_1|^2)(H+|p_3-p_2|^2)+O(u^3).
$$

In fact the first row is $(3u^2,3u^2,3)$ and the first two columns of the last two rows have leading block $2u\,\mathrm{diag}(R_1(0,0,1),R_2(0,0,1))+O(u^2)$. Thus nonsingular points are dense. Choose a small ball isolating any zero. Its boundary image has positive distance from zero. Nonsingular points inside approach that zero, and by the inverse function theorem their images have open neighborhoods of values attained inside. Sard's theorem supplies a regular value in one such neighborhood arbitrarily close to zero. On the small ball it has the same degree as zero and at least one preimage. Each regular preimage has real Jacobian determinant $|\det_{\mathbb C} DF|^2>0$. The regular-value formula and additivity of degree [2] prove the assertion. In particular a simple complex zero contributes exactly one.

It follows that the number of distinct equilibria is at most the degree whenever the sector boundary is free of zeros. No persistence of singular real equilibria under a real perturbation is needed.

## 6. The starting count

Take the equilateral triangle with $p_1=(-1,0)$, $p_2=(1,0)$, $p_3=(0,\sqrt3)$, put $H=1$, and set $m_1=m_2=\varepsilon^3$, $m_3=1$. We show that for sufficiently small $\varepsilon>0$ there are at most seven closed-sector zeros, each simple.

Lemma 3 allows passage to $\varepsilon=0$. At a limiting zero $s_3^2 R_3\ne0$ by Section 2.1. For $i=1,2$, either $\lambda_i=0$ or $R_i=0$. Call $i$ active if $\lambda_i\ne0$.

* **Neither active.** We have $\lambda_3=1$.
* **Just $i$ active.** On $P=p_3+\lambda_i(p_i-p_3)$ the equation is $1+4(1-\lambda_i)^2=0$. This gives $\lambda_i=1\pm i_{\mathbb C}/2$, where $i_{\mathbb C}=\sqrt{-1}$. There are two choices for each of the two indices. The remaining inactive distance $R_j$ is nonzero. Indeed $P=p_i$ plus an imaginary unit vector, so $\operatorname{Re}R_j=|p_i-p_j|^2>0$.
* **Both active.** Subtracting $R_1=R_2=0$ gives first coordinate zero and then $P=(0,\pm i_{\mathbb C}\sqrt2)$. The two barycentric triples have $\lambda_3=\pm i_{\mathbb C}\sqrt{2/3}$ and $\lambda_1=\lambda_2=(1-\lambda_3)/2$.

In these $1+2+2+2$ possibilities every nonzero barycentric coordinate avoids the negative real axis. Each has exactly one cube root in the closed sector. All inactive indices have $R_j\ne0$.

There is one further point to check. When $s_i=0$ at the limit, the original equation has a double factor. Introduce two extra complex coordinates $y_i=\varepsilon/s_i$ for $i=1,2$, retaining $\sum s_j^3=1$. The remaining four equations are

$$
s_i y_i=\varepsilon,\qquad R_i=y_i^2 K,\qquad K=s_3^2 R_3,\qquad i=1,2 .
$$

For $\varepsilon>0$ the new coordinates are in the closed sector. They remain bounded along any approaching sequence because $K$ has a nonzero limit. At the limit an active index has $y_i=0$. An inactive one has $y_i^2=R_i/K\ne0$, with at most one of the two opposite square roots in the closed sector. Thus the augmented system still has at most seven admissible limits.

Its Jacobian in the five unknowns is invertible at each of them. To see this, take a vector in its kernel. At an inactive index $s_i=0$ and $y_i\ne0$, so differentiating $s_i y_i=0$ gives $ds_i=0$. At an active index $dy_i=0$ and hence $dR_i=0$. Use $\lambda_3=1-\lambda_1-\lambda_2$ and $d\lambda_i=3s_i^2 ds_i$. For a single active index the derivative of the distance equation in $\lambda_i$ is $8(\lambda_i-1)\ne0$. For two, the corresponding rows in plane coordinates are $2(P-p_1)$ and $2(P-p_2)$, linearly independent at the points displayed above. The affine barycentric change of coordinates is invertible.

It follows that all $d\lambda_j$ vanish, hence all $ds_j$ vanish, including $ds_3$ since $s_3\ne0$. Now $dK=0$, so the inactive equations give $2y_iK\,dy_i=0$, implying $dy_i=0$ as well.

The implicit function theorem gives at most one nearby root for each admissible limit, with invertible augmented Jacobian. For $\varepsilon>0$ eliminating $y_i$ is regular and the remaining equations differ from (2) only by nonvanishing factors. Thus the original roots are simple. Compactness excludes any additional roots for arbitrarily small positive $\varepsilon$.

To exclude boundary zeros at the starting data we use the geometry directly. Section 3.3 gives $|p_1-p_3|<3<D$ in the boundary normalization, requiring a nonequilateral shape. In particular an equilateral triangle has no sector-boundary zero for any positive masses or $H$. Therefore the degree is at most seven at the starting data.

## 7. Continuation and sharpness

If any mass satisfies (3) for the prescribed data, Lemma 1 gives uniqueness. Otherwise deform the triangle at fixed masses, $H$ and diameter $D$. Let $A,B,C$ be the squared side lengths and set $M=D^2$. Move each squared length $X$ to $X_t=(1-t)X+tM$, for $0\le t\le1$. The largest remains $M$. The triangles remain noncollinear because their squared area, multiplied by sixteen, is

$$
\begin{aligned}
4A_tB_t-(A_t+B_t-C_t)^2
&=(1-t)^2\big(4AB-(A+B-C)^2\big)\\
&\quad+2t(1-t)M(A+B+C)+3t^2M^2>0 .
\end{aligned}
$$

The centers can be chosen continuously, for instance by placing one side on the positive horizontal axis with one endpoint at the origin and the third vertex above it. Throughout this path (3) fails for every mass. Lemma 2 rules out boundary zeros, so the degree is unchanged.

The endpoint is equilateral. Within equilateral configurations we can vary the side length, masses and $H$ through positive values to the starting data in Section 6. There are no boundary zeros on this second path either. The bound of seven on the degree therefore holds for the prescribed data, and Section 5.3 gives the bound on distinct real equilibria.

To see sharpness, place equal unit masses at the vertices of an equilateral triangle of circumradius one centered at the origin and take $H=1/4$. The origin is an equilibrium. Along a unit vector toward one vertex, reflection symmetry reduces the force at signed distance $s$ to the scalar

$$
g(s)=\frac{1-s}{((1-s)^2+H)^{3/2}}
-\frac{1+2s}{(1+s+s^2+H)^{3/2}} .
$$

We have $g(-1/2)>0$, $g(1)<0$, $g(0)=0$ and $g'(0)=3(1/2-H)/(1+H)^{5/2}>0$. There is a root in each of $(-1/2,0)$ and $(0,1)$. Rotating these two points by multiples of $2\pi/3$ gives six distinct noncentral points. Together with the center this gives seven. $\square$

## 8. Sources and scope

1. Xinglang Zhang and Zhiqing Cui, [Equilibria of three Plummer spheres](https://github.com/DelicateNorman/three-plummer-equilibria/blob/4a7a753e868e09f75d553d1c1a311823dbd15fca/proof.md), especially Sections 1 and 5. [Original problem proposal](https://github.com/OpenRSI-Foundation/physics-commons/issues/14386). The real reduction, projective equations underlying Section 5.1 and the equilateral sharpness family come from this work.
2. P. Benevieri, M. Furi, M. P. Pera and M. Spadini, [An introduction to topological degree in Euclidean spaces](https://arxiv.org/abs/2304.06463), Section 3, for standard properties of degree.

The previous special-radius submissions of [Zequn Xie](https://github.com/OpenRSI-Foundation/physics-commons/issues/15359) and [Shi Tianle](https://github.com/OpenRSI-Foundation/physics-commons/issues/15440), and [the previous general and special-shape bounds](https://github.com/OpenRSI-Foundation/physics-commons/issues/15640), were the starting context. The proof above is independent of their computer-assisted estimates. The new steps are the normalized sector count, the boundary lemma and its use in the continuation. The analytic proof and the Lean formalization both prove the stated theorem. The separate numerical studies are unnecessary for either proof. OpenAI Codex developed the proof and verification files under the contributor's direction. No independent peer review is claimed.

## Appendix. Formal verification

The Lean 4 theorem `three_plummer_spheres` states the force formula directly in Euclidean three-space. It uses the extended cardinal of the zero set, which assigns infinity to an infinite set, and verifies both the bound and equality. The formal argument uses the same sector, the boundary lemma and the two paths in Section 7. This appendix details the substitutions for parts of the analytic proof. The Lean sources use mathlib v4.12.0 and require no numerical certificates.

### A.1. Finiteness by elimination

For squared sides $A,B,C$ opposite the three centers, the formal map uses

$$
R_1=H+C\lambda_2^2+B\lambda_3^2+(B+C-A)\lambda_2\lambda_3
$$

and its cyclic permutations. These formulas agree with Section 2 on $\sum\lambda_i=1$. The equations compare $b_3s_i^2R_i$ with $b_i s_3^2R_3$, allowing arbitrary positive $b_i=m_i^{2/3}$.

Set $z=s_3/s_1$, $y=s_2/s_1$ and $X=y^3$. Divide the homogenized equations by $s_1^8$. The distances become quadratic polynomials $Q_i(X)$ with $H$ replaced by $H(1+X+z^3)^2$ and the barycentric triple by $(1,X,z^3)$. The two equations imply

$$
P=b_3Q_1-b_1z^2Q_3=0,\qquad X^2(b_3Q_2)^3-(b_2z^2Q_3)^3=0.
$$

Clear powers of the leading coefficient of $P$ when reducing the second equation modulo the first. For $P=aX^2+bX+c$ and remainder $u+vX$, a common root forces $au^2-buv+cv^2=0$. This gives a polynomial condition on $z$. At $z=0$, $P=b_3[H(1+X)^2+CX^2]$, with nonzero leading and constant coefficients. The other equation would force $Q_2=H(1+X)^2+C=0$, hence $X^2=1$, impossible for either sign. The polynomial condition is therefore nontrivial. Its constant coefficient is also checked algebraically in Lean. There are finitely many ratios $s_3/s_1$, and likewise $s_1/s_2$. The normalization of the cubes leaves at most three scales.

### A.2. A perturbation regular along an entire arc

Let $F_t$ denote the polynomial map on one of the two arcs, and $K_0$ the compact intersection of the three closed sectors with a sufficiently large closed ball. The complex parameter extension is polynomial. All zeros in $K_0$ are interior, also after sufficiently small uniform perturbations by compactness. Subtract $L s+d$, with a complex $3\times3$ matrix $L$ and a complex three-vector $d$.

If a perturbed zero is singular, $(DF_t(s)-L)v=0$ for some nonzero complex $v$. Scale any nonzero coordinate of $v$ to one. Then $t,s$, the two free coordinates of $v$ and the two corresponding free columns of $L$ determine the remaining column. The equation determines $d$. The exceptional coefficients are covered by three smooth images of real dimension at most $1+6+4+12=23$, inside a space of dimension $24$. Thus the good perturbations are dense, simultaneously for every real $t$.

### A.3. Passing through singular fibers

Along a good arc the existence of eight distinct zeros in $K_0$ is open by local inversion. It is closed as well. Compactness provides limiting tuples, and two points cannot merge because local inversion with the parameter retained gives local injectivity near any limiting zero. The same proof works with eight replaced by any positive integer.

Suppose that every sufficiently small perturbation regular at the starting fiber has fewer than eight zeros. Then the same holds at the final fiber. Otherwise eight regular final zeros would persist on an open set of small perturbations. Choose a good perturbation there and transport all eight backwards. This contradicts the starting bound and permits composition of the two arcs.

To count a possibly singular final zero $s_0$, enclose it in a closed ball with no other zero and no boundary zero, using A.1. For arbitrarily small $\alpha$ the perturbation $\alpha(s-s_0)$ makes this zero regular, since $\alpha$ need only avoid the finite spectrum of the derivative. Consequently there is no neighborhood of the zero perturbation in which every regular perturbation has zero roots in this ball.

If some sufficiently small affine perturbation had no zero in the ball, compactness would give an open set of such perturbations. The straight segment back to the unperturbed map has no boundary zeros. Apply the preceding transport argument with one in place of eight. This contradicts the preceding paragraph. Hence every small enough perturbation has a zero in the ball. Eight distinct original zeros would give eight disjoint such balls, and then eight zeros for all sufficiently small good perturbations. This proves the bound even at singular fibers.

### A.4. Starting the perturbation argument

For the data of Section 6 subtract $\varepsilon^2 P(s)$ from the three equations, with $P=(P_0,P_1,P_2)$ a small complex affine map. For fixed $\varepsilon>0$ such perturbations still fill a neighborhood of zero. The augmented equations become

$$
\sum_j s_j^3=1+\varepsilon^2 P_0(s),\qquad
s_i y_i=\varepsilon,\qquad R_i=y_i^2(K+P_i(s))\quad(i=1,2).
$$

At $(\varepsilon,P)=(0,0)$ the five-variable roots are exactly the candidates tested in Section 6, with at most one admissible lift for each. Each is regular. On a fixed sufficiently large compact sector region the quantities $K+P_i$ stay bounded away from zero at all nearby perturbed roots. Otherwise a convergent subsequence would give a limiting root with $K=0$. This also bounds $y_i$. Local inversion and compactness rule out eight lifted roots for all small parameters.

Choose the initial ball to contain all unperturbed sector roots for $0\le\varepsilon\le1$, using Lemma 3. Fix a sufficiently small positive $\varepsilon$. In any larger fixed ball the closed region outside the initial ball contains no original roots and hence none for sufficiently small perturbations. This gives the starting bound on every large enough ball, as needed when the two arcs are joined.

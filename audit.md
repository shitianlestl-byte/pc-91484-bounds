# Audit of the 17-point draft

**tianle shi** | Independent researcher | [PC-91484 research materials](README.md)

This internal check uses a second derivation and implementation within the same project. It awaits external review. The global bound uses a computer-assisted argument. The 7-point extension uses only Sections 1, 2 and 5 of [the general draft](general-17.md) and its own parameter certificate.

## 1. Jacobian and elimination

On the affine chart of that draft let $R,T,L$ be its three quadratic forms, with independent coordinates $X,z$. Write $[A,B]=A_XB_z-A_zB_X$. Differentiate $X(R/T)^{3/2}$ and $z(L/T)^{3/2}$ directly. The determinant, multiplied by $4T^4/\sqrt{RL}$, is
$$
4RTL+6XL(TR_X-RT_X)+6zR(TL_z-LT_z)
 +9Xz(T[R,L]-L[R,T]-R[T,L]).
$$
The multiplier is everywhere positive on this real chart. This expression agrees identically with the sextic in the general draft, including at $z=0$.

The second calculation uses a quadratic norm in place of an eight-row Sylvester determinant. Write $YR-T=Az^2+Bz+C$, $J=\sum_{i=0}^6 d_i z^i$ and $s_0=2$, $s_1=-B$, $s_j=-Bs_{j-1}-ACs_{j-2}$. For roots $z_1,z_2$ of the quadratic, $s_j=A^j(z_1^j+z_2^j)$. Expanding $A^6J(z_1)J(z_2)$ gives
$$
 \sum_i d_i^2 C^i A^{6-i}+
 \sum_{i<j}d_i d_j C^i A^{6-j}s_{j-i}.
$$
This is a polynomial identity and survives specialization at $A=0$. Dividing out the squared strictly positive factor by descending powers of $X$ gives 57 blocks and 6,904 nonzero integer terms. Every term agrees with the reference calculation. The standard-library rebuild does not take the earlier coefficients as input.

## 2. A separate proof of the multiplicity inequality

Here is an alternative to following complex root clusters. Fix $q_0>0$, set $t=q-q_0$ and work over $\mathbb C[[t]]$. Divide $J$ by its nonzero constant leading coefficient in $z$ to make it monic. Then the quotient by $J$ of $\mathbb C[[t]][z]$ is free of rank six. Multiplication by $f$ has determinant equal to the resultant up to a fixed nonzero factor. For example, this follows from the product of the values of $f$ on the six roots, with repetitions. This determinant is not identically zero by the constant coefficient test.

Its order in $t$ equals the complex dimension of the cokernel, namely the quotient by $(f,J)$. For completeness, row and column operations over the power-series ring can pivot on an entry of smallest order, which divides every entry, and clear its row and column. Induction diagonalizes the matrix. A diagonal entry of order $e$ contributes exactly $e$ to both quantities.

At each distinct common real point $p=(q_0,z_p)$ put $\mathfrak m_p=(t,z-z_p)$ and let $r_p$ be the order of $f$. The cokernel surjects onto the direct sum of the quotients by $(J)+\mathfrak m_p^{r_p}$. Indeed $f$ belongs to each such ideal and the distinct ideals are pairwise comaximal. The space of jets modulo $\mathfrak m_p^{r_p}$ has dimension $r_p(r_p+1)/2$. Since $J$ vanishes at $p$, its multiples use at most $(r_p-1)r_p/2$ dimensions in this jet space. The quotient therefore has dimension at least $r_p$. Adding the contributions proves the desired inequality. The removed squared factor is a unit at every positive $q_0$.

In particular, no division by the specialized quadratic coefficient, no assumption of distinct projected roots and no genericity of the mass ratio enter the argument. Even if the quadratic vanishes identically in $z$ at some $q_0$, the same proof works.

## 3. Counting and boundary cases

- The ratio curve is semialgebraic by squaring with the matching sign condition. The only pole on it is $e_3$ and its valence is two. Away from the pole and the critical set, the other ratio has nonzero derivative. A compact uncut loop would have an extremum. At a cut of order $r$ the two parallel slices in the general draft give at most $2r$ ends even if multiple half-branches have the same tangent.
- The point $S=0$ has $J<0$. On one side $k<-1$ and on the other side $g$ starts decreasing from a negative value. Strict monotonicity keeps that arc unavailable. Neither end can hit a positive target. This loses two incidences, including when both ends meet the same vertex.
- If every critical preimage at the positive target has order one for $f$, the ratio curve there is smooth. The local order of the second ratio minus its target can still be even. Such a zero contributes two nearby solutions on one side and zero on the other. This explains the two-sided average. If a curve order exceeds one, the incidence count already saves a point. Degree one is used only at regular levels.
- The high-mass region in Section 1 cannot simply be omitted from the 17-point proof. The certificate concerns variation after excluding that region. Passing to boundaries preserves upper bounds on coefficient variations by sign persistence and deletion. Persistence of degenerate solutions is not required.

## 4. Verification boundary

The 77 sign tests were independently recomputed on dehomogenized charts. Setting the chart variable $u=1$ loses no coefficient because the polynomials are homogeneous in $(u,v,w)$ in region N and its subcharts, or in $(u,v)$ in region O. For the latter the third variable is untouched. All 349,871 nonzero coefficient tests passed with their original multiplicities across tests. The packed multiplication uses a digit base exceeding twice the product of the two coefficient one-norms. The per-variable strides exceed every possible output exponent.

Count.lean proves the sign-count implication and three arithmetic consequences for any even budget. Differences.lean proves the alternating-subsequence implication for a sign column and a difference column obeying Step. For integers it proves Step directly. Z3 checks the real version of Step, the elementary parameter implications, the parity consequences and the limb formulas. Neither proof assistant establishes the full reduction from the differential equation, the resultant identity in arbitrary degree, the topology, Descartes' theorem or the correctness of all verifier code. The controls and sign tests are exact computations or conservative integer enclosures, with the scope recorded in [the main proof](region.md).

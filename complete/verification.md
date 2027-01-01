# Verification notes for PC-91484

The analytic proof in [proof.md](proof.md) stands on its own. This file gives a second way to initialize the continuation. The complete Lean theorem is a separate check of the general result.

## A finite alternative to the limiting argument in Section 6

For the example from [PCR-15440](https://github.com/shitianlestl-byte/pc-91484-radius/tree/20c975f9e5ccba57e45640b02c9ebb9a36209d1c), take squared sides opposite vertices $1,2,3$ equal to $(20,21,22)$, masses $(22,21,20)$, and $H=2$. Earlier work enclosed seven real equilibria. The auxiliary calculation here encloses the **entire normalized complex fiber** and shows that just seven of its points lie in the product of closed sectors. This last fact is needed for the starting degree.

Put $s_i=m_i^{1/3} t_i$ and $\lambda_i=m_i t_i^3$. This real positive diagonal change preserves each sector. In (2) of the paper we can now use three integer polynomials

$$
\begin{aligned}
F_0 &= \lambda_1+\lambda_2+\lambda_3-1,\\
F_1 &= t_1^2 R_1-t_3^2 R_3,\qquad
F_2 = t_2^2 R_2-t_3^2 R_3,\\
R_1 &= 2+22\lambda_2^2+21\lambda_3^2+23\lambda_2\lambda_3,\\
R_2 &= 2+22\lambda_1^2+20\lambda_3^2+21\lambda_1\lambda_3,\\
R_3 &= 2+21\lambda_1^2+20\lambda_2^2+19\lambda_1\lambda_2 .
\end{aligned}
$$

The last three formulas follow by expansion on $F_0=0$. Expressing the squared distances this way changes the last two components off $F_0=0$ only by polynomial multiples of $F_0$. Indeed the vector difference in the two expressions for $P-p_i$ is $F_0p_i$. At a zero, the corresponding Jacobians differ only by elementary row operations and nonzero scalings.

### Completeness over the complex numbers

The two homogeneous octics of Section 5.1 have at most 64 distinct projective zeros by Bézout. At least 18 lie on $S=\sum_i\lambda_i=0$, by the argument of [Zhang and Cui, Section 1](https://github.com/DelicateNorman/three-plummer-equilibria/blob/4a7a753e868e09f75d553d1c1a311823dbd15fca/proof.md). Here are the details. On the two-dimensional complex vector space $\sum_i\lambda_i=0$, the map $\lambda\mapsto W=\sum_i\lambda_i p_i$ is a linear isomorphism. The null condition $W\cdot W=0$ picks two distinct projective directions. No corresponding $\lambda_i$ vanishes, since a nonzero real edge vector has nonzero squared length. Each direction has nine distinct projective lifts under $\lambda_i=m_i t_i^3$, by taking two independent cube roots after fixing the third coordinate. All the lifted points have all three $Q_i=0$.

Every projective zero off $S=0$ has precisely three affine lifts with $S=1$. Thus there are at most $3(64-18)=138$ distinct normalized complex zeros. The following calculation certifies 138 disjoint neighborhoods, each with a simple zero. This exhausts the possibilities.

### Integer contraction test

Each row of [centers.txt](centers.txt) lists the real and imaginary parts of three Gaussian integers $C_i$ in coordinate order. Let $D=10^{24}$ and $B=10^8$. Work on $\max_i|z_i|\le1$ and substitute

$$
t_i=\frac{C_i+Bz_i}{D}.
$$

Clear denominators by multiplying $F_0$ by $D^3$ and $F_1,F_2$ by $D^8$. The result $G$ has Gaussian integer coefficients. Write $L=G'(0)$, $\Delta=\det L$, $A=\operatorname{adj}L$. The program checks that $\Delta\ne0$ and that the linear part of $AG$ is exactly $\Delta z$. Define $N=AG-\Delta z$. With $N_{i,\alpha}$ the coefficient of $z^\alpha$ in the $i$th component, the check is

$$
\sum_\alpha \max(1,|\alpha|)
  \left(|\operatorname{Re}N_{i,\alpha}|+|\operatorname{Im}N_{i,\alpha}|\right)
 < \max(|\operatorname{Re}\Delta|,|\operatorname{Im}\Delta|),
$$

where $|\alpha|$ denotes total degree. This places $-N/\Delta$ strictly inside the unit polydisc and bounds the induced maximum norm of its derivative by a number strictly less than one throughout. The contraction mapping theorem gives a unique fixed point, which is a zero of $G$. Its Jacobian is nonsingular because $I+N'/\Delta$ is invertible. Separation of the centers in at least one real or imaginary coordinate by more than $2B$ gives disjointness.

For a coordinate $C_i=x+iy$, a strict inside test is $x-B>0$ and $3(x-B)^2>(|y|+B)^2$. A strict outside test is $x+B<0$, or both $|y|>B$ and $(|y|-B)^2>3\max(0,x+B)^2$. Every polydisc is either inside in all coordinates or outside in at least one. Exactly seven are inside, with all center coordinates real. Conjugation and uniqueness force their zeros to be real.

### Consequence for the main proof

All seven sector zeros are simple, so the starting degree is seven. For these masses each ratio $\rho$ exceeds one, independently of shape and radius. Lemma 2 therefore permits deforming to an equilateral triangle with the same masses. From there Section 7 applies without any appeal to a zero-mass limit. This gives an alternative check on the most delicate multiplicity issue in the starting count. It does not replace the boundary lemma, the no-escape argument, or the general use of degree.

Run `python -I verify.py` with Python 3.10 or later. The script uses only the standard library and reads the integer center file next to it. Rounding, randomized searches and the choice of a numerical root finder play no part in the validation. The diagnostic scripts used in discovery are separated from the verifier.

## Lean proof

The [statement](lean/Statement.lean) and the [single-file version](PlummerSeven.lean) prove the unrestricted sharp bound. See [the Lean guide](lean/README.md) for the proof organization and reproduction instructions. The appendix of the [paper](proof.md) explains the affine perturbations used for the formal count. Neither the numerical generator nor the Gaussian-integer tables above are used in Lean.

# Upper bounds for the number of equilibria of three Plummer spheres

**tianle shi** | Independent researcher | 31 December 2026

Partial result for [Physics Commons PC-91484](https://openrsi.foundation/openrsi-physics/commons/p/PC-091484/). This contribution gives a computer-assisted argument for **at most 17 distinct real equilibria in general** and **at most 9 for every isosceles triangle**, with the conjectured **7** in the cases below. The unrestricted seven-point conjecture remains open in this work. Neither 17 nor 9 is claimed to be attainable.

Take three noncollinear fixed centers, three arbitrary positive masses and a common Plummer radius $h>0$. Count each degenerate equilibrium once. There is no rotation or additional field.

## Results and proofs

| Geometry | Upper bound | Argument |
|---|---:|---|
| Arbitrary triangle | 17 | [General proof](general-17.md) and [alternative multiplicity argument](audit.md) |
| Every isosceles triangle | 9 | [Critical curve in the half triangle](proof.md) |
| Isosceles with any of the conditions below | 7 | [Parameter bounds and two mass windows](proof.md), [equal base masses](isosceles.md) |
| Equilateral, including unequal masses | 7 | [Equilateral proof and local extension](equilateral.md) |
| A closed two-dimensional region of scalene shapes, every radius | 7 | [Three mass ratios](region.md) |
| Squared sides and squared radius proportional to $(100,103,106,11)$ | 7 | [Exterior points and three projections](scalene.md) |

For base length $b$ and altitude $a$ of an isosceles triangle, write $L=4(a/b)^2$, $H=4(h/b)^2$ and let $\mu$ be the larger base mass divided by the smaller. Each condition on its own suffices for seven.

- $\mu=1$ or $\mu\ge 1.03$.
- $L\le2.7$ or $L=3$.
- $H\le1.08$ or $H\ge1.28$.
- $2.82\le L\le2.98$ and $1.115\le H\le1.125$.

For the scalene region let $s<m<l$ be the squared side lengths in increasing order. The conditions are $m/s\ge9.9$ and $m/s+2|l/s-15|\le10.1$. All displayed endpoints are included. Each proof defines its own normalization.

## Method and relation to earlier work

[Zhang and Cui](https://github.com/DelicateNorman/three-plummer-equilibria/blob/4a7a753e868e09f75d553d1c1a311823dbd15fca/proof.md) obtain a bound of 43 and give the barycentric formulation. The general argument here fixes one mass ratio and counts stationary points of a second ratio using a degree-36 polynomial. An exterior arc and the signed count in the triangle reduce the bound. For isosceles shapes the two halves lead to different intervals of the projection variable. Endpoint signs reduce the stationary-point counts on the two graphs. For scalene shapes the three cyclic ratios must multiply to one.

[Xie's result](https://openrsi.foundation/openrsi-physics/commons/r/PCR-15359/) and [PCR-15440](https://openrsi.foundation/openrsi-physics/commons/r/PCR-15440/) cover small radii. Some special cases here use PCR-15440 for that part of their range. The proof of 17 is independent of those small-radius estimates. The [community review of PCR-15440](https://github.com/OpenRSI-Foundation/physics-commons/issues/15440#issuecomment-8228278022) concerns the earlier work.

## Reproduction

See [recorded output](check_output.txt) and [research record](log.md). Run in this directory with assertions enabled. The tests used Python 3.10.6 with python-flint 0.9.0 and z3-solver 5.5.0, Lean 4.12.0 with Std, and PowerShell 7 with .NET for the regional certificate. The C# check creates temporary tables under generated/.

General bound and scalene cases

~~~text
python independent.py --cross
python verify.py
python charts.py
python family.py
pwsh -NoProfile -File check.ps1 -Compare
python scalene.py
~~~

Isosceles and equilateral cases

~~~text
python coefficients.py
python isosceles.py
python check.py
python separation.py
python windows.py
~~~

Formal components

~~~text
python audit_obligations.py
python obligations.py
python geometry.py
lean -j2 Count.lean
lean -j2 Cover.lean
lean -j2 Differences.lean
lean -j2 Joint.lean
lean -j2 Iso.lean
lean -j2 Mesh.lean
lean -j2 Budget.lean
lean -j2 Windows.lean
~~~

The finite checks include coefficient identities, interval covers, sign tests, and implications from explicit counting hypotheses. The Lean files report their axiom dependencies. The analytic and geometric reductions, topology, degeneracies and the link between computations and mathematical statements require expert review. There is no end-to-end formal proof here.

The contributor directed the investigation. OpenAI Codex developed the arguments, wrote the proofs and programs, and ran the checks. Text and data are licensed under CC BY 4.0. Code is licensed under Apache-2.0.

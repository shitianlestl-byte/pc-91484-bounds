# Research record for PC-91484

**tianle shi** | Independent researcher | 31 December 2026

This is a retrospective summary of the research, including unsuccessful attempts. Times are approximate UTC file milestones on 31 December 2026. The full AI session export is omitted. [Reproduction commands](README.md) and [test output](check_output.txt) accompany the proofs.

## General bound and three directions

- By 01:18 the unrestricted argument used a real mass-ratio curve and a degree-36 eliminant. An unconditional limit of eighteen coefficient changes fails in a large mass-ratio regime. A separate uniqueness argument removes that regime. The finite test preserves an example with twenty changes.
- By 01:56 a second expansion of the ratio Jacobian and a quadratic norm reproduced the 6,904 integer terms. A second argument addressed coincident projections. A single projection could leave too many roots, so three candidate intervals were compared using the product of the cyclic ratios. For the closed shape region the integer enclosure eliminated the last compatible triples at depth 12. A direct arbitrary-precision attempt on the whole region was too slow.
- By 03:06 the equilateral and reflection-symmetric branches had separate proofs. An exterior degree argument gave a second scalene case. A stress example leaves at least ten projected roots in every direction. The joint test excludes the last compatible triple at depth 25. Enlarging the squared radius interval to the full range from 10 to 11 at those fixed squared sides was unsuccessful.

## Isosceles shapes with unequal base masses

- By 03:51 the two reflected graphs were combined with a projection of the critical curve. Removing an extraneous factor reduced the degree from 21 to 14. Three projections covered 17 parameter charts. The idea of allowing only two stationary points everywhere fails at $L=2.9,H=1.12$. Four stationary points of the ratio on the critical curve are certified there. Two separated turning values give a sharper bound in a rectangle.
- At about 03:52 the separate mass windows had passed their checks for a base mass ratio of at least 1.03. Moving the first threshold to 1.02 left cells unresolved with this subdivision. The successful bound uses 228 and 12 terminal cells in the two windows. This leaves part of the near-equal mass range open.

## Review scope

The human contributor chose the problem, directed the investigation and requested independent rederivation, joint use of the three directions and formal checking. OpenAI Codex (GPT-6) carried out the mathematical development, programming and drafting. Exploration used Python, SymPy, NumPy and python-flint. Verification also used Lean, Z3, C# and PowerShell. Cross-checks within this project are internal. The unified release was rerun from clean copies using the commands in the README. The unrestricted seven-point bound and sharpness of the larger upper bounds are unresolved here.

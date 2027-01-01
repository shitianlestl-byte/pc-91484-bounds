# Lean 4 proof of the sharp seven-point bound

The last theorem in [Statement.lean](Statement.lean) is `three_plummer_spheres`. It states the force equation in full for three points of `EuclideanSpace ℝ (Fin 3)`. The hypotheses are noncollinearity, a positive common radius and three positive masses. The conclusion counts the zero set using `Set.encard`, so it also rules out infinite zero sets. The second part proves equality is attained.

The sources use [Lean 4.12.0](https://github.com/leanprover/lean4/releases/tag/v4.12.0) and [mathlib v4.12.0](https://github.com/leanprover-community/mathlib4/commit/809c3fb3b5c8f5d7dace56e200b426187516535a). The proof term does not depend on a root table, a conjectural axiom, a Python routine or a numerical oracle. Its reported axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

With elan, Git and Python 3.10+ installed, use this directory as the working directory. The first two commands require network access to obtain the pinned dependencies.

```sh
lake update
lake exe cache get
lake env python -I check_lean.py
```

Alternatively, set up a matching Lean and mathlib environment with `lean` on the executable search path and mathlib plus its dependencies on `LEAN_PATH`. In this environment use `python -I check_lean.py` directly. This second setup was used for the [recorded checks](../check_output.txt).

The script checks the import order, compiles all 54 modules to a fresh temporary directory with warnings treated as errors, and checks 55 printed axiom reports against the three-name list above. See [check_lean.py](check_lean.py) and [lakefile.toml](lakefile.toml).

### Single-file proof

[PlummerSeven.lean](../PlummerSeven.lean) combines these modules in dependency order. The first command below is optional and regenerates the combined source. Run the commands from the present directory.

```sh
python -I single_file.py
lake env lean --trust=0 -j3 -DwarningAsError=true ../PlummerSeven.lean
```

The equivalent single-file check in a prepared environment, from the parent directory, is `lean --trust=0 -j3 -DwarningAsError=true PlummerSeven.lean`. The file imports only mathlib modules.

### Additional audits

Use a fresh working directory with the combined file and the [two audit scripts](../audit/) and a matching mathlib environment. Put the working directory on the Lean search path in addition to the library directories. The compiled proof file is local build output. No compiled artifacts need to be downloaded from this submission.

```sh
lean --trust=0 -j3 -DwarningAsError=true -o PlummerSeven.olean PlummerSeven.lean
lean -DwarningAsError=true Problem.lean
lean --run Replay.lean
```

[Problem.lean](../audit/Problem.lean) restates the question with the force summed over `Fin 3` and with the conjunction of finiteness and `Set.ncard ≤ 7`. Its proof uses only the final theorem from the submission. [Replay.lean](../audit/Replay.lean) loads the freshly compiled declarations and asks the Lean kernel to replay them over a separate environment containing their standard library dependencies. The recorded run replayed 1,152 safe declarations, of which 802 were theorem declarations including generated lemmas. It also checked that none referenced any of the 259 excluded compiler runtime entries. Those entries were never added to the replay environment. This is a second check with the same Lean kernel. It does not constitute an independent human review.

## How the argument fits together

| Mathematical step | Principal sources |
| --- | --- |
| Actual force, arbitrary positive masses, three-dimensional statement | [Theorem](Theorem.lean), [PC91484](PC91484.lean), [Statement](Statement.lean) |
| Injective lift of distinct real equilibria into the sectors | [Barycentric](Barycentric.lean), [RealLift](RealLift.lean) |
| Nonzero multiplier, conjugation, admissible reordering and change to the boundary frame | [Triangle](Triangle.lean), [Intrinsic](Intrinsic.lean), [Cut](Cut.lean), [Similarity](Similarity.lean), [Coordinates](Coordinates.lean) |
| Phase, geometry and mass estimates from Sections 3–4 | [Phase](Phase.lean), [Lift](Lift.lean), [Angles](Angles.lean), [Frame](Frame.lean), [Scale](Scale.lean), [Estimates](Estimates.lean), [Mass](Mass.lean), [Boundary](Boundary.lean), [GlobalBoundary](GlobalBoundary.lean) |
| A secant proof of the dominant mass criterion and uniqueness for any later radius | [Secant](Secant.lean), [Dominance](Dominance.lean), [Forces](Forces.lean), [Physical](Physical.lean) |
| Compactness in a continuous family, including the small-mass limit | [Escape](Escape.lean), [Horizon](Horizon.lean), [Compact](Compact.lean), [Uniform](Uniform.lean), [Gauge](Gauge.lean) |
| Elementary ratio elimination and finite fibers | [Quadratic](Quadratic.lean), [Eliminant](Eliminant.lean), [Projection](Projection.lean), [FiniteFiber](FiniteFiber.lean) |
| Dense affine perturbations regular along an entire real parameter arc | [Perturb](Perturb.lean), [Generic](Generic.lean) |
| Local inversion, transport of the count and persistence at singular zeros | [ImplicitRoots](ImplicitRoots.lean), [CountLocal](CountLocal.lean), [ArcCount](ArcCount.lean), [Transport](Transport.lean), [Anchor](Anchor.lean), [Persistence](Persistence.lean) |
| Fixed-diameter deformation and equilateral arc | [System](System.lean), [Segment](Segment.lean), [Deform](Deform.lean) |
| Limiting cubic coordinates, the two extra variables, regularity and stable starting bound | [Start](Start.lean), [SupportLimit](SupportLimit.lean), [SeedFiber](SeedFiber.lean), [SeedJacobian](SeedJacobian.lean), [SeedLocal](SeedLocal.lean), [SeedPerturb](SeedPerturb.lean), [SeedLift](SeedLift.lean), [SeedEntry](SeedEntry.lean) |
| Seven distinct points and an explicit realizing triangle in three-space | [Sharp](Sharp.lean), [Seven](Seven.lean), [PC91484](PC91484.lean) |

In [Triangle.lean](Triangle.lean), the quantities `a,b,c` are squared opposite sides. The condition $4ab-(a+b-c)^2>0$ is derived from noncollinearity. The mass parameters `m,n,o` in this structure give physical masses via `power32`, meaning $x\sqrt{x}$. The theorem `mass_onto` shows every positive mass occurs. The sector is $\lVert z\rVert\le 2\operatorname{Re}z$. The complex squared distances come from a bilinear form.

The [paper](../proof.md) uses degree in its main text. Its appendix describes the different counting argument actually implemented in Lean. The formalization proves the physical theorem end to end. Some supporting modules also record alternative intermediate steps, for example [Nonzero](Nonzero.lean) in a fixed coordinate frame.

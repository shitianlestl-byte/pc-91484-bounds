# PC-91484 · The sharp bound is seven

**Tianle Shi**

Independent researcher

[Physics Commons problem](https://openrsi.foundation/openrsi-physics/commons/p/PC-091484/) · [English PDF](proof.pdf) · [English text](proof.md) · [中文 PDF](proof-zh.pdf) · [中文全文](proof-zh.md)

**Theorem.** Three fixed noncollinear Plummer centers in Euclidean three-space, with arbitrary positive masses and one common positive core radius, have at most seven distinct real force equilibria. A degenerate equilibrium counts once. Seven occur for equal unit masses at $(2,0,0)$, $(-1,\sqrt{3},0)$ and $(-1,-\sqrt{3},0)$ with core radius one.

This submission provides a written proof and a complete Lean 4 formalization of the upper bound and equality case. It is offered for expert review. There is no official problem checker and no claim of independent acceptance.

## Verify the theorem

Read [the final statement](lean/Statement.lean) first. The theorem `three_plummer_spheres` writes out the original force equation and uses the extended cardinal of the set of its real zeros. An infinite set would have cardinal infinity. The [indexed-sum check](audit/Problem.lean) also derives finiteness and the ordinary cardinal bound from that one theorem.

The entire proof is available as [one Lean file](PlummerSeven.lean), with only mathlib dependencies. In an existing Lean 4.12.0 environment with mathlib v4.12.0 on the search path, run from this directory.

```sh
lean --trust=0 -j3 -DwarningAsError=true PlummerSeven.lean
```

For setup from scratch, modular checking and extra checks, see [the verification guide](lean/README.md). The [recorded local outputs](check_output.txt) include the standard Lean axiom reports and a [kernel replay](audit/Replay.lean) of the 1,152 safe declarations in the combined file. The proof uses no numerical tables and no added axioms.

## Key steps

1. **Complex coordinates.** The real equilibria lift injectively to zeros of a polynomial map in three sectors of angle $120^\circ$. Each coordinate is a cube root of a barycentric weight.
2. **Boundary zeros.** A zero on any sector face forces one mass to dominate. Let $D$ be the diameter, $h$ the radius and $\rho$ the ratio of the other two masses combined to this one. The boundary forces $\rho<1/8$ and $\rho D^2/h^2<5/4$. These inequalities give uniqueness for the real problem.
3. **Continuation.** Otherwise change the squared sides linearly to those of an equilateral triangle of the same diameter. Both inequalities cannot hold together anywhere on this path. The equilateral family itself has no boundary zeros at any masses or radius.
4. **Count.** Let two masses tend to zero on the equilateral triangle. Two auxiliary coordinates resolve the singular limit, leaving at most $1+2+2+2$ regular candidates. The bound transports back, including at singular final zeros.

Sections 5–7 of the [paper](proof.md) use Brouwer degree. The appendix describes the Lean proof, which obtains the required counting properties by perturbations, local inversion and compactness. In particular it proves persistence of isolated complex zeros. A separate [exact integer certificate](verification.md) initializes the count at a different triangle and can be checked by running `python -I verify.py` with Python 3.10 or later. The certificate is optional.

## Sources and attribution

The algebraic starting point and example come from [Zhang and Cui](https://github.com/DelicateNorman/three-plummer-equilibria/blob/4a7a753e868e09f75d553d1c1a311823dbd15fca/proof.md) ([proposal](https://github.com/OpenRSI-Foundation/physics-commons/issues/14386)). The [earlier result of Xie](https://github.com/OpenRSI-Foundation/physics-commons/issues/15359), [radius bound](https://github.com/OpenRSI-Foundation/physics-commons/issues/15440) and [bounds of 17 and 9](https://github.com/OpenRSI-Foundation/physics-commons/issues/15640) provided the context. The present argument removes all shape, mass-ratio and radius restrictions on the bound of seven. The analytic proof uses [standard properties of Brouwer degree](https://arxiv.org/abs/2304.06463).

OpenAI Codex (GPT-6) developed the argument, calculations and Lean proof under the contributor's direction. The [research log](log.md) and [selected mathematical records](trace/README.md) document the development.

## License

Original text and data in this directory are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code in this directory is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0). Linked third-party work retains its own terms.

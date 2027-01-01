"""Make the single-file version of the proof. Only standard-library Python is needed."""
from pathlib import Path
import re
import runpy
import sys

ROOT = Path(__file__).resolve().parent
MODULES = runpy.run_path(str(ROOT / "check_lean.py"))["MODULES"]


def combined():
    imports = []
    completed = set()
    sections = []
    for name in MODULES:
        src = (ROOT / (name + ".lean")).read_text(encoding="utf-8")
        body = []
        for line in src.splitlines():
            if line.startswith("import "):
                dep = line.split()[1]
                if dep.startswith("Mathlib."):
                    if dep not in imports:
                        imports.append(dep)
                elif dep not in completed:
                    raise ValueError("Unknown dependency " + dep)
            else:
                body.append(line.rstrip())
        completed.add(name)
        text = "\n".join(body).strip()
        depth = len(re.findall(r"^(?:noncomputable )?section$", text, re.M))
        depth -= len(re.findall(r"^end$", text, re.M))
        if depth < 0:
            raise ValueError(name)
        sections.append("-- " + name + ".lean\n" + text + "\nend"*depth)
    intro = """/-!
# The sharp bound of seven for three Plummer spheres

Tianle Shi, Independent researcher. OpenAI Codex, under the contributor's direction.
Physics Commons PC-91484. Lean 4.12.0, mathlib v4.12.0. Apache-2.0.

This file combines the modules in dependency order. The final statement
three_plummer_spheres is at the end and writes out both force equations.
The proof uses affine perturbations and local inversion for the count.
It needs no external computations, root tables or conjectural hypotheses.
-/"""
    return "\n".join("import " + dep for dep in imports) + "\n\n" + intro + "\n\n" + "\n\n".join(sections) + "\n"


if __name__ == "__main__":
    destination = Path(sys.argv[1]) if len(sys.argv) == 2 else ROOT.parent / "PlummerSeven.lean"
    if destination.parent.resolve() == ROOT:
        raise ValueError("Choose a path outside the modular source folder")
    destination.write_bytes(combined().encode("utf-8"))
    print("Created", destination.name, "from", len(MODULES), "modules.")

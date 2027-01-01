"""Clean Lean run in a temporary directory. Use lake env python check_lean.py."""
import os
import re
from pathlib import Path
import subprocess
import tempfile
import sys

MODULES = "Angles Frame Scale Estimates Mass Phase Lift Boundary Secant Dominance Coordinates Escape Horizon Compact Uniform Nonzero Start Sharp Seven Triangle Intrinsic Cut Similarity GlobalBoundary Forces Physical Barycentric RealLift Perturb Generic ImplicitRoots CountLocal ArcCount Transport Anchor Persistence Quadratic Eliminant Projection FiniteFiber System Gauge Segment Deform SupportLimit SeedFiber SeedJacobian SeedLocal SeedPerturb SeedLift SeedEntry Theorem PC91484 Statement".split()
ROOT = Path(__file__).resolve().parent


def run(args, env):
    p = subprocess.run(args, cwd=ROOT, env=env, encoding="utf-8", errors="replace",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode or "sorryAx" in p.stdout or "error:" in p.stdout:
        print(p.stdout)
        raise SystemExit("Failed: " + args[0] + " " + args[-1])
    return p.stdout.strip()


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    env = dict(os.environ)
    version = run(["lean", "--version"], env)
    print(version, flush=True)
    if "version 4.12.0," not in version:
        raise RuntimeError("Use the pinned Lean 4.12.0 toolchain")
    if {f.stem for f in ROOT.glob("*.lean")} != set(MODULES):
        raise RuntimeError("Unexpected module set")
    earlier = set()
    for name in MODULES:
        src = (ROOT / (name + ".lean")).read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by)\b", src):
            raise RuntimeError("Unapproved declaration or tactic in " + name)
        for dep in re.findall(r"^import (\S+)", src, flags=re.M):
            if not dep.startswith("Mathlib.") and dep not in earlier:
                raise RuntimeError("Unknown or out-of-order import " + dep)
        earlier.add(name)
    with tempfile.TemporaryDirectory(prefix="pc91484-") as out:
        env["LEAN_PATH"] = os.pathsep.join([out] + ([env["LEAN_PATH"]] if env.get("LEAN_PATH") else []))
        reports = set()
        n = 0
        for name in MODULES:
            cmd = ["lean", "-j2", "-DwarningAsError=true", "-o", str(Path(out)/(name+".olean")), name+".lean"]
            result = run(cmd, env)
            print("PASS", name+".lean")
            if result:
                print(result)
                for line in result.splitlines():
                    match = re.fullmatch(r"'(.*?)' depends on axioms: \[(.*)\]", line)
                    if match is None:
                        raise RuntimeError("Unexpected Lean output in " + name)
                    if set(match[2].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
                        raise RuntimeError("Unexpected axiom used by " + match[1])
                    reports.add(match[1])
                    n += 1
            sys.stdout.flush()
        required = {"Plummer.at_most_seven", "Plummer.example_exact",
                    "Plummer.PC91484", "three_plummer_spheres"}
        if not required.issubset(reports):
            raise RuntimeError("Missing final axiom reports")
        print("Passed", len(MODULES), "modules and", n, "axiom reports.")


if __name__ == "__main__":
    main()

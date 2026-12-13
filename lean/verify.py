"""Rebuild the local Lean modules against the locked, built dependencies."""

from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import argparse
import json
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PAPER = "2513d56ae799e71f27236291229c05498f79b81b4194108507307e4b4fbc6385"
VERSION = "4.34.1"


SCOPE = "Theorem 1.2 of v66 for finite simple graphs of sufficiently large maximum degree."


def check_report(report):
    """Require the project-wide scan and both statements of the main result."""
    if not re.search(r"^Audited [1-9][0-9]* local theorem declarations and their transitive axioms\.$",
                     report, re.M):
        raise RuntimeError("Missing axiom report")
    for theorem in ("theorem_1_2", "total_coloring"):
        prefix = f"'TotalColoring.{theorem}' depends on axioms:"
        if prefix + " [propext, Classical.choice, Quot.sound]" not in report:
            raise RuntimeError(f"Unexpected or missing axioms for {theorem}")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def sources():
    files = sorted((ROOT / "TotalColoring").rglob("*.lean")) + [ROOT / "TotalColoring.lean"]
    return {".".join(p.relative_to(ROOT).with_suffix("").parts): p for p in files}


def run(args, env):
    for attempt in range(3):
        p = subprocess.run(args, cwd=ROOT, env=env, encoding="utf-8", capture_output=True)
        if p.returncode == 0:
            return p.stdout + p.stderr
        if "failed to read file" not in p.stdout + p.stderr:
            break
    raise RuntimeError(f"{args[-1]} failed\n{p.stdout}{p.stderr}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--scratch", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--paper", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.receipt.exists():
        raise FileExistsError(args.receipt)
    if digest(args.paper) != PAPER:
        raise ValueError("Expected the immutable v1.0.0 source")
    mods = sources()
    paths = [*mods.values(), ROOT / "Audit.lean", ROOT / "lean-toolchain",
             ROOT / "lake-manifest.json", ROOT / "lakefile.toml", ROOT / "verify.py"]

    def snapshot():
        return {p.relative_to(ROOT).as_posix(): digest(p) for p in paths}

    before = snapshot()
    imports = {}
    for name, p in mods.items():
        text = p.read_text(encoding="utf-8")
        imports[name] = set(re.findall(r"^import (TotalColoring[.\w]*)\s*$", text, re.M))
        if imports[name] - mods.keys():
            raise ValueError(f"{name} references missing modules")
    if set(mods) - {"TotalColoring"} != imports["TotalColoring"]:
        raise ValueError("List every local proof module in TotalColoring.lean")
    env = os.environ.copy()
    version = run([args.lean, "--version"], env).strip()
    if not version.startswith(f"Lean (version {VERSION},"):
        raise ValueError(version)
    args.scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.scratch.resolve()) as tmp:
        out = Path(tmp)
        upstream = [s for s in env.get("LEAN_PATH", "").split(os.pathsep)
                    if s and not (Path(s) / "TotalColoring").exists()
                    and not (Path(s) / "TotalColoring.olean").exists()]
        env["LEAN_PATH"] = os.pathsep.join([tmp] + upstream)
        env["LEAN_NUM_THREADS"] = "2"
        cmd = [args.lean, "-DwarningAsError=true"]

        def build(name):
            p = mods[name].relative_to(ROOT)
            obj = out / p.with_suffix(".olean")
            obj.parent.mkdir(exist_ok=True, parents=True)
            result = run([*cmd, "-o", str(obj), p.as_posix()], env)
            if result.strip():
                print(result.strip(), flush=True)
            if not obj.exists():
                raise RuntimeError(f"No object for {name}")
            print(f"Checked {name}", flush=True)
            return name

        done = set()
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while len(done) < len(mods):
                ready = sorted(k for k in mods if k not in done and imports[k] <= done)
                if not ready:
                    raise RuntimeError("Circular local imports")
                done.update(pool.map(build, ready))
        audit = run([*cmd, "Audit.lean"], env)
        check_report(audit)
        print(audit, flush=True)
    if mods != sources() or before != snapshot():
        raise RuntimeError("Source changed during verification")
    result = {"scope": SCOPE,
              "release": "https://github.com/Altifina-Dev/total-coloring/releases/tag/v1.0.0",
              "source_sha256": PAPER, "lean": version, "inputs": before,
              "rebuilt_local_modules": sorted(done), "audit": audit.splitlines()}
    with args.receipt.open("x", encoding="utf-8", newline="\n") as f:
        f.write(json.dumps(result, indent=2, ensure_ascii=False) + "\n")


if __name__ == "__main__":
    main()

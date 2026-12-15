"""Rebuild the library, check theorem signatures and audit their dependencies."""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CLAIMS = (
    "XorAnd.cutLowerBound",
    "XorAnd.translationLowerBound",
    "XorAnd.factorFourThirds",
    "XorAnd.familyLowerBound",
    "XorAnd.Example.sixHasH",
    "XorAnd.Example.sixExact",
    "XorAnd.Blocks.rankWitnesses",
    "XorAnd.Blocks.windows",
)


def capture(*cmd):
    return subprocess.check_output(cmd, cwd=ROOT, text=True, encoding="utf-8")


def audit(log):
    reports = {}
    for name in CLAIMS:
        pattern = (rf"'{re.escape(name)}'\s+" +
                   r"(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")
        matches = re.findall(pattern, log)
        if len(matches) != 1:
            raise ValueError(f"Missing or ambiguous report for {name}")
        dependencies = {s.strip() for s in matches[0].split(",") if s.strip()}
        reports[name] = dependencies
        if dependencies - ALLOWED:
            raise ValueError(f"{name} has additional dependencies: {dependencies - ALLOWED}")
    return reports


def main():
    expected = (ROOT / "expected.txt").read_text(encoding="utf-8")
    for flags in ([], ["-O"]):
        out = capture(sys.executable, "-I", "-B", *flags, "verify.py")
        if out != expected:
            raise ValueError(f"Python output differs from expected.txt\n{out}")
    print(out, end="", flush=True)
    version = capture("lake", "env", "lean", "--version")
    pin = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    if not re.search(rf"\bversion {re.escape(pin)}\b", version):
        raise ValueError(f"Expected Lean {pin}, found {version.strip()}")
    print(version, end="", flush=True)
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    result = subprocess.run(["lake", "env", "lean", "Audit.lean"], cwd=ROOT,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            encoding="utf-8", text=True)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    saved = (ROOT / "axioms.txt").read_text(encoding="utf-8")
    if audit(result.stdout) != audit(saved):
        raise ValueError("Dependency sets differ from axioms.txt")
    print(f"Signatures and axiom audit passed for {len(CLAIMS)} claims.")


if __name__ == "__main__":
    main()

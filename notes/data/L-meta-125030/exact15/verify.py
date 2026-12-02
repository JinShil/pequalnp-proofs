"""Build and audit the certificate with this repository's pinned Lean."""

from pathlib import Path
import os
import re
import subprocess
from tempfile import TemporaryDirectory


SOURCES = Path(__file__).resolve().parent / "src"
PROOF = "CompleteExactModules"
THEOREM = "PEqualNP.Outside.V_meta_125030__k15"
PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def dependencies():
    seen = set()
    ordered = []

    def visit(module):
        if module in seen:
            return
        path = SOURCES / f"{module}.lean"
        if not path.is_file():
            return
        seen.add(module)
        for child in re.findall(r"(?m)^import (\S+)\s*$", path.read_text(encoding="utf-8")):
            visit(child)
        ordered.append(path)

    visit(PROOF)
    return ordered


def main():
    inherited = os.environ.get("LEAN_PATH")
    if not inherited:
        raise SystemExit("Run under lake env from the repository's lean directory.")
    with TemporaryDirectory(prefix="L-meta-125030-lean-") as storage:
        target = Path(storage)
        environment = os.environ.copy()
        environment["LEAN_PATH"] = os.pathsep.join([storage, inherited])
        lean = ["lean", "-j", "1", "-s", "65536", "-M", "5250", "-R", str(SOURCES)]
        for source in dependencies():
            print(f"Checking {source.stem}", flush=True)
            output = target / source.with_suffix(".olean").name
            subprocess.run([*lean, "-o", str(output), str(source)], env=environment, check=True)
        audit = target / "AxiomAudit.lean"
        audit.write_text(f"import {PROOF}\n\n#print axioms {THEOREM}\n", encoding="utf-8")
        result = subprocess.run(["lean", str(audit)], env=environment, check=True, text=True,
                                stdout=subprocess.PIPE)
        print(result.stdout, end="")
        reported = re.search(r"depends on axioms: \[([^\]]*)\]", result.stdout)
        if not reported or set(re.split(r",\s*", reported.group(1).strip())) - PERMITTED_AXIOMS:
            raise SystemExit("The axiom audit did not report the permitted axiom set.")


if __name__ == "__main__":
    main()


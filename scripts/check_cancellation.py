"""Run the official checker on all public theorems in the cancellation or return modules.

After scripts/verify.sh, run from the project root with the same kit and Lean.
Only partial results are checked. No external submission is made.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

MODULES = ("Pivot Loss Dilate Translate Progression DiagonalTest Half "
           "Clip Envelope ClipCheck BudgetCheck").split()
KIT = Path(os.environ.get("RULE30_KIT", ".lake/Rule30PrizeKit")).resolve()
BUILD = Path(".lake/build/lib/lean").resolve()
PIN = "7d3db02c24801be01b618a0d6514f565cda2dee4"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--returns", action="store_true", help="Check the return modules")
    args = parser.parse_args()
    modules = "Returns Branching Inverse Rank EqualityGraph Drift".split() if args.returns else MODULES
    if subprocess.check_output(["git", "-C", KIT, "rev-parse", "HEAD"], text=True).strip() != PIN:
        raise SystemExit("Unexpected kit revision")
    subprocess.run(["git", "-C", KIT, "diff", "--exit-code", "HEAD", "--", "Check.lean"], check=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(KIT/"lean/.lake/build/lib/lean"), str(BUILD)]))
    count = 0
    for module in modules:
        source = Path("Thirty", module+".lean").read_text()
        ns = {"ClipCheck": "Clip", "Drift": "GateDrift"}.get(module, module)
        heads = ["Thirty."+ns+"."+name for name in re.findall(r"^theorem ([\w.]+)", source, re.M)]
        if not heads:
            raise SystemExit("No public theorems found in "+module)
        cmd = ["lean", "-j1", "--run", KIT/"Check.lean", "Thirty."+module, "--claim", "partial"]
        for name in heads:
            cmd.extend(["--headline", name])
        proc = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, text=True)
        data = json.loads(proc.stdout.splitlines()[-1])
        if (proc.returncode or data["verdict"] != "pass" or data["newAxioms"]
                or not data["replay"]["ok"] or not data["importsStatements"]
                or [x["name"] for x in data["headlines"]] != heads):
            raise SystemExit(proc.stdout)
        count += len(heads)
        print(f"{module} passed for {len(heads)} partial results", flush=True)
    print(f"Checked {count} partial results in {len(modules)} modules")


if __name__ == "__main__":
    main()

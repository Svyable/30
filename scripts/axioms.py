"""Require every listed theorem and reject unapproved axioms."""
import re
import subprocess
import sys

heads = """Width.deadline Width.exclude_two Width.problem1_of_overshoots
Kicks.tradeoff Kicks.tradeoff_sharp Kicks.two_margins Kicks.center_margins
Propagation.bands Propagation.cofinal_71_over_60
Balance.problem2_iff_sparse_mismatches Balance.problem2_iff_greedy_extensions
Balance.discrepancy_of_certificate Balance.transient_of_aligned
Balance.problem1_of_cofinal_aligned Balance.both_of_aligned
Balance.split_of_aligned Balance.late_splits Balance.time_of_aligned
Quartic.quartic Quartic.certificate Quartic.move Quartic.gap Quartic.interpolate
Quartic.balance Quartic.split Quartic.multiples Quartic.aperiodic Quartic.time Quartic.joint
ReturnFront.escape ReturnFront.of_solid ReturnFront.all_widths ReturnFront.bands ReturnFront.cofinal
GateDrift.dichotomy GateDrift.exclude_crossings
Dispatch.necessary Dispatch.sharp Dispatch.ceiling Dispatch.constant_iff
Coherent.shell Coherent.path_iff Coherent.of_problem1 Coherent.shell_iff Coherent.past_end
Balance.boundary Balance.split_of_energy Quartic.split_budget
Factorial.prefix_bound Factorial.cubic Factorial.overlap Factorial.balance Factorial.divisor
Factorial.splits Factorial.aperiodic Factorial.time Factorial.of_quartic Factorial.joint
Mean.dips Mean.select_stride Mean.rare_stride Mean.transfer Mean.balance Mean.splits
Mean.aperiodic Mean.time Mean.joint
scan_spec extend Rays.steps""".split()
root = sys.argv[1]
if root == "Thirty":
    heads += """Checkpoints.swept terminal_mask prefix_lower prefix_attained
                transient_add_period_ge dyadic_optimum Rays.exact_coverage Rays.sixteen Rays.pointwise
                Cost.block Cost.wt_spec Cost.counts Cost.total_time""".split()
elif root != "Thirty.Structural":
    raise SystemExit("Unexpected root")
audit = f"import {root}\n" + "".join(f"#print axioms Thirty.{name}\n" for name in heads)
log = subprocess.check_output(["lean", "--stdin"], input=audit, text=True)
print(log, end="")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in heads:
    match = re.search(r"'Thirty\." + re.escape(name) +
                      r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", log)
    if not match or (match[1] and set(re.split(r",\s*", match[1])) - allowed):
        raise SystemExit(f"Axiom audit failed for {name}")
print(f"Audited {len(heads)} theorems")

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
Clock.checked Clock.distinct Clock.size Clock.growth Clock.determines Clock.mixture
Clock.deadline Clock.exclude Clock.center
EdgeBias.code_lt EdgeBias.code_inj EdgeBias.same_past EdgeBias.same_tip_iff
EdgeBias.local_bound EdgeBias.prediction_bound EdgeBias.period_bound
EdgeBias.problem1_of_misses EdgeBias.problem1_of_twins EdgeBias.matches_iff
EdgeBias.extension_bias EdgeBias.frequency_bound EdgeBias.balance_bound
EdgeBias.both_of_small EdgeBias.normal_of_small EdgeBias.problem1_of_unbounded_twins
EdgeBias.local_optimum EdgeBias.depth_mono
Radix.unit_ok Radix.peel Radix.linear Radix.actual Radix.noCarry Radix.corr_range Radix.probe Repair.energy Repair.cost Repair.robust
Cancellation.prediction Cancellation.uniform Cancellation.balance
Cancellation.aperiodic Cancellation.joint
Pivot.transport Pivot.local_selector Pivot.from_crop Pivot.flip Pivot.pair_score Pivot.identity Pivot.remainder Pivot.bound Pivot.vanishes Pivot.converse Pivot.signed_bound Pivot.upper_iff Pivot.across Pivot.defect_iff Pivot.locked Pivot.problem1_iff
Loss.short_overlap Loss.sparse Loss.matching Loss.of_counts Loss.erosion Loss.logarithmic
Dilate.select_stride Dilate.every Dilate.often
Translate.dual Translate.square Translate.inner Translate.origin Translate.full Translate.translate
Progression.row_bound Progression.transfer Progression.accuracy Progression.iff_every Progression.iff_often Progression.joint Progression.aperiodic
DiagonalTest.sound DiagonalTest.complete DiagonalTest.iff_tail DiagonalTest.iff_recurrent DiagonalTest.joint DiagonalTest.aperiodic DiagonalTest.fixed DiagonalTest.of_upper
Half.transfer Half.iff_powers Half.joint Half.iff_diagonals Half.prizes
Clip.positive_ok Clip.total_ok
Envelope.certified Envelope.drift
Returns.collision Returns.Path.join Returns.Path.shorten Returns.rigidity
Returns.Branch.binary
Branching.force Branching.binary Branching.exclude
Inverse.last Inverse.law Inverse.probe_eq Inverse.exact_horizon
Inverse.aligned Inverse.detect Inverse.lift Inverse.tail
Inverse.criterion Inverse.children Inverse.no_period Inverse.obstruction
Inverse.sharp
Rank.Relay.append Rank.check_sound Rank.Cover.join Rank.Cover.pad
Rank.Cover.masked Rank.Cover.exclude Rank.Cover.center Rank.verifies_sound
Rank.cover_1 Rank.cover_11 Rank.cover_1011 Rank.cover_1101
Rank.cover_1111 Rank.cover_101001 Rank.cover_1001111 Rank.cover_1101111
Rank.cover_10111111 Rank.cover_101111111 Rank.cover_1010011111 Rank.cover_10000001111
Rank.cover_100000000001 Rank.cover_motif Rank.arrangement_cover Rank.no_arrangement
Rank.no_arrangement_center
EqualityGraph.missing GateDrift.linear_dichotomy GateDrift.exclude_band GateDrift.exclude_close GateDrift.exclude_fixed
scan_spec extend Rays.steps""".split()
root = sys.argv[1]
if root == "Thirty":
    heads += """Clip.measured
BudgetCheck.exact_value BudgetCheck.thousand BudgetCheck.hundred BudgetCheck.all_strides
                Checkpoints.swept terminal_mask prefix_lower prefix_attained
                transient_add_period_ge dyadic_optimum Rays.exact_coverage Rays.sixteen Rays.pointwise
                Cost.block Cost.wt_spec Cost.counts Cost.total_time
                Deadline.checked Deadline.separates Deadline.capacity Deadline.states
                Deadline.misses Deadline.obstruction Spectrum.checked Spectrum.bounds
                Spectrum.attained Spectrum.distance Spectrum.short_period""".split()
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

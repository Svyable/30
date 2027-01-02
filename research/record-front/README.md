# Record-front cube (source-only candidate)

Exact donor: WolframInstitute/Rule30PrizeKit at e93d9af5a0137fd6ff9ca3dba40598de3a7c97b4, Rule30RightRecordMaskOrder.lean ff8c0c25b887d756b85a0cd3c9e1152cdce34002 and Rule30RightPeriods.lean 5fab2b4c5576f6f93cfce7e75bab55e1f3cdeff8.
Credit the kit's strict-period records, antiperiod theorem, and the cited Support-Set Calculus (DOI 10.5281/zenodo.22747739). The simultaneous arbitrary-pattern argument is a new application here, not a priority assertion.

Given any odd q, stride P=q*2^a, start t, and m target bits, a sample j<2^m matches all m selected singleton record rays. Induction: adding 2^m to j preserves earlier bits because their periods divide 2^(a+m), and flips the new bit because q is odd. The result is phase-independent. For a template H(d,t) periodic with step P after a common T, choose the negated predicted record bits at t≥T. The simultaneous matches are simultaneous template discrepancies at the same sample. All records are distinct and have depth ≤2^(a+i+1), so taking t>2^(a+m) makes all corresponding actual sites positive.

A spacetime template periodic in both coordinates has a common period P in moving-front coordinates (take a common multiple). For example, spatial period155 and temporal period10 imply moving-front period310 (a=1,q=155). Thus no such template uniformly approximates the growing true singleton's positive-east row with bounded Hamming defects. This does NOT exclude eventual periodicity of a fixed finite strip or the original center. There is no prize claim.

Independent direct diagonal recurrence check (not a Lean proof): first seven record depths 1,3,4,6,7,9,15. 400 arithmetic progression blocks, 2480 samples, all realized all patterns (see check.py). The code was independently run in JS from the same recurrence. Lean leaf remains uncompiled until exact native gate.

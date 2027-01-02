# Finite moving-front evidence does not determine fixed-center behavior

**Written native candidate; not yet independently compiled or replayed.** This is a theorem about the premises needed for a transfer, not a resolution or refutation of the original singleton Rule 30 prize questions.

## Exact barrier

Fix any finite front depth D. At the actual singleton origin, the front site of depth d at time t is t−d. Its backward light cone starts at initial position −d, never farther left. The PrizeKit's [seed_perturbation](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e93d9af5a0137fd6ff9ca3dba40598de3a7c97b4/lean/Ruliology/CellularAutomata/Rule30Realization.lean) gives a genuine whole-line Rule 30 initial row x agreeing with the singleton seed at every p≥−D; its fixed center agrees through D and is permanently white afterwards. Its initial left tail is altered; it is **not** the singleton, nor a finite periodic torus or a locally relaxed strip.

By the native [evol_window](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e93d9af5a0137fd6ff9ca3dba40598de3a7c97b4/lean/Ruliology/CellularAutomata/Rule30LightCone.lean), every ray of depths 0 through D agrees with the original singleton at **every time**, not merely over a finite observation window. The converse is as strong: given the initial strictly-right half-line, observing the complete front prefix at even one arbitrary t recovers exactly the corresponding initial half-line p≥−D. Inductively recover the boundary cell at −d; if it differs from the known reference, the native leftmost-input flip law forces the front ray to differ at time t.

In particular the already native-verified [record cube](../record-front/README.md) at fixed a,m (whose record depths are bounded by 2^(a+m)) survives for every start and odd stride in one true Rule 30 evolution with an eventually-white center, by choosing D=2^(a+m). This is an actual typed use of `ray_cube`, not a duplicate derivation. A different witness may be needed for each finite depth D. The quantifier is ∀D∃x, **not** ∃x∀D: the latter would force the full initial singleton. The result also preserves the entire finite-record histogram, as the rays themselves coincide.

## The remaining nonlocal premise

Any transfer from finite east-front information (even entire infinite-time histories of finitely many genuine record rays) to a fixed-center aperiodicity or density conclusion needs an additional premise: actual finite-left/singleton support must be used quantitatively, or the observed depths must grow without bound so that the center can no longer be hidden. This barrier does not show that exploiting the full singleton condition is impossible. It does not prove the prize target or disprove a singleton-specific conjecture.

## Native sources and controls

- Pinned Wolfram Institute PrizeKit e93d9af5a0137fd6ff9ca3dba40598de3a7c97b4: `Rule30Realization.lean` blob 99b8b2d957f946961d2d04ff8c12fd207ba54b14, `Rule30LightCone.lean` blob 7cb277c1ae43548894c0f95490415ac66add9f2e. Credit the donor's seed perturbation, left permutivity and exact locality; no priority claim for these.
- Svyable/30 merged #9 source at 4ff8aaf5077df889c3fa1d5744ac120332605563, `research/record-front/Rule30RecordFrontCube.lean` blob da5a1069cc95900f8884e4126aa59fb62544ecd1. Actual original gate 53264666804/job164951285274 verified this donor; it has not yet checked the new client.
- Independently reproduced finite controls: 13,770 complete-front prefix bijection samples over depths 0–7, times 0–8 and three right initial patterns; 8,330 center and full-front observations on finite realization prefixes for D=0,…,16, t≤48, all pass. The actual provided `check.py` encodes the same exact scalar controls; no claim that finite prefixes prove the infinite construction.

Future focused gate: pin donor and both source leaves; build the exact client closure using native Lean 4.35.0, strict direct compilation, named standard-only axiom checks and fresh client replay. No official prize submission, no external donor edits.

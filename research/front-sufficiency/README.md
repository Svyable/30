# Finite moving-front evidence does not determine fixed-center behavior

**Native verified scope; four theorems with standard-only audit and fresh replay.** This is a theorem about the premises needed for a transfer, not a resolution or refutation of the original singleton Rule 30 prize questions.

## Exact barrier

Fix any finite front depth D. At the actual singleton origin, the front site of depth d at time t is t−d. Its backward light cone starts at initial position −d, never farther left. The PrizeKit's [seed_perturbation](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e93d9af5a0137fd6ff9ca3dba40598de3a7c97b4/lean/Ruliology/CellularAutomata/Rule30Realization.lean) gives a genuine whole-line Rule 30 initial row x agreeing with the singleton seed at every p≥−D; its fixed center agrees through D and is permanently white afterwards. Its initial left tail is altered; it is **not** the singleton, nor a finite periodic torus or a locally relaxed strip.

By the native [evol_window](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e93d9af5a0137fd6ff9ca3dba40598de3a7c97b4/lean/Ruliology/CellularAutomata/Rule30LightCone.lean), every ray of depths 0 through D agrees with the original singleton at **every time**, not merely over a finite observation window. The converse is as strong: given the initial strictly-right half-line, observing the complete front prefix at even one arbitrary t recovers exactly the corresponding initial half-line p≥−D. Inductively recover the boundary cell at −d; if it differs from the known reference, the native leftmost-input flip law forces the front ray to differ at time t.

In particular the already native-verified [record cube](../record-front/README.md) at fixed a,m (whose record depths are bounded by 2^(a+m)) survives for every start and odd stride in one true Rule 30 evolution with an eventually-white center, by choosing D=2^(a+m). This is an actual typed use of `ray_cube`, not a duplicate derivation. A different witness may be needed for each finite depth D. The quantifier is ∀D∃x, **not** ∃x∀D: the latter would force the full initial singleton. The result also preserves the entire finite-record histogram, as the rays themselves coincide.

## The remaining nonlocal premise

Any transfer from finite east-front information (even entire infinite-time histories of finitely many genuine record rays) to a fixed-center aperiodicity or density conclusion needs an additional premise: actual finite-left/singleton support must be used quantitatively, or the observed depths must grow without bound so that the center can no longer be hidden. This barrier does not show that exploiting the full singleton condition is impossible. It does not prove the prize target or disprove a singleton-specific conjecture.

## Native sources and controls

- Pinned Wolfram Institute PrizeKit e93d9af5a0137fd6ff9ca3dba40598de3a7c97b4: `Rule30Realization.lean` blob 99b8b2d957f946961d2d04ff8c12fd207ba54b14, `Rule30LightCone.lean` blob 7cb277c1ae43548894c0f95490415ac66add9f2e. Credit the donor's seed perturbation, left permutivity and exact locality; no priority claim for these.
- Svyable/30 merged #9 source at 4ff8aaf5077df889c3fa1d5744ac120332605563, `research/record-front/Rule30RecordFrontCube.lean` blob da5a1069cc95900f8884e4126aa59fb62544ecd1. Actual original gate 53264666804/job164951285274 verified this donor; the new client has its own exact receipt below.
- Independently reproduced finite controls: 13,770 complete-front prefix bijection samples over depths 0–7, times 0–8 and three right initial patterns; 8,330 center and full-front observations on finite realization prefixes for D=0,…,16, t≤48, all pass. The actual provided `check.py` encodes the same exact scalar controls; no claim that finite prefixes prove the infinite construction.

The original uncompiled source was 08e36eec40c80da09544e6f2a26775bda391b6d6. The first gate reported two core-only proof-script diagnostics. The corrected semantic source [76fbed7ac4d2029ca5d101a0442e27b0e6e7a0b3](https://github.com/Svyable/30/commit/76fbed7ac4d2029ca5d101a0442e27b0e6e7a0b3) changes only those proof-script idioms; theorem statements and controls are unchanged.

## Exact verification receipt

- Source leaf Git blob: `be6e9604c754bbf13aa8476f0f23b084bbc17823`; checker blob `010138938fd0320e881d36ff14acb5d780b96df3`.
- Verifier [fc3907184b76a49ebf94cd8571abc3cb1dad5aee](https://github.com/Svyable/30/commit/fc3907184b76a49ebf94cd8571abc3cb1dad5aee), [native gate 53283109153/job 165010145063](https://github.com/Svyable/30/actions/runs/53283109153/job/165010145063), 2027-01-02 UTC, completed successfully.
- Pinned official Lean 4.35.0 binary SHA256 `7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d`. Nineteen native build jobs; strict direct compilation of the new client and #9 source; eleven named axiom checks use only `propext`, `Classical.choice`, `Quot.sound`; both leaves passed independent `leanchecker --fresh -v`.
- Exact scalar controls under Python normal and optimized modes agree: `13770 8330`, totaling 22,100 checks. These are finite corroboration, not proof of the infinite statement.

The ordinary integration gate repeats the focused checks at its own exact commit; the original successful receipt above does not pre-approve a later integration. No official prize submission, no external donor edits or prize solution claim.

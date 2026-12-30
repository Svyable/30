module
public import Thirty.Stitch
public import Thirty.Suffix

/-!
The first 589824 bits pin down the exact minimum of T + P. The threshold
is attained for the finite prefix. No assertion of eventual periodicity is made.
-/

@[expose] public section
namespace Thirty
open Checkpoints Ruliology.CellularAutomata.Rule30Prize

/-- Each positive lag through 589804 has a mismatch among the last 20 positions. -/
theorem terminal_mask :
    slice (conflicts traceBits 589804 (589824-589804)) 1 589804 = 2^589804-1 := by
  decide +kernel

theorem prefix_lower {T P} (per : Fits 589824 T P) : 589805 ≤ T+P :=
  lower swept (w := 589804) (by decide) terminal_mask per

/-- The last 19 bits are also present starting at time 352282. -/
theorem prefix_attained : Fits 589824 352282 237523 ∧ 352282+237523 = 589805 := by
  refine ⟨(fits_iff swept (by decide : 0 < 237523) (by decide : 352282+237523 ≤ 589824)).mpr ?_, rfl⟩
  decide +kernel

/-- An unconditional bound on *every* witness for the negation of Problem 1. -/
theorem transient_add_period_ge {T P : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → center (t+P) = center t) : 589805 ≤ T+P :=
  prefix_lower ⟨hp, fun t ht _ => per t ht⟩

/-- The earlier power-of-two milestone is also sharp. -/
theorem dyadic_swept :
    Prefix (traceBits >>> 65536) 524288 524288 65536 row256 := by
  refine ⟨cut256.1,fun i hi => ?_⟩
  rw [Nat.testBit_shiftRight, show 65536+(524288-1-i) = 589824-1-i by omega,
    cut256.2 i hi]

theorem dyadic_optimum :
    (∀ T P, Fits 524288 T P → 524269 ≤ T+P) ∧ Fits 524288 195247 329022 := by
  constructor
  · intro T P per
    exact lower dyadic_swept (w := 524268) (by decide) (by decide +kernel) per
  · apply (fits_iff dyadic_swept (by decide : 0 < 329022)
      (by decide : 195247+329022 ≤ 524288)).mpr
    decide +kernel

end Thirty

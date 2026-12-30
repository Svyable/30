module
public import Thirty.Stitch
public import Thirty.Suffix

/-!
The first 524288 bits pin down the exact minimum of T + P. The threshold
is attained for the finite prefix. No assertion of eventual periodicity is made.
-/

@[expose] public section
namespace Thirty
open Checkpoints Ruliology.CellularAutomata.Rule30Prize

/-- Each positive lag through 524268 has a mismatch among the last 20 positions. -/
theorem terminal_mask :
    slice (conflicts traceBits 524268 (524288-524268)) 1 524268 = 2^524268-1 := by
  decide +kernel

theorem prefix_lower {T P} (per : Fits 524288 T P) : 524269 ≤ T+P :=
  lower swept (w := 524268) (by decide) terminal_mask per

/-- The last 19 bits are also present starting at time 195247. -/
theorem prefix_attained : Fits 524288 195247 329022 ∧ 195247+329022 = 524269 := by
  refine ⟨(fits_iff swept (by decide : 0 < 329022) (by decide : 195247+329022 ≤ 524288)).mpr ?_, rfl⟩
  decide +kernel

/-- An unconditional bound on *every* witness for the negation of Problem 1. -/
theorem transient_add_period_ge {T P : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → center (t+P) = center t) : 524269 ≤ T+P :=
  prefix_lower ⟨hp, fun t ht _ => per t ht⟩

end Thirty

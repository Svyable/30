module
public import Thirty.Optimal
public import Thirty.Rays

/-! The exact first prefix witnessing both values for every class modulo 32768.
A lower bound for every positive input in the kit's binary one-tape model. -/

@[expose] public section
namespace Thirty.Rays
set_option exponentiation.threshold 65536
open Checkpoints Ruliology.CellularAutomata Rule30Problem3 Rule30Prize

/-- Every class except possibly 31589 (reverse index 1178) is already covered. -/
theorem mask15 :
    ((flags (traceBits >>> 65536) 32768 14) ||| 2^1178) % (2^32768) = 2^32768-1 := by
  decide +kernel

theorem early {r : Nat} (hr : r < 32768) (ne : r ≠ 31589) : Flip 524288 15 r := by
  apply pair_of_flag dyadic_swept (k := 15) (b := 14) hr (by decide) (by decide)
  let j := 32768-1-r
  have hj : j < 32768 := by dsimp [j]; omega
  have exc : 1178 ≠ j := by dsimp [j]; omega
  have hb := congrArg (fun z : Nat => z.testBit j) mask15
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true hj,
      Bool.true_and, Nat.testBit_or, Nat.testBit_two_pow, decide_eq_false exc,
      Bool.or_false] at hb
  exact hb

theorem initial_run {n : Nat} (hn : n < 588645) (hr : n % 32768 = 31589) :
    center n = true := by
  have test : ∀ j : Fin 17,
      traceBits.testBit (589824-1-(31589 + 32768*j.val)) = true := by decide +kernel
  rw [← swept.2 _ (by omega)]
  have e : n = 31589 + 32768*(n/32768) := by omega
  rw [e]
  exact test ⟨n/32768,by omega⟩

theorem first_white : center 588645 = false := by
  rw [← swept.2 _ (by decide)]
  decide +kernel

/-- N counts observations, starting with c(0). -/
theorem exact_coverage (N : Nat) :
    (∀ r < 2^15, Flip N 15 r) ↔ 588646 ≤ N := by
  constructor
  · intro h
    obtain ⟨u,v,_,hu,_,hv,pu,pv,ne⟩ := h 31589 (by decide)
    by_cases late : 588646 ≤ N
    · exact late
    · exact False.elim (ne ((initial_run (by omega) pu).trans (initial_run (by omega) pv).symm))
  · intro large r hr
    by_cases ex : r = 31589
    · subst r
      refine ⟨31589,588645,by decide,by omega,by decide,by omega,by decide,by decide,?_⟩
      rw [initial_run (by decide) (by decide), first_white]
      decide
    obtain ⟨u,v,hu,uu,hv,vv,pu,pv,ne⟩ := early hr ex
    exact ⟨u,v,hu,by omega,hv,by omega,pu,pv,ne⟩

theorem sixteen {M : Machine} {T : Nat → Nat} (ok : Computes M center T)
    {n : Nat} (hn : 16384 ≤ n) : 16 ≤ T n :=
  steps ((exact_coverage 588646).mpr (by decide)) ok (d := 15) (by decide) hn

/-- At least one step beyond the bit length, capped at 16. -/
theorem pointwise {M : Machine} {T : Nat → Nat} (ok : Computes M center T)
    {n : Nat} (hn : 0 < n) : min (n.log2+2) 16 ≤ T n := by
  have h := Nat.log2_self_le (Nat.ne_of_gt hn)
  have le := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show min (n.log2+1) 15 - 1 ≤ n.log2 by omega)
  have r := steps ((exact_coverage 588646).mpr (by decide)) ok
    (d := min (n.log2+1) 15) (by omega) (Nat.le_trans le h)
  omega

end Thirty.Rays

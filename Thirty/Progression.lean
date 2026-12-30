module
public import Thirty.Translate
public import Thirty.Dilate

/-!
# An equivalent progression test for the full positive correlation budget

The shifts can depend on the observed length. Their number only depends on
the desired accuracy. No absolute values of off-diagonal entries are required.
-/

@[expose] public section
namespace Thirty.Progression
open Ruliology.CellularAutomata Rule30SourceEnergy Rule30Prize
open Radix Cancellation Translate Dilate

private theorem single (m i : Nat) (x : Int) :
    rsum m (fun j => if i = j then x else 0) = if i < m then x else 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [rsum_succ, ih]; grind

private theorem spacing (n p i j : Nat) :
    gap (n+i*p) (n+j*p) = gap i j * p := by
  unfold gap
  rw [Nat.add_mul, Nat.sub_mul, Nat.sub_mul]
  omega

theorem row_bound {n m p : Nat} (g : Good n m p) (hm : 0 < m) (i : Nat) (hi : i < m) :
    rsum m (fun j => score n (n+i*p) (n+j*p)) ≤ 2*(n:Int) := by
  have e : rsum m (fun j => (m:Int)*score n (n+i*p) (n+j*p)) ≤
      rsum m (fun j => (n:Int) + (if i=j then (m:Int)*n else 0)) := by
    apply rsum_le_rsum
    intro j hj
    unfold score
    rw [spacing]
    by_cases eq : i=j
    · rw [ite_eq_left eq, show gap i j = 0 by unfold gap;omega, Nat.zero_mul,origin,
        show max 0 (n:Int) = n by omega]
      omega
    · rw [ite_eq_right eq]
      have pos : 0 < gap i j := by unfold gap;omega
      have b := g.2.2 (gap i j) pos (by unfold gap;omega)
      by_cases h : 0 ≤ corr n (gap i j*p)
      · rw [show max 0 (corr n (gap i j*p)) = corr n (gap i j*p) by omega]
        omega
      · rw [show max 0 (corr n (gap i j*p)) = 0 by omega, Int.mul_zero]
        omega
  rw [rsum_mul, rsum_add, rsum_const, single, ite_eq_left hi] at e
  apply Int.le_of_mul_le_mul_left _ (show (0:Int) < m by omega)
  grind

/-- A single progression at a single horizon controls every lag. -/
theorem transfer {n m p : Nat} (hm : 0 < m) (g : Good n m p) :
    (m:Int)*(budget n)^2 ≤ 18*(n:Int)^4 := by
  let s := fun i => n+i*p
  have low (i : Nat) (_ : i<m) : n ≤ s i := by unfold s;omega
  have high (i : Nat) (hi : i<m) : s i < 2*n := by
    have := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hi g.1) g.2.1
    unfold s; omega
  have y := translate n m s low high
  have l : load n m s ≤ rsum m (fun _ => 2*(n:Int)) :=
    rsum_le_rsum _ fun i hi => row_bound g hm i hi
  rw [rsum_const] at l
  have b := Int.mul_le_mul_of_nonneg_left
    (Int.mul_le_mul_of_nonneg_left l (show (0:Int) ≤ n by omega)) (Int.sq_nonneg (3*(n:Int)))
  have z := Int.le_trans y b
  apply Int.le_of_mul_le_mul_left _ (show (0:Int) < m by omega)
  grind

theorem accuracy {n p a : Nat} (ha : 0 < a) (g : Good n (18*a^2) p) :
    (a:Int)*budget n ≤ (n:Int)^2 := by
  have h := transfer (Nat.mul_pos (by decide) (Nat.pow_pos ha)) g
  push_cast at h
  by_cases e : (a:Int)*budget n ≤ (n:Int)^2
  · exact e
  have u := Int.mul_pos (show 0 < (a:Int)*budget n - (n:Int)^2 by omega)
      (show 0 < (a:Int)*budget n + (n:Int)^2 by have := Int.sq_nonneg (n:Int);omega)
  grind

theorem iff_every : Estimate ↔ Every := by
  refine ⟨every, fun h a ha => ?_⟩
  obtain ⟨L, hL⟩ := h (18*a^2) (Nat.mul_pos (by decide) (Nat.pow_pos ha))
  refine ⟨L,fun n hn => ?_⟩
  obtain ⟨_,g⟩ := hL n hn
  exact accuracy ha g

theorem iff_often : Dips ↔ Often := by
  refine ⟨often, fun h a ha L => ?_⟩
  obtain ⟨n,hn,_,g⟩ := h (18*a^2) (Nat.mul_pos (by decide) (Nat.pow_pos ha)) L
  exact ⟨n,hn,accuracy ha g⟩

theorem joint (h : Every) : Problem1 ∧ Problem2 :=
  Cancellation.joint (iff_every.mpr h)

theorem aperiodic (h : Often) : Problem1 :=
  Cancellation.aperiodic (iff_often.mpr h)

end Thirty.Progression

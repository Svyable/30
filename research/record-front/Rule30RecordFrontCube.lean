module

public import Ruliology.CellularAutomata.Rule30RightRecordMaskOrder

/-!
# Simultaneous record-ray patterns on an arithmetic progression

The singleton right-front record rays from Rule30RightRecordMaskOrder
realize every finite binary pattern along a prescribed arithmetic
progression whose stride has the corresponding dyadic valuation.
This is a joint strengthening of the individual antiperiod identities.
It obstructs bounded-defect periodic moving-front templates, not
eventual periodicity or half-density of the fixed center column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RecordFrontCube
open Rule30Diagonals Rule30RightPeriods Rule30RightRecordMaskOrder Rule30Jen

noncomputable def recordIndex (e : Nat) : Nat := predecessor e + 1

private theorem pred_spec (e : Nat) :
    Per (predecessor e) (2 ^ e) ∧ ¬ Per (predecessor e + 1) (2 ^ e) := by
  obtain ⟨a,b,_⟩ := Classical.choose_spec (exists_last e)
  exact ⟨a,b⟩

theorem recordIndex_lt {i e : Nat} (h : i < e) :
    recordIndex i < recordIndex e := by
  have hp := (per_step (pred_spec i).1).pow_mono (show i + 1 ≤ e by omega)
  have hb := (per_iff_le_last (pred_spec e).1 (pred_spec e).2
    (predecessor i + 1)).mp hp
  unfold recordIndex
  omega

theorem recordIndex_bound (e : Nat) : recordIndex e ≤ 2 ^ (e + 1) := by
  have h := per_bound (pred_spec e).1
  have hpos := Nat.two_pow_pos e
  have h2 : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [Nat.pow_succ]; omega
  unfold recordIndex
  omega

theorem ray_fixed_multiple {i e : Nat} (h : i < e) (q t : Nat) :
    ray i (t + q * 2 ^ e) = ray i t := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, ray_fixed i e _ h, ih]

theorem ray_flip_multiple (e q t : Nat) :
    ray e (t + q * 2 ^ e) =
      if q % 2 = 0 then ray e t else !ray e t := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, ray_flip, ih]
    by_cases h : q % 2 = 0
    · have h' : (q + 1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (q + 1) % 2 = 0 := by omega
      simp [h, h']

/-- All patterns on consecutive record rays occur within one dyadic block
of stride q*2^a, starting at ANY t, provided q is odd. -/
theorem ray_cube (a q t m : Nat) (hq : q % 2 = 1)
    (target : Nat → Bool) :
    ∃ j < 2 ^ m, ∀ i < m, ray (a + i) (t + (q * 2 ^ a) * j) = target i := by
  induction m with
  | zero =>
    refine ⟨0, by decide, ?_⟩
    intro i hi
    omega
  | succ m ih =>
    obtain ⟨j,hj,hold⟩ := ih
    have two : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    by_cases h : ray (a + m) (t + (q * 2 ^ a) * j) = target m
    · refine ⟨j, by omega, ?_⟩
      intro i hi
      by_cases he : i = m
      · subst i
        exact h
      · exact hold i (by omega)
    · have ht : t + (q * 2 ^ a) * (j + 2 ^ m) =
          (t + (q * 2 ^ a) * j) + q * 2 ^ (a + m) := by
        simp only [Nat.mul_add, Nat.pow_add, Nat.mul_assoc, Nat.add_assoc]
      refine ⟨j + 2 ^ m, by omega, ?_⟩
      intro i hi
      by_cases he : i = m
      · subst i
        rw [ht, ray_flip_multiple]
        have hq0 : q % 2 ≠ 0 := by omega
        simp [hq0]
        cases hr : ray (a + m) (t + (q * 2 ^ a) * j) <;>
          cases hs : target m <;> simp_all
      · rw [ht, ray_fixed_multiple (show a + i < a + m by omega)]
        exact hold i (by omega)

private theorem template_at_multiple (H : Nat → Nat → Bool) (P T d t j : Nat)
    (hp : ∀ d s, T ≤ s → H d (s + P) = H d s) (ht : T ≤ t) :
    H d (t + P * j) = H d t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, hp d _ (by omega), ih]

/-- Every common-period moving-front template admits arbitrarily many
simultaneous wrong predictions at distinct record depths. The template
is permitted an initial transient. -/
theorem template_all_wrong (H : Nat → Nat → Bool) (a q T t m : Nat)
    (hq : q % 2 = 1) (ht : T ≤ t)
    (hp : ∀ d s, T ≤ s → H d (s + q * 2 ^ a) = H d s) :
    ∃ j < 2 ^ m, ∀ i < m,
      R (recordIndex (a + i)) (t + (q * 2 ^ a) * j) =
        !H (recordIndex (a + i)) (t + (q * 2 ^ a) * j) := by
  obtain ⟨j,hj,h⟩ := ray_cube a q t m hq
    (fun i => !H (recordIndex (a + i)) t)
  refine ⟨j,hj,?_⟩
  intro i hi
  rw [template_at_multiple H (q * 2 ^ a) T _ t j hp ht]
  exact h i hi

/-- The mismatches occur at positive physical sites, not outside the
singleton's light cone, when the start time exceeds the depth bound. -/
theorem positive_record_site (a i m t : Nat) (hi : i < m)
    (ht : 2 ^ (a + m) < t) :
    0 < (t : Int) - recordIndex (a + i) := by
  have hb := recordIndex_bound (a + i)
  have hp : 2 ^ (a + i + 1) ≤ 2 ^ (a + m) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Distinct record indices supply distinct positive-east mismatch sites
in a single actual singleton row. -/
theorem front_all_wrong (H : Nat → Nat → Bool) (a q T t m : Nat)
    (hq : q % 2 = 1) (ht : T ≤ t) (hfront : 2 ^ (a + m) < t)
    (hp : ∀ d s, T ≤ s → H d (s + q * 2 ^ a) = H d s) :
    ∃ j < 2 ^ m, ∀ i < m,
      0 < ((t + (q * 2 ^ a) * j : Nat) : Int) - recordIndex (a + i) ∧
      cell (t + (q * 2 ^ a) * j)
        (((t + (q * 2 ^ a) * j : Nat) : Int) - recordIndex (a + i)) =
          !H (recordIndex (a + i)) (t + (q * 2 ^ a) * j) := by
  obtain ⟨j,hj,hw⟩ := template_all_wrong H a q T t m hq ht hp
  refine ⟨j,hj,?_⟩
  intro i hi
  exact ⟨positive_record_site a i m _ hi (by omega), hw i hi⟩

end Ruliology.CellularAutomata.Rule30RecordFrontCube

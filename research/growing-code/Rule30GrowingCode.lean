module

public import Ruliology.CellularAutomata.Rule30DrivenRightCode
public import Ruliology.CellularAutomata.Rule30TraceEdge
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# A growing-depth right-code obstruction to fixed-center repetition

Compose the actual singleton left-edge arrival bound from TraceEdge
with the driver-free code and tail protection of DrivenRightCode.
The left edge of the two genuine time shifts differs at depth n+p;
this forces an east output discrepancy within that horizon if
the center repeats. A sufficiently long driver-free code match,
or a protected growing right-prefix match, would contradict repetition.

This is a conditional obstruction on actual singleton rows, not
a finite-strip exclusion, and not a proof of any prize problem.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GrowingCode
open Rule30Jen Rule30Prize Rule30DrivenRightCode Rule30TraceEdge
open Rule30Realization (evol)

/-- The actual right half is the driven model with the actual center
as its driver, all the way to column one. -/
theorem actual_run (n : Nat) : ∀ k i : Nat,
    run (fun t => center (n + t)) (R n) k i = cell (n + k) ((i : Int) + 1) := by
  intro k
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    cases i with
    | zero =>
      show step (center (n + k)) (run (fun t => center (n + t)) (R n) k) 0 =
        cell (n + k + 1) 1
      simp only [step]
      rw [ih 0, ih 1]
      rfl
    | succ i =>
      show step (center (n + k)) (run (fun t => center (n + t)) (R n) k) (i + 1) =
        cell (n + k + 1) (((i + 1 : Nat) : Int) + 1)
      simp only [step]
      rw [ih i, ih (i + 1), ih (i + 2)]
      show _ = rule (cell (n + k) (((i + 1 : Nat) : Int) + 1 - 1))
        (cell (n + k) (((i + 1 : Nat) : Int) + 1))
        (cell (n + k) (((i + 1 : Nat) : Int) + 1 + 1))
      rw [show ((i + 1 : Nat) : Int) + 1 - 1 = (i : Int) + 1 by omega,
        show ((i + 1 + 1 : Nat) : Int) + 1 = ((i + 1 : Nat) : Int) + 1 + 1 by omega]
      rfl

private theorem east_agree (n p d : Nat)
    (hc : ∀ t < d, center (n + p + t) = center (n + t))
    (he : ∀ u t, t < d → run u (R n) t 0 = run u (R (n + p)) t 0) :
    ∀ t < d, cell (n + p + t) 1 = cell (n + t) 1 := by
  intro t ht
  let u := fun k => center (n + k)
  let v := fun k => center (n + p + k)
  have h := run_early v u (R (n + p)) d hc t 0 (by omega)
  calc
    _ = run v (R (n + p)) t 0 := (actual_run (n + p) t 0).symm
    _ = run u (R (n + p)) t 0 := h
    _ = run u (R n) t 0 := (he u t ht).symm
    _ = _ := actual_run n t 0

/-- A driver-independent match through the true left-edge horizon forces
a center mismatch in that finite window. No assumption of periodicity
is needed for this implication. -/
theorem uniform_right_match_forces_center_mismatch (n p : Nat) (hp : 0 < p)
    (he : ∀ u t, t < n + p + 1 → run u (R n) t 0 = run u (R (n + p)) t 0) :
    ∃ t : Nat, n ≤ t ∧ t ≤ 2 * n + p ∧ center (t + p) ≠ center t := by
  apply Classical.byContradiction
  intro hn
  have hc : ∀ t < n + p + 1, center (n + p + t) = center (n + t) := by
    intro t ht
    apply Classical.byContradiction
    intro hne
    apply hn
    refine ⟨n + t, by omega, by omega, ?_⟩
    rw [show n + t + p = n + p + t by omega]
    exact hne
  obtain ⟨t, ht, ht', h0 | h1⟩ := exists_center_or_col_one_ne_within_horizon n hp
  · exact hn ⟨t, ht, ht', h0⟩
  · have h := east_agree n p (n + p + 1) hc he (t - n) (by omega)
    rw [show n + p + (t - n) = t + p by omega,
      show n + (t - n) = t by omega] at h
    exact h1 h

/-- A long match of the driver-free right codes excludes lag p throughout
the indicated fixed-center window. -/
theorem code_match_forces_center_mismatch (n p : Nat) (hp : 0 < p)
    (hcode : ∀ i < n + p + 1, code (R n) i = code (R (n + p)) i) :
    ∃ t : Nat, n ≤ t ∧ t ≤ 2 * n + p ∧ center (t + p) ≠ center t :=
  uniform_right_match_forces_center_mismatch n p hp
    (fun u t ht => output_eq_of_code u (R n) (R (n + p)) (n + p + 1) hcode t ht)

/-- Every candidate eventual period forces a difference of the two
driver-free right-half codes inside the growing left-edge horizon. -/
theorem periodic_center_forces_code_difference (T n p : Nat) (hn : T ≤ n) (hp : 0 < p)
    (hper : ∀ t, T ≤ t → center (t + p) = center t) :
    ∃ i < n + p + 1, code (R n) i ≠ code (R (n + p)) i := by
  apply Classical.byContradiction
  intro h
  have he : ∀ i < n + p + 1, code (R n) i = code (R (n + p)) i := by
    intro i hi
    apply Classical.byContradiction
    intro hne
    exact h ⟨i, hi, hne⟩
  obtain ⟨t, ht, _, hne⟩ := code_match_forces_center_mismatch n p hp he
  exact hne (hper t (by omega))

/-- A protected growing right prefix is sufficient for the same exclusion,
even though its entire remaining tail may differ. -/
theorem protected_prefix_forces_center_mismatch (n p D : Nat) (hp : 0 < p)
    (hprotect : Protected D (p + 1) n)
    (hprefix : ∀ i < n - D, R (n + p) i = R n i) :
    ∃ t : Nat, n ≤ t ∧ t ≤ 2 * n + p ∧ center (t + p) ≠ center t := by
  apply uniform_right_match_forces_center_mismatch n p hp
  intro u t ht
  exact (hprotect (R (n + p)) u hprefix t (by omega)).symm

/-- If the singleton center repeats, then for each fixed discarded
front-tail length D there is an explicit congruence class of ages on
which the growing right prefix must contain a lag-p mismatch. -/
theorem periodic_center_protected_prefix_difference (T p D : Nat) (hp : 0 < p)
    (hD : 1 ≤ D) (hper : ∀ t, T ≤ t → center (t + p) = center t) :
    ∃ Q K N : Nat, 0 < Q ∧ ∀ n, N ≤ n → Q ∣ n + K + 1 →
      ∃ i < n - D, R (n + p) i ≠ R n i := by
  obtain ⟨Q, K, N, hQ, hprotect⟩ := tail_protection D (p + 1) hD
  refine ⟨Q, K, max N T, hQ, ?_⟩
  intro n hn hmod
  have hnN : N ≤ n := (Nat.le_max_left N T).trans hn
  have hnT : T ≤ n := (Nat.le_max_right N T).trans hn
  apply Classical.byContradiction
  intro h
  have he : ∀ i < n - D, R (n + p) i = R n i := by
    intro i hi
    apply Classical.byContradiction
    intro hne
    exact h ⟨i, hi, hne⟩
  obtain ⟨t, ht, _, hne⟩ := protected_prefix_forces_center_mismatch n p D hp
    (hprotect n hnN hmod) he
  exact hne (hper t (by omega))

/-- Every positive-modulus congruence class used in the preceding theorem
contains arbitrarily late natural ages. -/
theorem congruence_class_cofinal (Q K N B : Nat) (hQ : 0 < Q) :
    ∃ n, N ≤ n ∧ B ≤ n ∧ Q ∣ n + K + 1 := by
  let m := B + N + K + 2
  let n := Q * m - (K + 1)
  have hm : m ≤ Q * m := Nat.le_mul_of_pos_left m hQ
  refine ⟨n, ?_, ?_, m, ?_⟩
  · dsimp only [n, m]
    dsimp only [m] at hm
    omega
  · dsimp only [n, m]
    dsimp only [m] at hm
    omega
  · dsimp only [n, m]
    dsimp only [m] at hm
    omega

/-- Cofinality version: not just a single finite-width obstruction. -/
theorem periodic_center_cofinal_prefix_difference (T p D : Nat) (hp : 0 < p)
    (hD : 1 ≤ D) (hper : ∀ t, T ≤ t → center (t + p) = center t) :
    ∀ B : Nat, ∃ n, B ≤ n ∧ ∃ i < n - D, R (n + p) i ≠ R n i := by
  obtain ⟨Q, K, N, hQ, hrec⟩ := periodic_center_protected_prefix_difference T p D hp hD hper
  intro B
  obtain ⟨n, hn, hb, hdiv⟩ := congruence_class_cofinal Q K N B hQ
  exact ⟨n, hb, hrec n hn hdiv⟩

/-- Dropped-support control: the genuine full-line checkerboard is fixed
by Rule 30 and has black cells arbitrarily far west. -/
def checkerboard (p : Int) : Bool := p % 2 == 1

theorem checkerboard_fixed : ∀ t p, evol checkerboard t p = checkerboard p := by
  intro t
  induction t with
  | zero => intro p; rfl
  | succ t ih =>
    intro p
    show rule (evol checkerboard t (p - 1)) (evol checkerboard t p)
      (evol checkerboard t (p + 1)) = checkerboard p
    rw [ih (p - 1), ih p, ih (p + 1)]
    by_cases h : p % 2 = 1
    · have hl : (p - 1) % 2 = 0 := by omega
      have hr : (p + 1) % 2 = 0 := by omega
      simp [checkerboard, rule, h, hl, hr]
    · have h0 : p % 2 = 0 := by omega
      have hl : (p - 1) % 2 = 1 := by omega
      have hr : (p + 1) % 2 = 1 := by omega
      simp [checkerboard, rule, h0, hl, hr]

theorem checkerboard_no_left_bound (B : Nat) :
    ∃ p : Int, p < -(B : Int) ∧ checkerboard p = true := by
  refine ⟨-((2 * B + 1 : Nat) : Int), by omega, ?_⟩
  have h : (-((2 * B + 1 : Nat) : Int)) % 2 = 1 := by omega
  simp [checkerboard, h]

end Ruliology.CellularAutomata.Rule30GrowingCode

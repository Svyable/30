module
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30Prize

/-! Seed-synchronized reconstruction. At age T use exactly the eastern cells
of the single seed. This specializes the kit's realization theorem and its
finite congruence lemma. A single out-of-cone bit forces a *finite* deadline
for the first discrepancy. The gap beyond the cone may grow with T. -/

@[expose] public section
namespace Thirty.Width
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30Realization

theorem restart (T : Nat) : ∀ t p, evol (cell T) t p = cell (T+t) p
  | 0, _ => rfl
  | t+1, p => by
    rw [evol, restart T t (p-1), restart T t p, restart T t (p+1), ← Nat.add_assoc]
    rfl

theorem seed_row (T : Nat) : conf (cell T) (fun t => center (T+t)) = cell T :=
  unique (realize _ _).1 fun t => ((realize _ _).2 t).trans (restart T t 0).symm

theorem reconstruction (T d : Nat) (w : Nat → Bool)
    (hw : ∀ i, i ≤ d → w i = center (T+i)) :
    lc (cell T) w d 0 = cell T (-(d : Int)) := by
  rw [lc_congr (cell T) (c' := fun t => center (T+t)) d 0 hw]
  have e := congrFun (seed_row T) (-(d:Int))
  simpa [conf, show ¬ (1 : Int) ≤ -(d : Int) by omega] using e

/-- An overshoot at depth d rules out even a run through offset d. -/
theorem deadline {T d : Nat} {w : Nat → Bool} (hd : T < d)
    (bit : lc (cell T) w d 0 = true) :
    ∃ i ≤ d, center (T+i) ≠ w i := by
  apply Classical.byContradiction
  intro none
  have h : ∀ i, i ≤ d → w i = center (T+i) :=
    fun i hi => Eq.symm (Classical.byContradiction fun ne => none ⟨i,hi,ne⟩)
  rw [reconstruction T d w h, cell_eq_false_of_lt _ _ (by omega)] at bit
  contradiction

def alternate (i : Nat) := decide (i%2 = 0)

/-- It suffices to obtain an overshoot at cofinally many black starts, even
if all other starts are unresolved and there is no uniform bound on d−T. -/
theorem exclude_two (h : ∀ N, ∃ T ≥ N, center T = true ∧
    ∃ d > T, lc (cell T) alternate d 0 = true) :
    ¬ ∃ S, ∀ t, S ≤ t → center (t+2) = center t := by
  rintro ⟨S,per⟩
  obtain ⟨T,ht,b,d,hd,bit⟩ := h S
  have ev (k : Nat) : center (T+2*k) = true ∧ center (T+2*k+1) = center (T+1) := by
    induction k with
    | zero => simpa using b
    | succ k ih =>
      rw [show T+2*(k+1)+1 = T+2*k+1+2 by omega, per _ (by omega),
          show T+2*(k+1) = T+2*k+2 by omega, per _ (by omega)]
      exact ih
  have first : center (T+1) = false := by
    cases e : center (T+1) with
    | false => rfl
    | true =>
      exfalso
      apply center_not_eventually_constant
      refine ⟨T,true,fun t ht' => ?_⟩
      obtain ⟨k,rfl|rfl⟩ : ∃ k, t=T+2*k ∨ t=T+2*k+1 := ⟨(t-T)/2, by omega⟩
      · exact (ev k).1
      · exact (ev k).2.trans e
  obtain ⟨i,_,bad⟩ := deadline hd bit
  apply bad
  obtain ⟨k,rfl|rfl⟩ : ∃ k, i=2*k ∨ i=2*k+1 := ⟨i/2, by omega⟩
  · simpa [alternate, show 2*k%2=0 by omega] using (ev k).1
  · rw [← Nat.add_assoc, (ev k).2, first, alternate, decide_eq_false (by omega)]

/-- The same obstruction applies to a periodic replay of an observed block
of any positive length. The origins for different lengths need not agree. -/
def replay (T p i : Nat) := center (T+i%p)

theorem problem1_of_overshoots (h : ∀ p, 0 < p → ∀ N, ∃ T ≥ N,
    ∃ d > T, lc (cell T) (replay T p) d 0 = true) : Problem1 := by
  rintro ⟨S,p,hp,per⟩
  obtain ⟨T,ht,d,hd,b⟩ := h p hp S
  obtain ⟨i,_,bad⟩ := deadline hd b
  have per' (j k : Nat) : center (T+j+p*k) = center (T+j) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, per _ (by omega), ih]
  apply bad
  have e := per' (i%p) (i/p)
  rw [Nat.add_assoc, Nat.mod_add_div] at e
  exact e

end Thirty.Width

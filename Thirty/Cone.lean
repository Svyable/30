module
public import Thirty.Scan

/-! Soundness of the checkpoint sweep, independent of the horizon and block size. -/

@[expose] public section
namespace Thirty
open Ruliology.CellularAutomata.Rule30Jen Ruliology.CellularAutomata.Rule30Prize

def Frame (t a x : Nat) : Prop :=
  ∀ j : Nat, (j ≤ 2*a ∨ a=t) → x.testBit j = cell t ((j : Int) - a)

theorem Frame.centerBit {t a x} (h : Frame t a x) : x.testBit a = center t := by
  simpa [center] using h a (by omega)

theorem whiteEast : ∀ (t : Nat) (p : Int), (t : Int) < p → cell t p = false
  | 0, p, hp => by simp [cell]; omega
  | t+1, p, hp => by
    rw [cell, whiteEast t (p-1) (by omega), whiteEast t p (by omega),
        whiteEast t (p+1) (by omega)]
    rfl

theorem Frame.clip {t a x} (h : Frame t a x) : Frame t a (x % (2 ^ (2*a+1))) := by
  intro j hj
  rw [Nat.testBit_mod_two_pow]
  by_cases hj' : j < 2*a+1
  · rw [decide_eq_true hj', Bool.true_and, h j hj]
  · rw [decide_eq_false hj', Bool.false_and, whiteEast _ _ (by omega)]

theorem Frame.grow {t x} (h : Frame t t x) : Frame (t+1) (t+1) (tick true x) := by
  intro j hj
  rw [tick, ite_eq_left rfl, Nat.or_comm x (x <<< 1)]
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_or,
    cell, rule]
  match j with
  | 0 =>
    rw [cell_eq_false_of_lt t _ (by omega), cell_eq_false_of_lt t _ (by omega),
        show ((0 : Nat) : Int) - ((t+1 : Nat) : Int) + 1 = ((0 : Nat) : Int) - t by omega,
        ← h 0 (by omega)]
    simp
  | 1 =>
    rw [cell_eq_false_of_lt t _ (by omega),
        show ((1 : Nat) : Int) - ((t+1 : Nat) : Int) = ((0 : Nat) : Int) - t by omega,
        show ((0 : Nat) : Int) - t + 1 = ((1 : Nat) : Int) - t by omega,
        ← h 0 (by omega), ← h 1 (by omega)]
    simp
  | j+2 =>
    rw [decide_eq_true (show j+2 ≥ 1 by omega), Bool.true_and,
        decide_eq_true (show j+2 ≥ 2 by omega), Bool.true_and,
        h _ (by omega), h _ (by omega), h _ (by omega)]
    rw [show j+2-2 = j by omega, show j+2-1 = j+1 by omega]
    congr 2 <;> first | omega | congr 1 <;> omega

theorem Frame.shrink {t a x} (ha : 0 < a) (le : a ≤ t) (h : Frame t a x) :
    Frame (t+1) (a-1) (tick false x) := by
  intro j hj
  simp only [tick, Bool.false_eq_true, ite_false, Nat.testBit_xor,
    Nat.testBit_shiftRight, Nat.testBit_or, cell, rule]
  rw [h _ (by omega), h _ (by omega), h _ (by omega)]
  congr 2 <;> first | omega | congr 1 <;> omega

theorem push_zero (a x b) : (pushBit a x b).testBit 0 = x.testBit a := by
  simp [pushBit]

theorem push_next (a x b i) : (pushBit a x b).testBit (i+1) = b.testBit i := by
  rw [pushBit, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
  rw [show (1:Nat) = 2^0 by rfl, Nat.testBit_two_pow]
  simp

theorem scan_succ (g n a x b) :
    scan g (n+1) a x b = scan g n (radius g a 1) (tick g x) (pushBit a x b) := by
  rw [scan, Nat.ble_eq_true_of_le (Nat.zero_le _), Nat.ble_eq_true_of_le (Nat.zero_le _)]
  rfl

theorem scan_spec (g : Bool) (n t a x b : Nat) (h : Frame t a x)
    (hr : if g then a = t else n ≤ a ∧ a ≤ t) :
    Frame (t+n) (radius g a n) (scan g n a x b).1 ∧
    (∀ i, i < n → (scan g n a x b).2.testBit (n-1-i) = center (t+i)) ∧
    (∀ i, (scan g n a x b).2.testBit (n+i) = b.testBit i) := by
  induction n generalizing t a x b with
  | zero =>
    simpa [scan, radius] using h.clip
  | succ n ih =>
    have hs : Frame (t+1) (radius g a 1) (tick g x) := by
      cases g <;> simp [radius] at hr ⊢
      · exact h.shrink (by omega) hr.2
      · subst a; exact h.grow
    obtain ⟨hh, hw, hb⟩ := ih (t+1) _ _ (pushBit a x b) hs (by
      cases g <;> simp [radius] at hr ⊢ <;> omega)
    rw [scan_succ, show t+(n+1) = t+1+n by omega,
        show radius g a (n+1) = radius g (radius g a 1) n by
          cases g <;> simp [radius] <;> omega]
    refine ⟨hh, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        have hb0 := hb 0
        rw [push_zero, h.centerBit] at hb0
        simpa using hb0
      | succ i =>
        rw [show n+1-1-(i+1) = n-1-i by omega, hw i (by omega),
            show t+1+i = t+(i+1) by omega]
    · intro i
      rw [show n+1+i = n+(i+1) by omega, hb (i+1), push_next]

def Prefix (s N t a x : Nat) : Prop :=
  Frame t a x ∧ ∀ i, i < t → s.testBit (N-1-i) = center i

theorem beginSweep (s N) : Prefix s N 0 0 1 := by
  refine ⟨?_, by simp⟩
  intro j hj
  rw [show (1 : Nat) = 2^0 by rfl, Nat.testBit_two_pow]
  simp [cell, eq_comm]

theorem extend {s N t a x} (h : Prefix s N t a x) (g : Bool) (n y : Nat)
    (hr : if g then a = t else n ≤ a ∧ a ≤ t) (hs : t+n ≤ N)
    (hc : scan g n a x 0 = (y, slice s (N-(t+n)) n)) :
    Prefix s N (t+n) (radius g a n) y := by
  obtain ⟨hh, hw, _⟩ := scan_spec g n t a x 0 h.1 hr
  rw [hc] at hh hw
  refine ⟨hh, ?_⟩
  intro i hi
  by_cases he : i < t
  · exact h.2 i he
  · have hw' : (slice s (N-(t+n)) n).testBit (n-1-(i-t)) = center (t+(i-t)) :=
      hw (i-t) (by omega)
    rw [slice, Nat.testBit_mod_two_pow, decide_eq_true (show n-1-(i-t) < n by omega),
        Bool.true_and, Nat.testBit_shiftRight, show N-(t+n)+(n-1-(i-t)) = N-1-i by omega,
        show t+(i-t) = i by omega] at hw'
    exact hw'

end Thirty

module

public import Ruliology.CellularAutomata.Rule30StripCertificates

/-!
# A seven-output forbidden eastern motif under alternating centre ticks

This is an over-approximate strip certificate in the sense of the Rule30PrizeKit
(pinned revision 7d3db02c24801be01b618a0d6514f565cda2dee4).
At each white centre tick we observe the first eastern cell, then advance
through centre values false, true, allowing both unknown far-right bits.
Neither a numerical simulation nor a hypothesis about frequencies is used
to exclude the motif. Its cofinal recurrence in the actual seed is open.
-/

@[expose] public section

namespace Thirty.WhiteMotif

open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30StripCertificates

/-- The state filter for the bit adjacent to the centre. States are numbers
less than 32 (or less than 16 in the four-cell negative control). -/
def outputMask (b : Bool) : Nat := if b then 0xaaaaaaaa else 0x55555555

/-- Filter the observation and advance over a white tick and a black tick. -/
def advanceMask (K : Nat) (b : Bool) (S : Nat) : Nat :=
  applyWord K [false, true] (S &&& outputMask b)

/-- All successor states after observing the given white-tick word. -/
def reachable (K : Nat) : List Bool → Nat → Nat
  | [], S => S
  | b :: w, S => reachable K w (advanceMask K b S)

/-- The concrete word is impossible with five eastern cells. -/
def motif : List Bool := [false, true, false, false, true, false, true]

theorem mask_spec : ∀ (b : Bool) (r : Fin 32),
    (outputMask b).testBit r.val = (r.val.testBit 0 == b) := by
  decide +kernel

theorem motif_five : reachable 5 motif (fullSet 5) = 0 := by decide +kernel

/-- A shallower relaxed strip does not exclude this motif. This is not
a witness to feasibility in a full Rule 30 history. -/
theorem motif_four : reachable 4 motif (fullSet 4) = 0x5515 := by decide +kernel

/-- Actual adjacent eastern observations, at successive white tick offsets. -/
def Hits (t : Nat) (w : List Bool) : Prop :=
  ∀ k, k < w.length → cell (t + 2*k) 1 = w.getD k false

/-- The required centre driver over the two-tick observations. -/
def Alternates (t : Nat) (w : List Bool) : Prop :=
  ∀ k, k < w.length → center (t + 2*k) = false ∧ center (t + 2*k + 1) = true

private theorem advance_sound {t r S : Nat} {b : Bool}
    (he : Enc 5 t 0 r) (hS : S.testBit r = true)
    (obs : cell t 1 = b) (white : center t = false) (black : center (t+1) = true) :
    ∃ r', Enc 5 (t+2) 0 r' ∧ (advanceMask 5 b S).testBit r' = true := by
  have hb : r.testBit 0 = b := (he.2 0 (by decide)).trans (by simpa using obs)
  have hf : (S &&& outputMask b).testBit r = true := by
    have hm := mask_spec b (⟨r, he.1⟩ : Fin 32)
    change (outputMask b).testBit r = (r.testBit 0 == b) at hm
    rw [Nat.testBit_and, hS, hm, hb]
    simp
  have driver (s : Nat) (hs : s < ([false, true] : List Bool).length) :
      cell (t+s) 0 = ([false, true] : List Bool).getD s false := by
    change s < 2 at hs
    have h : s = 0 ∨ s = 1 := by omega
    rcases h with rfl|rfl
    · simpa [center] using white
    · simpa [center] using black
  exact enc_applyWord [false, true] t r (S &&& outputMask b) he hf driver

/-- Actual strip evolution is contained in the finite reachable set. -/
theorem reachable_sound (w : List Bool) (t r S : Nat)
    (he : Enc 5 t 0 r) (hm : S.testBit r = true)
    (ha : Alternates t w) (ho : Hits t w) :
    ∃ r', Enc 5 (t+2*w.length) 0 r' ∧ (reachable 5 w S).testBit r' = true := by
  induction w generalizing t r S with
  | nil => exact ⟨r, by simpa using he, hm⟩
  | cons b w ih =>
    have h0 := ha 0 (by simp)
    have o0 : cell t 1 = b := by simpa using ho 0 (by simp)
    obtain ⟨r1, e1, m1⟩ := advance_sound he hm o0
      (by simpa using h0.1) (by simpa using h0.2)
    have a1 : Alternates (t+2) w := by
      intro k hk
      have h := ha (k+1) (by simp; omega)
      rw [show t+2*(k+1) = t+2+2*k by omega] at h
      exact h
    have o1 : Hits (t+2) w := by
      intro k hk
      have h := ho (k+1) (by simp; omega)
      rw [show t+2*(k+1) = t+2+2*k by omega] at h
      simpa using h
    obtain ⟨r2, e2, m2⟩ := ih (t+2) r1 (advanceMask 5 b S) e1 m1 a1 o1
    refine ⟨r2, ?_, m2⟩
    rw [show t+2*(b::w).length = t+2+2*w.length by simp; omega]
    exact e2

/-- The motif is incompatible with the alternating centre on the local window. -/
theorem excludes_alternating_window (t : Nat) (h : Alternates t motif) :
    ¬ Hits t motif := by
  intro ho
  have he := enc_encRow 5 t 0
  have hm : (fullSet 5).testBit (encRow t 0 5) = true := by
    rw [fullSet, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true he.1
  obtain ⟨r', _, h'⟩ := reachable_sound motif t _ _ he hm h ho
  rw [motif_five, Nat.zero_testBit] at h'
  contradiction

/-- A cofinal stream of this motif at actual white starts would exclude
period two. This theorem does not establish that recurrence. -/
theorem excludes_eventual_two_of_cofinal
    (h : ∀ N, ∃ t ≥ N, center t = false ∧ Hits t motif) :
    ¬ ∃ S, ∀ t, S ≤ t → center (t+2) = center t := by
  rintro ⟨S, per⟩
  obtain ⟨T, ht, white, hits⟩ := h S
  have ev (k : Nat) : center (T+2*k) = false ∧
      center (T+2*k+1) = center (T+1) := by
    induction k with
    | zero => simpa using white
    | succ k ih =>
      rw [show T+2*(k+1)+1 = T+2*k+1+2 by omega, per _ (by omega),
          show T+2*(k+1) = T+2*k+2 by omega, per _ (by omega)]
      exact ih
  have black : center (T+1) = true := by
    cases e : center (T+1) with
    | true => rfl
    | false =>
      exfalso
      apply center_not_eventually_constant
      refine ⟨T, false, fun t ht' => ?_⟩
      obtain ⟨k,rfl|rfl⟩ : ∃ k, t=T+2*k ∨ t=T+2*k+1 :=
        ⟨(t-T)/2, by omega⟩
      · exact (ev k).1
      · exact (ev k).2.trans e
  exact excludes_alternating_window T (fun k _ => ⟨(ev k).1, (ev k).2.trans black⟩) hits

end Thirty.WhiteMotif

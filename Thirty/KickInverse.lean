module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# The left-only triangular kick inverse under an alternating centre

Uses the PrizeKit's native `cell_left` and the exact seed support. Unlike
Thirty.Inverse.last, the centre is fixed here; the input that is varied
is the sequence of eastern observations at white centre ticks.
A finite successful prefix is not an infinite alternating witness.
-/

@[expose] public section

namespace Thirty.KickInverse

open Ruliology.CellularAutomata Rule30Jen Rule30Prize

/-- The pair of reconstructed columns at depths m and m+1 west of centre. -/
def columns (c u : Nat → Bool) : Nat → ((Nat → Bool) × (Nat → Bool))
  | 0 => (c, u)
  | m+1 =>
    let p := columns c u m
    (p.2, fun t => xor (p.2 (t+1)) (p.2 t || p.1 t))

private theorem cancel (a b c : Bool) : xor (xor a c) (xor b c) = xor a b := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem collapse {a b c d : Bool} (h : xor a b = xor c d) (eq : c = d) : a = b := by
  subst d
  cases a <;> cases b <;> cases c <;> simp_all

private theorem xor_not_not (a b : Bool) : xor (!a) (!b) = xor a b := by
  cases a <;> cases b <;> rfl

/-- With fixed centre input, changing the last second-column argument flips
the last reconstructed bit, regardless of the common earlier prefix. -/
theorem last (c u v : Nat → Bool) (m t : Nat)
    (h : ∀ i < t+m, u i = v i) :
    (columns c u m).1 t = (columns c v m).1 t ∧
    xor ((columns c u m).2 t) ((columns c v m).2 t) = xor (u (t+m)) (v (t+m)) := by
  induction m generalizing t with
  | zero =>
    change c t = c t ∧ xor (u t) (v t) = xor (u (t+0)) (v (t+0))
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    obtain ⟨a, b⟩ := ih t (fun i hi => h i (by omega))
    have e := collapse b (h (t+m) (by omega))
    change (columns c u m).2 t = (columns c v m).2 t ∧
      xor (xor ((columns c u m).2 (t+1)) ((columns c u m).2 t || (columns c u m).1 t))
        (xor ((columns c v m).2 (t+1)) ((columns c v m).2 t || (columns c v m).1 t)) =
          xor (u (t+(m+1))) (v (t+(m+1)))
    refine ⟨e, ?_⟩
    rw [a, e, cancel, show t+(m+1) = t+1+m by omega]
    exact (ih (t+1) (fun i hi => h i (by omega))).2

def stripe (t : Nat) : Bool := decide (t%2 = 1)

/-- Site -1 under alternation: not the kick on white ticks, black otherwise. -/
def first (s : Nat → Bool) (t : Nat) : Bool :=
  if t%2 = 0 then !s (t/2) else true

/-- Odd-depth initial bit at depth 2n+1. -/
def oddWest (s : Nat → Bool) (n : Nat) : Bool :=
  (columns stripe (first s) (2*n)).2 0

/-- Kick n first enters the odd west-depth 2n+1 with Boolean derivative one. -/
theorem kick_last (s v : Nat → Bool) (n : Nat) (h : ∀ i < n, s i = v i) :
    xor (oddWest s n) (oddWest v n) = xor (s n) (v n) := by
  have hp : ∀ i < 0+2*n, first s i = first v i := by
    intro i hi
    unfold first
    by_cases e : i%2 = 0
    · rw [ite_eq_left e, ite_eq_left e, h (i/2) (by omega)]
    · simp only [ite_eq_right e]
  have e := (last stripe (first s) (first v) (2*n) 0 hp).2
  change xor (oddWest s n) (oddWest v n) =
    xor (first s (0+2*n)) (first v (0+2*n)) at e
  rw [Nat.zero_add, first, first, ite_eq_left (show 2*n%2 = 0 by omega),
    ite_eq_left (show 2*n%2 = 0 by omega), show 2*n/2 = n by omega, xor_not_not] at e
  exact e

/-- Given the earlier kicks, probe with a zero next kick. The required
odd-depth bit determines the actual next kick by one XOR. -/
theorem forced_next (s v : Nat → Bool) (n : Nat) (h : ∀ i < n, s i = v i)
    (hv : v n = false) (b : Bool) (hb : oddWest s n = b) :
    s n = xor b (oddWest v n) := by
  have e := kick_last s v n h
  rw [hv, hb] at e
  have z : xor (s n) false = s n := by cases s n <;> rfl
  rw [z] at e
  exact e.symm

/-- All the odd initial west bits uniquely determine the kick sequence.
This is uniqueness, not a claim that the candidate is an eastern trajectory. -/
theorem oddWest_injective : Function.Injective oddWest := by
  intro s v h
  have pref : ∀ n i, i < n → s i = v i := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      by_cases hn : i < n
      · exact ih i hn
      · have eq : i = n := by omega
        subst i
        have e := kick_last s v n ih
        rw [congrFun h n] at e
        exact collapse e.symm rfl
  funext n
  exact pref (n+1) n (by omega)

/-- The native seed is assumed to have a white-start alternating centre. -/
def Alternates (T : Nat) : Prop :=
  ∀ k, cell (T+2*k) 0 = false ∧ cell (T+2*k+1) 0 = true

def kick (T k : Nat) : Bool := cell (T+2*k) 1

private theorem actual_stripe {T : Nat} (h : Alternates T) (t : Nat) :
    stripe t = cell (T+t) 0 := by
  obtain ⟨k,rfl|rfl⟩ : ∃ k, t = 2*k ∨ t = 2*k+1 := ⟨t/2,by omega⟩
  · rw [stripe, decide_eq_false (by omega)]
    exact (h k).1.symm
  · rw [stripe, decide_eq_true (by omega), ← Nat.add_assoc]
    exact (h k).2.symm

private theorem actual_first {T : Nat} (h : Alternates T) (t : Nat) :
    first (kick T) t = cell (T+t) (-1) := by
  have e := cell_left (T+t) 0
  rw [show T+t+1 = T+(t+1) by omega, ← actual_stripe h (t+1), ← actual_stripe h t] at e
  change cell (T+t) (-1) = xor (stripe (t+1)) (stripe t || cell (T+t) 1) at e
  obtain ⟨k,rfl|rfl⟩ : ∃ k, t = 2*k ∨ t = 2*k+1 := ⟨t/2,by omega⟩
  · rw [first, ite_eq_left (show 2*k%2 = 0 by omega), show 2*k/2 = k by omega, e]
    rw [stripe, decide_eq_true (show (2*k+1)%2 = 1 by omega),
      stripe, decide_eq_false (show 2*k%2 ≠ 1 by omega)]
    change !kick T k = xor true (false || kick T k)
    cases kick T k <;> rfl
  · rw [first, ite_eq_right (show (2*k+1)%2 ≠ 0 by omega), e]
    rw [stripe, decide_eq_false (show (2*k+1+1)%2 ≠ 1 by omega),
      stripe, decide_eq_true (show (2*k+1)%2 = 1 by omega)]
    rfl

/-- Actual seed transport of the reconstructed two-column pair. -/
theorem actual_columns {T : Nat} (h : Alternates T) (m t : Nat) :
    (columns stripe (first (kick T)) m).1 t = cell (T+t) (-(m:Int)) ∧
    (columns stripe (first (kick T)) m).2 t = cell (T+t) (-((m+1:Nat):Int)) := by
  induction m generalizing t with
  | zero => exact ⟨actual_stripe h t, actual_first h t⟩
  | succ m ih =>
    change (columns stripe (first (kick T)) m).2 t = cell (T+t) (-((m+1:Nat):Int)) ∧
      xor ((columns stripe (first (kick T)) m).2 (t+1))
        ((columns stripe (first (kick T)) m).2 t ||
          (columns stripe (first (kick T)) m).1 t) =
        cell (T+t) (-((m+1+1:Nat):Int))
    refine ⟨(ih t).2, ?_⟩
    rw [(ih (t+1)).2, (ih t).2, (ih t).1]
    have e := cell_left (T+t) (-((m+1:Nat):Int))
    rw [show -((m+1:Nat):Int)-1 = -((m+1+1:Nat):Int) by omega,
      show -((m+1:Nat):Int)+1 = -(m:Int) by omega,
      show T+t+1 = T+(t+1) by omega] at e
    exact e.symm

/-- The observable west initial row at odd depths fixes every kick. -/
theorem actual_oddWest {T : Nat} (h : Alternates T) (n : Nat) :
    oddWest (kick T) n = cell T (-((2*n+1:Nat):Int)) := by
  exact (actual_columns h (2*n) 0).2

/-- The next kick beyond the seed support is forced by a zero initial bit. -/
theorem beyond_support {T : Nat} (h : Alternates T) (n : Nat) (hd : T < 2*n+1) :
    oddWest (kick T) n = false := by
  rw [actual_oddWest h n]
  exact cell_eq_false_of_lt _ _ (by omega)

/-- The initial bit on the left edge is black, including odd edge depths. -/
theorem at_edge {T : Nat} (h : Alternates T) (n : Nat) (hd : T = 2*n+1) :
    oddWest (kick T) n = true := by
  rw [actual_oddWest h n, ← hd]
  exact cell_left_edge T

/-- Same first odd-depth bit does not certify the second: a one-kick mutation.
Both candidates here are abstract left-inverse inputs, not claimed histories. -/
theorem finite_prefix_control :
    oddWest (fun _ => false) 0 = oddWest (fun k => decide (k = 1)) 0 ∧
    oddWest (fun _ => false) 1 ≠ oddWest (fun k => decide (k = 1)) 1 := by
  decide +kernel

end Thirty.KickInverse

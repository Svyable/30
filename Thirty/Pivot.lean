module
public import Thirty.EdgeBias
public import Thirty.Radix
public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Cancelling a fixed lag by pairing opposite western inputs

At depth d, the single seed supplies opposite bits at site −d at ages
d+5 and d+6. The two resulting outputs are exactly the successive ages
2d+5, 2d+6. A class of selected inputs suffices to recover the signed
correlation of the tail. The asymptotic estimate on this class is open.
-/

@[expose] public section
namespace Thirty.Pivot
open Ruliology.CellularAutomata Rule30Jen Rule30SourceEnergy Rule30Prize
open Rule30Realization (evol)
open Rule30Diagonals (D D_step D_zero D_one)
open EdgeBias (sign context)

/-- Parity of the first j OR gates met on the diagonal from site −d. -/
def gates (d t : Nat) : Nat → Bool
  | 0 => false
  | j+1 => xor (gates d t j)
      (cell (t+j) ((j:Int)+1-d) || cell (t+j) ((j:Int)+2-d))

theorem transport (d t : Nat) :
    center (t+d) = xor (cell t (-(d:Int))) (gates d t d) := by
  have line (j : Nat) : cell (t+j) ((j:Int)-d) =
      xor (cell t (-(d:Int))) (gates d t j) := by
    induction j with
    | zero => simp [gates]
    | succ j ih =>
      rw [← Nat.add_assoc,cell,rule,gates,Int.natCast_succ,
        show (j:Int)+1-d-1 = j-d by omega, show (j:Int)+1-d+1 = j+2-d by omega,ih]
      exact (show ∀ a b c : Bool, xor (xor a b) c = xor a (xor b c) by decide) _ _ _
  simpa [center] using line d

/-- The single class selector uses the earlier reading and the gate parity.
Both are fixed by the row without the pivot. -/
def selector (h d t : Nat) : Bool :=
  xor (center (t+(d-h))) (gates d t d)

theorem local_selector {h d s t : Nat} (hh : 0 < h) (hd : h ≤ d)
    (eq : context d s = context d t) : selector h d s = selector h d t := by
  have prev := EdgeBias.same_past eq (d-h) (by omega)
  have e := EdgeBias.same_tip_iff eq
  rw [transport,transport] at e
  have gate : gates d s d = gates d t d := by
    exact (show ∀ a b u v : Bool, (xor a u = xor b v ↔ a = b) → u = v by decide) _ _ _ _ e
  rw [selector,selector,prev,gate]

/-- Reset the pivot and everything outside the open horizontal context. -/
def crop (d t : Nat) (x : Int) : Bool :=
  if 1-(d:Int) ≤ x ∧ x ≤ d then cell t x else false

/-- To compute the selector, a separate Rule 30 run from the cropped row
needs no information about the two original centre readings. -/
theorem from_crop {h d : Nat} (hh : 0 < h) (hd : h ≤ d) (t : Nat) :
    selector h d t = xor (evol (crop d t) (d-h) 0) (evol (crop d t) d 0) := by
  have inner (j : Nat) (x : Int) (lo : 1-(d:Int)+j ≤ x) (hi : x+j ≤ d) :
      evol (crop d t) j x = cell (t+j) x := by
    induction j generalizing x with
    | zero => rw [evol,crop,ite_eq_left (by omega),Nat.add_zero]
    | succ j ih =>
      rw [evol,← Nat.add_assoc,cell,ih (x-1) (by omega) (by omega),
        ih x (by omega) (by omega),ih (x+1) (by omega) (by omega)]
  have diag (j : Nat) (hj : j ≤ d) :
      evol (crop d t) j ((j:Int)-d) = gates d t j := by
    induction j with
    | zero => rw [evol,crop,ite_eq_right (by omega),gates]
    | succ j ih =>
      rw [evol,rule,gates,Int.natCast_succ, show (j:Int)+1-d-1 = j-d by omega,
        show (j:Int)+1-d+1 = j+2-d by omega,ih (by omega),
        inner j (j+1-d) (by omega) (by omega),inner j (j+2-d) (by omega) (by omega)]
  have last := diag d (by omega)
  rw [Int.sub_self] at last
  rw [selector,last,inner (d-h) 0 (by omega) (by omega)]
  rfl

private theorem inv (j : Nat) : D 2 (j+5) = false ∧ D 4 (j+5) = true ∧
      D 5 (j+5) = D 3 (j+5) ∧ D 6 (j+5) = D 3 (j+5) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show j+1+5 = j+5+1 by omega, D_step 0, D_step 2, D_step 3, D_step 4,
        D_step 1 (j+5), D_zero, D_one (j+4), ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
      cases D 3 (j+5) <;> decide

/-- A joint induction for the five/six flip of PrizeKit's
`Rule30TraceEdge.cell_neg_flip_five_six` using only Rule30Diagonals. -/
theorem flip (d : Nat) : cell (d+6) (-(d:Int)) = !cell (d+5) (-(d:Int)) := by
  have e : D 6 (d+6) = !D 5 (d+5) := by
    rw [D_step 4 (d+5), (inv d).2.1, (inv d).2.2.1, (inv d).2.2.2]
    cases D 3 (d+5) <;> decide
  unfold D at e
  rwa [show ((6:Nat):Int) - ((d+6:Nat):Int) = -(d:Int) by omega,
    show ((5:Nat):Int) - ((d+5:Nat):Int) = -(d:Int) by omega] at e

/-- Count only rows with selector false, giving white pivots weight +1
and black pivots weight −1. -/
def takeSign (h d t : Nat) : Int :=
  if selector h d t then 0 else sign (cell t (-(d:Int)))

def pair (h d : Nat) := takeSign h d (d+5) + takeSign h d (d+6)

def excess (h m : Nat) := rsum m fun i => pair h (h+i)

private theorem one {h d : Nat} (hd : h ≤ d) (t : Nat) :
    z (t+(d-h)) * z (t+(d-h)+h) =
      2 * takeSign h d t - sign (cell t (-(d:Int))) := by
  unfold z takeSign selector sign
  rw [show t+(d-h)+h=t+d by omega,transport d t]
  cases center (t+(d-h)) <;> cases cell t (-(d:Int)) <;> cases gates d t d <;> decide

theorem pair_score {h d : Nat} (hd : h ≤ d) :
    z (2*d+5-h)*z (2*d+5-h+h) + z (2*d+6-h)*z (2*d+6-h+h) = 2*pair h d := by
  rw [show 2*d+5-h = d+5+(d-h) by omega,show 2*d+6-h = d+6+(d-h) by omega,
    one hd,one hd,flip,pair]
  have : sign (!cell (d+5) (-(d:Int))) = -sign (cell (d+5) (-(d:Int))) := by
    cases cell (d+5) (-(d:Int)) <;> decide
  omega

theorem identity (h m : Nat) : Radix.corr (2*h+5+2*m) h =
    Radix.corr (2*h+5) h + 2*excess h m := by
  induction m with
  | zero => simp [excess]
  | succ m ih =>
    unfold Radix.corr excess at *
    rw [show 2*h+5+2*(m+1)-h = 2*h+5+2*m-h+1+1 by omega,
      rsum_succ,rsum_succ,ih,rsum_succ]
    have step := pair_score (h:=h) (d:=h+m) (by omega)
    rw [show 2*(h+m)+5-h = 2*h+5+2*m-h by omega,
      show 2*(h+m)+6-h = 2*h+5+2*m-h+1 by omega] at step
    omega

private theorem init (h : Nat) : (Radix.corr (2*h+5) h).natAbs ≤ h+5 := by
  unfold Radix.corr
  have := rsum_abs_le (2*h+5-h) (f:=fun t => z t*z (t+h)) (by
    intro t; unfold z; cases center t <;> cases center (t+h) <;> decide)
  omega

theorem remainder {n h : Nat} (hn : 2*h+5 ≤ n) :
    (Radix.corr n h - 2*excess h ((n-(2*h+5))/2)).natAbs ≤ h+6 := by
  let m := (n-(2*h+5))/2
  have e := identity h m
  have := init h
  change (Radix.corr n h - 2*excess h m).natAbs ≤ h+6
  rcases (show n = 2*h+5+2*m ∨ n = 2*h+5+2*m+1 by dsimp [m]; omega) with p|p
  · rw [p]; omega
  · have next : Radix.corr n h = Radix.corr (2*h+5+2*m) h +
        z (2*h+5+2*m-h)*z (2*h+5+2*m-h+h) := by
      unfold Radix.corr
      rw [show n-h = 2*h+5+2*m-h+1 by omega,rsum_succ]
    have unit (a b : Nat) : (z a*z b).natAbs = 1 := by
      unfold z; cases center a <;> cases center b <;> decide
    have := unit (2*h+5+2*m-h) (2*h+5+2*m-h+h)
    omega

theorem bound {n h : Nat} (hn : 2*h+5 ≤ n) :
    (Radix.corr n h).natAbs ≤ 2*(excess h ((n-(2*h+5))/2)).natAbs + h+6 := by
  have := remainder hn
  omega

/-- Only a single signed count per lag is needed. This condition is open. -/
def Small (h : Nat) : Prop :=
  ∀ a : Nat, 0 < a → ∃ M : Nat, ∀ m ≥ M, a*(excess h m).natAbs ≤ m

theorem vanishes (h : Nat) (hh : 0<h) (hyp : Small h) :
    ∀ a : Nat, 0 < a → ∃ L : Nat, ∀ n ≥ L, (a:Int)*(Radix.corr n h).natAbs ≤ n := by
  intro a ha
  obtain ⟨M,H⟩ := hyp (2*a) (by omega)
  refine ⟨2*h+5+2*M+2*(a*(h+6)), fun n hn => ?_⟩
  let m := (n-(2*h+5))/2
  have e := H m (by dsimp [m]; omega)
  have cap : (Radix.corr n h).natAbs ≤ 2*(excess h m).natAbs + (h+6) := by
    have := bound (n:=n) (h:=h) (by omega)
    dsimp [m]; omega
  have mul := Nat.mul_le_mul_left a cap
  rw [Nat.mul_add,← Nat.mul_assoc, Nat.mul_comm a 2] at mul
  rw [← Int.natCast_mul]
  dsimp [m] at *
  omega

theorem converse (h : Nat)
    (hyp : ∀ a : Nat, 0 < a → ∃ L : Nat, ∀ n ≥ L, (a:Int)*(Radix.corr n h).natAbs ≤ n) :
    Small h := by
  intro a ha
  obtain ⟨L,H⟩ := hyp (2*a) (by omega)
  refine ⟨L+(2*a+1)*(h+5)+h+5, fun m hm => ?_⟩
  have lim := H (2*h+5+2*m) (by omega)
  rw [← Int.natCast_mul] at lim
  have step : 2*(excess h m).natAbs ≤ (Radix.corr (2*h+5+2*m) h).natAbs + (h+5) := by
    have := identity h m
    have := init h
    omega
  have mul := Nat.mul_le_mul_left (2*a) step
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_right_comm 2 a 2, show (2*2)*a=4*a by rfl, Nat.mul_assoc 4 a] at mul
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

/-- Discard the negative part of the signed score. The bound is
independent of how close the negative values are to −m. -/
def Upper (h : Nat) : Prop :=
  ∀ a : Nat, 0 < a → ∃ M : Nat, ∀ m ≥ M, (a:Int)*excess h m ≤ m

theorem signed_bound {n h : Nat} (hn : 2*h+5 ≤ n) :
    Radix.corr n h ≤ 2*excess h ((n-(2*h+5))/2) + h+6 := by
  have := remainder hn
  omega

theorem upper_iff (h : Nat) :
    Upper h ↔ ∀ a : Nat, 0 < a → ∃ L : Nat, ∀ n ≥ L, (a:Int)*Radix.corr n h ≤ n := by
  constructor
  · intro hyp a ha
    obtain ⟨M,H⟩ := hyp (2*a) (by omega)
    refine ⟨2*h+5+2*M+2*(a*(h+6)), fun n hn => ?_⟩
    let m := (n-(2*h+5))/2
    have e := H m (by dsimp [m]; omega)
    have cap : Radix.corr n h ≤ 2*excess h m + (↑(h+6:Nat):Int) := by
      have := signed_bound (n:=n) (h:=h) (by omega)
      dsimp [m]; omega
    have mul := Int.mul_le_mul_of_nonneg_left cap (show 0 ≤ (a:Int) by omega)
    rw [Int.mul_add,← Int.mul_assoc, Int.mul_comm (a:Int) 2,← Int.natCast_mul] at mul
    rw [Int.natCast_mul, show ((2:Nat):Int)=2 by rfl] at e
    have : m ≤ n / 2 := by dsimp [m]; omega
    omega
  · intro hyp a ha
    obtain ⟨L,H⟩ := hyp (2*a) (by omega)
    refine ⟨L+(2*a+1)*(h+5)+h+5, fun m hm => ?_⟩
    have lim := H (2*h+5+2*m) (by omega)
    have step : 2*excess h m ≤ Radix.corr (2*h+5+2*m) h + (↑(h+5:Nat):Int) := by
      have := identity h m
      have := init h
      omega
    have mul := Int.mul_le_mul_of_nonneg_left step (show 0 ≤ ((2*a:Nat):Int) by omega)
    rw [Int.mul_add,← Int.natCast_mul, Int.natCast_mul (n:=2) (m:=a),show ((2:Nat):Int)=2 by rfl,
      ← Int.mul_assoc, Int.mul_right_comm 2 (a:Int) 2,
      show (2:Int)*2=4 by decide, Int.mul_assoc 4] at mul
    rw [Int.natCast_mul, show ((2:Nat):Int)=2 by rfl] at lim
    rw [Nat.add_mul,Nat.one_mul] at hm
    omega

/-- The last pivot of a pair and the first of the next are equal. -/
theorem across (d : Nat) : cell (d+6) (-(d:Int)) = cell (d+1+5) (-((d+1:Nat):Int)) := by
  have e : D 6 (d+1+5) = D 5 (d+1+5) :=
    (inv (d+1)).2.2.2.trans (inv (d+1)).2.2.1.symm
  unfold D at e
  rwa [show ((6:Nat):Int) - ((d+1+5:Nat):Int) = -(d:Int) by omega,
    show ((5:Nat):Int) - ((d+1+5:Nat):Int) = -((d+1:Nat):Int) by omega] at e

/-- Either of these two departures breaks constancy of the lag comparison. -/
def Defect (h d : Nat) : Prop :=
  selector h d (d+5) = selector h d (d+6) ∨
    selector h d (d+6) ≠ selector h (d+1) (d+1+5)

def changeAt (h t : Nat) := xor (center (t-h)) (center t)

private theorem change_eq {h d : Nat} (hd : h ≤ d) (u : Nat) :
    changeAt h (2*d+u) = xor (cell (d+u) (-(d:Int))) (selector h d (d+u)) := by
  rw [changeAt, selector, show 2*d+u-h=d+u+(d-h) by omega,
    show 2*d+u=d+u+d by omega, transport d (d+u)]
  exact (show ∀ a b c : Bool, xor a (xor b c) = xor b (xor a c) by decide) _ _ _

theorem defect_iff {h d : Nat} (hd : h ≤ d) :
    Defect h d ↔ changeAt h (2*d+5) ≠ changeAt h (2*d+6) ∨
      changeAt h (2*d+6) ≠ changeAt h (2*d+7) := by
  rw [Defect, show 2*d+7 = 2*(d+1)+5 by omega,change_eq hd,change_eq hd,
    change_eq (show h ≤ d+1 by omega), ← across, flip]
  exact (show ∀ a b c x : Bool, a=b ∨ b≠c ↔
    xor x a ≠ xor (!x) b ∨ xor (!x) b ≠ xor (!x) c by decide) _ _ _ _

/-- No defects on a finite range force a period twice the tested lag
on the corresponding interval of the trace. -/
theorem locked {h lo hi : Nat} (hlo : h ≤ lo)
    (ok : ∀ d : Nat, lo ≤ d → d ≤ hi → ¬ Defect h d)
    {t : Nat} (start : 2*lo+5 ≤ t+h) (stop : t+2*h ≤ 2*hi+7) :
    center (t+2*h) = center t := by
  have next (s : Nat) (hs : 2*lo+5 ≤ s) (he : s < 2*hi+7) :
      changeAt h s = changeAt h (s+1) := by
    let d := (s-5)/2
    have low : lo ≤ d := by dsimp [d]; omega
    have high : d ≤ hi := by dsimp [d]; omega
    have nodef := mt (defect_iff (Nat.le_trans hlo low)).mpr (ok d low high)
    rcases (show s = 2*d+5 ∨ s = 2*d+6 by dsimp [d]; omega) with p|p
    · rw [p]; exact Classical.byContradiction fun ne => nodef (Or.inl ne)
    · rw [p]; exact Classical.byContradiction fun ne => nodef (Or.inr ne)
  have extend (r : Nat) (hr : r ≤ h) : changeAt h (t+h) = changeAt h (t+h+r) := by
    induction r with
    | zero => rfl
    | succ r ih => exact (ih (by omega)).trans (next (t+h+r) (by omega) (by omega))
  have eq := extend h (by omega)
  rw [changeAt,changeAt,Nat.add_sub_cancel,Nat.add_sub_cancel,
    show t+h+h=t+2*h by omega] at eq
  exact (show ∀ a b c : Bool, xor a b = xor b c → c = a by decide) _ _ _ eq

theorem problem1_iff : Problem1 ↔
    ∀ h : Nat, 0 < h → ∀ D : Nat, ∃ d : Nat, D ≤ d ∧ h ≤ d ∧ Defect h d := by
  constructor
  · intro p1 h hh a
    apply Classical.byContradiction
    intro no
    apply p1
    refine ⟨2*(a+h)+5,2*h,by omega,fun t ht => ?_⟩
    exact locked (lo:=a+h) (hi:=t+h) (by omega)
      (fun d hd _ e => no ⟨d,by omega,by omega,e⟩) (by omega) (by omega)
  · rintro hyp ⟨T,h,hh,per⟩
    obtain ⟨d,hd,dh,e⟩ := hyp h hh T
    have fixed (t : Nat) (ht : T+h ≤ t) : changeAt h t = false := by
      have same := per (t-h) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at same
      rw [changeAt,same]
      cases center (t-h) <;> rfl
    have := (defect_iff dh).mp e
    rw [fixed _ (by omega),fixed _ (by omega),fixed _ (by omega)] at this
    simp at this

end Thirty.Pivot

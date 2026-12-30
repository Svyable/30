module
public import Thirty.Progression
public import Thirty.Pivot

/-!
# A test on paired Rule 30 diagonals equivalent to cancellation

The stride may change with n. The width of each test is independent of n.
Excesses count selected white pivots minus selected black pivots.
-/

@[expose] public section
namespace Thirty.DiagonalTest
open Ruliology.CellularAutomata Rule30SourceEnergy Rule30Prize
open Radix Cancellation Pivot Dilate

def sample (n h : Nat) := excess h ((n-(2*h+5))/2)
def scale (m : Nat) := 8*m*m

/-- Tests only the signed selection counts on the two diagonals. -/
def Pass (n m p : Nat) : Prop :=
  0 < p ∧ scale m*p ≤ n ∧
    ∀ j : Nat, 0 < j → j < m → 4*(m:Int)*sample n (j*p) ≤ n

def Tail : Prop := ∀ m : Nat, 0 < m → ∃ L, ∀ n ≥ L, ∃ p, Pass n m p
def Recurrent : Prop := ∀ m : Nat, 0 < m → ∀ L, ∃ n ≥ L, ∃ p, Pass n m p

private theorem size {m : Nat} (hm : 0 < m) : 8*m ≤ scale m :=
  Nat.le_mul_of_pos_right _ hm

private theorem margin {m n p j : Nat} (hm : 0 < m) (hn : 48*m ≤ n)
    (hs : scale m*p ≤ n) (hj : j < m) :
    (4*(m:Int)*(corr n (j*p) - 2*sample n (j*p))).natAbs ≤ n := by
  have eq : 8*m*(j*p) ≤ n := by
    apply Nat.le_trans _ hs
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_lt hj))
  have := Nat.le_trans (Nat.mul_le_mul_right (j*p) (show 8 ≤ 8*m by omega)) eq
  have le := Pivot.remainder (n:=n) (h:=j*p) (by omega)
  change (corr n (j*p) - 2*sample n (j*p)).natAbs ≤ j*p+6 at le
  have up := Nat.mul_le_mul_left (4*m) le
  rw [Nat.mul_add] at up
  simp only [Nat.mul_assoc 4] at up
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
  change 4*m*_ ≤ n
  rw [Nat.mul_assoc 4]
  rw [Nat.mul_assoc 8] at eq
  omega

theorem sound {m n p : Nat} (hm : 0 < m) (hn : 48*m ≤ n)
    (a : Pass n m p) : Good n m p := by
  have le := size hm
  refine ⟨a.1, Nat.le_trans (Nat.mul_le_mul_right p (by omega)) a.2.1, ?_⟩
  intro j hj lt
  have k := margin hm hn a.2.1 lt
  have e := a.2.2 j hj lt
  have u : 4*(m:Int)*(corr n (j*p) - 2*sample n (j*p)) ≤ n := by omega
  grind

theorem complete {m n p : Nat} (hm : 0 < m) (hn : 48*m ≤ n)
    (g : Good n (scale m) p) : Pass n m p := by
  refine ⟨g.1, g.2.1, fun j hj lt => ?_⟩
  have k := margin hm hn g.2.1 lt
  have u : -(n:Int) ≤ 4*(m:Int)*(corr n (j*p) - 2*sample n (j*p)) := by omega
  have le := size hm
  have b := g.2.2 j hj (by omega)
  have cap : 8*(m:Int)*corr n (j*p) ≤ n := by
    rcases Int.le_total (corr n (j*p)) 0 with neg|pos
    · have := Int.mul_le_mul_of_nonneg_left neg (show 0 ≤ 8*(m:Int) by omega)
      omega
    · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) pos) b
  grind

theorem iff_tail : Estimate ↔ Tail := by
  rw [Progression.iff_every]
  constructor
  · intro g m hm
    obtain ⟨L,hl⟩ := g (scale m) (by have := size hm;omega)
    refine ⟨L+48*m, fun n hn => ?_⟩
    obtain ⟨p,hp⟩ := hl n (by omega)
    exact ⟨p,complete hm (by omega) hp⟩
  · intro a m hm
    obtain ⟨L,hl⟩ := a m hm
    refine ⟨L+48*m, fun n hn => ?_⟩
    obtain ⟨p,hp⟩ := hl n (by omega)
    exact ⟨p,sound hm (by omega) hp⟩

theorem iff_recurrent : Dips ↔ Recurrent := by
  rw [Progression.iff_often]
  constructor
  · intro g m hm L
    obtain ⟨n,hn,p,hp⟩ := g (scale m) (by have := size hm;omega) (L+48*m)
    exact ⟨n,by omega,p,complete hm (by omega) hp⟩
  · intro a m hm L
    obtain ⟨n,hn,p,hp⟩ := a m hm (L+48*m)
    exact ⟨n,by omega,p,sound hm (by omega) hp⟩

theorem joint (a : Tail) : Problem1 ∧ Problem2 := Cancellation.joint (iff_tail.mpr a)
theorem aperiodic (a : Recurrent) : Problem1 := Cancellation.aperiodic (iff_recurrent.mpr a)

/-- A constant stride for each accuracy suffices, with no uniformity
in the onset across different lags. -/
theorem fixed (h : ∀ m : Nat, 0 < m → ∃ p : Nat, 0 < p ∧
    ∀ j : Nat, 0 < j → j < m → ∃ L : Nat, ∀ n ≥ L, (m:Int)*corr n (j*p) ≤ n) :
    Estimate := by
  apply Progression.iff_every.mpr
  intro m hm
  obtain ⟨p,hp,H⟩ := h m hm
  have finite (k : Nat) (hk : k ≤ m) :
      ∃ L : Nat, ∀ n ≥ L, ∀ j : Nat, 0 < j → j < k → (m:Int)*corr n (j*p) ≤ n := by
    induction k with
    | zero => exact ⟨0,fun _ _ _ _ lt => by omega⟩
    | succ k ih =>
      obtain ⟨L,b⟩ := ih (by omega)
      by_cases hk' : 0 < k
      · obtain ⟨M,e⟩ := H k hk' hk
        refine ⟨L+M, fun n hn j hj hjk => ?_⟩
        by_cases eq : j=k
        · rw [eq]; exact e n (by omega)
        · exact b n (by omega) j hj (by omega)
      · exact ⟨0,fun _ _ _ _ _ => by omega⟩
  obtain ⟨L,b⟩ := finite m (by omega)
  exact ⟨L+m*p,fun n hn => ⟨p,hp,by omega,b n (by omega)⟩⟩

theorem of_upper (h : ∀ l : Nat, 0 < l → Upper l) : Estimate := by
  apply fixed
  intro m hm
  refine ⟨1,by decide,fun j hj _ => ?_⟩
  rw [Nat.mul_one]
  exact (upper_iff j).mp (h j hj) m hm

end Thirty.DiagonalTest

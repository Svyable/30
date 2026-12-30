module
public import Thirty.ClipCheck
public import Thirty.Stitch
public import Thirty.Envelope
public import Thirty.Spectrum
public import Thirty.DiagonalTest

/-! Exact positive correlation budget and two-sided finite envelopes. -/

@[expose] public section
namespace Thirty.BudgetCheck
open Cancellation Checkpoints

theorem exact_value : budget 589824 = 242407408 := by
  have h := Envelope.certified (r:=294912) (k:=16) (l:=19) rfl swept (by decide)
  rw [Clip.measured] at h
  exact h

theorem thousand {n : Nat} (lo : 589735 ≤ n) (hi : n ≤ 589913) :
    1000*budget n ≤ (n:Int)^2 := by
  rcases Nat.le_total n 589824 with h | h
  · have t := (Envelope.drift n 589824 h).2
    rw [exact_value] at t
    have u := Int.mul_self_le_mul_self (show (0:Int) ≤ 589735 by decide)
      (show (589735:Int) ≤ n by omega)
    rw [Int.pow_succ (n:Int) 1,Int.pow_one] at t ⊢
    omega
  · have t := (Envelope.drift 589824 n h).1
    rw [exact_value] at t
    have u := Int.mul_self_le_mul_self (show (0:Int) ≤ n by omega)
      (show (n:Int) ≤ 589913 by omega)
    rw [Int.pow_succ (n:Int) 1,Int.pow_one] at t ⊢
    omega

theorem hundred {n : Nat} (lo : 587102 ≤ n) (hi : n ≤ 592588) :
    100*budget n ≤ (n:Int)^2 := by
  rcases Nat.le_total n 589824 with h | h
  · have t := (Envelope.drift n 589824 h).2
    rw [exact_value] at t
    have u := Int.mul_self_le_mul_self (show (0:Int) ≤ 587102 by decide)
      (show (587102:Int) ≤ n by omega)
    rw [Int.pow_succ (n:Int) 1,Int.pow_one] at t ⊢
    omega
  · have t := (Envelope.drift 589824 n h).1
    rw [exact_value] at t
    have u := Int.mul_self_le_mul_self (show (0:Int) ≤ n by omega)
      (show (n:Int) ≤ 592588 by omega)
    rw [Int.pow_succ (n:Int) 1,Int.pow_one] at t ⊢
    omega

/-- Every admissible stride works at these widths at the certified horizon. -/
theorem all_strides {m p : Nat} (hm : 0 < m) (le : m ≤ 70)
    (hp : 0 < p) (size : 8*m*m*p ≤ 589824) : DiagonalTest.Pass 589824 m p := by
  refine ⟨hp,size,fun j hj lt => ?_⟩
  have u := Nat.le_trans (Nat.mul_le_mul_right p
    (Nat.mul_le_mul_left (8*m) (Nat.le_of_lt lt))) size
  rw [Nat.mul_assoc, Nat.mul_assoc] at u
  have v := Nat.le_trans (Nat.le_mul_of_pos_left (j*p) hm) (show m*(j*p) ≤ 73728 by omega)
  have b := (Spectrum.bounds (Nat.mul_pos hj hp) (by omega)).2
  have r := Pivot.remainder (h:=j*p) (n:=589824) (by omega)
  have e : 2*DiagonalTest.sample 589824 (j*p) ≤ 3118 + ((j*p:Nat):Int) := by
    unfold DiagonalTest.sample; omega
  have h := Int.mul_le_mul_of_nonneg_left e (show (0:Int) ≤ 2*m by omega)
  have mh : (m:Int)*((j*p:Nat):Int) ≤ 73728 := by rw [← Int.natCast_mul];omega
  rw [Int.mul_add,Int.mul_assoc 2 (m:Int) ((j*p:Nat):Int),
    ← Int.mul_assoc,Int.mul_right_comm 2 (m:Int) 2,show (2:Int)*2 = 4 by decide] at h
  omega

end Thirty.BudgetCheck

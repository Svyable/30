module
public import Thirty.LagCheck
public import Thirty.Repair

@[expose] public section
namespace Thirty.Spectrum
open Radix Checkpoints

private theorem high {p a : Nat} (hp : 0 < p) (le : p < 589824) (ha : a ≤ 1000000) :
    (flag 589823 (value 16 19 traceBits) a).testBit (22*(589823-p)+21) = true ↔
      (a:Int) < corr 589824 p := by
  simpa only [Int.one_mul] using probe (k:=16) (l:=19) (n:=589823) rfl swept
    (by decide) hp (show p ≤ 589823 by omega) ha (Or.inl rfl : (1:Int) = 1 ∨ 1 = -1)

private theorem low {p a : Nat} (hp : 0 < p) (le : p < 589824) (ha : a ≤ 1000000) :
    (flag 589823 (-(value 16 19 traceBits)) a).testBit (22*(589823-p)+21) = true ↔
      (a:Int) < -corr 589824 p := by
  simpa only [Int.neg_mul,Int.one_mul] using probe (k:=16) (l:=19) (n:=589823) rfl swept
    (by decide) hp (show p ≤ 589823 by omega) ha (Or.inr rfl : (-1:Int) = 1 ∨ -1 = -1)

theorem bounds {p : Nat} (hp : 0 < p) (le : p < 589824) :
    -3365 ≤ corr 589824 p ∧ corr 589824 p ≤ 3112 := by
  have upper := high hp le (by decide : 3112 ≤ 1000000)
  have lower := low hp le (by decide : 3365 ≤ 1000000)
  rw [checked.1, Nat.zero_testBit] at upper
  rw [checked.2.1, Nat.zero_testBit] at lower
  have := mt lower.mpr (by decide)
  have := mt upper.mpr (by decide)
  omega

theorem attained : corr 589824 7766 = 3112 ∧ corr 589824 105545 = -3365 := by
  have a := (high (by decide : 0 < 7766) (by decide) (by decide : 3111 ≤ 1000000)).mp checked.2.2.1
  have b := (low (by decide : 0 < 105545) (by decide) (by decide : 3364 ≤ 1000000)).mp checked.2.2.2
  have := bounds (by decide : 0 < 7766) (by decide)
  have := bounds (by decide : 0 < 105545) (by decide)
  omega

open Repair

theorem distance {p : Nat} (hp : 0 < p) (w : Nat → Bool) :
    (589824 - 2*errors p 589824 w)^2 ≤ ((p:Int) + 6224)*589824 :=
  robust (n:=589824) (C:=3112) hp (by decide) (fun _ hd le => (bounds hd le).2) w

theorem short_period {p : Nat} (hp : 0 < p) (le : p ≤ 4096) (w : Nat → Bool) :
    255903 ≤ errors p 589824 w := by
  have hi := distance hp w
  by_cases bad : errors p 589824 w < 255903
  · have lo : 78020 ≤ 589824-2*errors p 589824 w := by omega
    have sq := Int.mul_le_mul lo lo (by decide : (0:Int) ≤ 78020)
      (by omega : 0 ≤ 589824-2*errors p 589824 w)
    rw [Int.pow_succ,Int.pow_one] at hi
    omega
  · omega

end Thirty.Spectrum

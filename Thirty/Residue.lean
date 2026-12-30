module
public import Thirty.Stitch
public import Thirty.Rays

/-! Uniform lower bounds on infinite input families, in the one-tape
binary-input model. A missing witness is not an upper time bound. -/

@[expose] public section
namespace Thirty.Rays
set_option exponentiation.threshold 65536
open Checkpoints Ruliology.CellularAutomata Rule30Problem3 Rule30Prize

theorem mask14 : (flags traceBits 16384 30) % (2^16384) = 2^16384-1 := by
  decide +kernel

theorem mask15 : ((flags traceBits 32768 14) ||| 2^1178) % (2^32768) = 2^32768-1 := by
  decide +kernel

theorem fifteen {M : Machine} {T : Nat → Nat} (ok : Computes M center T)
    {n : Nat} (hn : 8192 ≤ n) : 15 ≤ T n := by
  apply steps swept ok (k := 14) (b := 30) hn (by decide) (by decide)
  let j := 16384-1-n%16384
  have hj : j < 16384 := by dsimp [j]; omega
  have hb := congrArg (fun r : Nat => r.testBit j) mask14
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true hj,
      Bool.true_and] at hb
  exact hb

/-- For all but one low-bit class, the first fifteen input bits never suffice. -/
theorem sixteen {M : Machine} {T : Nat → Nat} (ok : Computes M center T)
    {n : Nat} (hn : 16384 ≤ n) (hn' : n%32768 ≠ 31589) : 16 ≤ T n := by
  apply steps swept ok (k := 15) (b := 14) hn (by decide) (by decide)
  let j := 32768-1-n%32768
  have hj : j < 32768 := by dsimp [j]; omega
  have ne : 1178 ≠ j := by dsimp [j]; omega
  have hb := congrArg (fun r : Nat => r.testBit j) mask15
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true hj,
      Bool.true_and, Nat.testBit_or, Nat.testBit_two_pow, decide_eq_false ne,
      Bool.or_false] at hb
  exact hb

end Thirty.Rays

module
public import Thirty.Clip
public import Thirty.Translate

/-! Transfer from a packed total to a certified interval of observation lengths. -/
@[expose] public section
namespace Thirty.Envelope
open Ruliology.CellularAutomata Rule30SourceEnergy Radix Cancellation

private theorem reverse (n : Nat) :
    2 * (rsum n fun i => max 0 (corr n (n-1-i))) = budget n + n := by
  cases n with
  | zero => simp [budget]
  | succ k =>
    let f := fun j => max 0 (corr (k+1) j)
    have h : f 0 = ((k+1:Nat):Int) := by
      unfold f
      rw [Translate.origin]
      omega
    have top : f (k+1) = 0 := by simp [f,corr]
    change 2 * (rsum (k+1) fun i => f (k-i)) =
      ((k+1:Nat):Int) + 2 * (rsum (k+1) fun j => f (j+1)) + ((k+1:Nat):Int)
    rw [rsum_succ,rsum_succ k (fun j => f (j+1)),Nat.sub_self, h,top,rsum_reflect]
    omega

theorem certified {k l s a x r : Nat} (size : 2*r = 2^k+2^l)
    (h : Prefix s (2*r) (2*r) a x) (hn : 2*r ≤ 1000000) :
    budget (2*r) = 2*Clip.total r (value k l s) - ((2*r:Nat):Int) := by
  rw [Clip.total_ok size h hn, reverse]
  omega

private theorem tick (n : Nat) :
    budget n + 1 - 2*(n:Int) ≤ budget (n+1) ∧
    budget (n+1) ≤ budget n + 1 + 2*(n:Int) := by
  let f := fun k j => max 0 (corr k (j+1))
  have both (j : Nat) (hj : j<n) :
      -1 ≤ f (n+1) j - f n j ∧ f (n+1) j - f n j ≤ 1 := by
    have step : corr (n+1) (j+1) = corr n (j+1) + z (n-(j+1))*z n := by
      unfold corr
      rw [show n+1-(j+1)=n-(j+1)+1 by omega,rsum_succ,show n-(j+1)+(j+1) = n by omega]
    have unit (a b : Nat) : (z a*z b).natAbs = 1 := by
      unfold z;split <;> split <;> decide
    have := unit (n-(j+1)) n
    unfold f;omega
  have e : rsum n (fun i => f (n+1) i - f n i) = rsum n (f (n+1)) - rsum n (f n) := by
    rw [Int.sub_eq_add_neg,← Int.neg_one_mul,← rsum_mul, ← rsum_add]
    apply rsum_congr
    intro i _;omega
  have a := rsum_abs_le n (f:=fun i => f (n+1) i - f n i)
    (fun i => by by_cases hi : i<n; exact both i hi; simp [f,corr,show n+1-(i+1)=0 by omega,
      show n-(i+1)=0 by omega] <;> omega)
  rw [e] at a
  have top : f (n+1) n = 0 := by simp [f,corr]
  have u (k : Nat) : budget k = (k:Int) + 2*rsum k (f k) := rfl
  rw [u n,u (n+1),rsum_succ,top]
  omega

theorem drift (n t : Nat) (h : n ≤ t) :
    budget t ≤ budget n + (t:Int)^2 - (n:Int)^2 ∧
    budget n ≤ budget t + (t:Int)^2 - (n:Int)^2 - 2*((t:Int)-n) := by
  induction t with
  | zero => have : n = 0 := by omega
            subst n;omega
  | succ t ih =>
    by_cases he : n = t+1
    · subst n;omega
    have := ih (by omega)
    have := tick t
    rw [Int.natCast_succ]
    grind

end Thirty.Envelope

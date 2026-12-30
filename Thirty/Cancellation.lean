module
public import Thirty.Repair

/-!
# Periodic prediction from a one-sided mean over the lags
The hypothesis is open. A zero lower limit of the budget divided by
the square of the observation length suffices for nonperiodicity.
A zero limit controls all fixed periodic predictors simultaneously
at each period and gives balance.
-/
@[expose] public section
namespace Thirty.Cancellation
open Ruliology.CellularAutomata Rule30Prize Rule30SourceEnergy Repair Radix

def budget (n : Nat) : Int :=
  n + 2 * rsum n (fun j => max 0 (corr n (j+1)))

def Dips := ∀ a : Nat, 0 < a → ∀ L : Nat, ∃ n ≥ L, (a:Int)*budget n ≤ (n:Int)^2
def Estimate := ∀ a : Nat, 0 < a → ∃ L : Nat, ∀ n ≥ L, (a:Int)*budget n ≤ (n:Int)^2

theorem prediction {n p : Nat} (hp : 0 < p) (w : Nat → Bool) :
    (n - 2 * errors p n w : Int)^2 ≤ (p:Int)*budget n := by
  apply Int.le_trans (cost p n hp w)
  apply Int.mul_le_mul_of_nonneg_left _ (by omega)
  have h : mass p n ≤ rsum n (fun j => max 0 (corr n (j+1))) := by
    apply rsum_le_rsum
    intro j _
    split <;> omega
  unfold budget
  omega

private theorem accuracy {p k n : Nat} {x : Int} (h : x^2 ≤ (p:Int)*budget n)
    (low : ((k^2*p:Nat):Int)*budget n ≤ (n:Int)^2) : k*x.natAbs ≤ n := by
  have h' := Int.mul_le_mul_of_nonneg_left h (Int.sq_nonneg (k:Int))
  rw [Int.natCast_mul,Int.natCast_pow,Int.mul_assoc] at low
  have g := Int.le_trans h' low
  rw [show x^2 = ↑(x.natAbs^2) by
        rw [Int.pow_succ, Int.pow_one, Nat.pow_two, Int.natAbs_mul_self]] at g
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [Nat.mul_pow]
  exact_mod_cast g

theorem uniform (e : Estimate) (p k : Nat) (hp : 0 < p) (hk : 0 < k) :
    ∃ L, ∀ n ≥ L, ∀ w, k * (n-2*errors p n w : Int).natAbs ≤ n := by
  obtain ⟨L,h⟩ := e _ (Nat.mul_pos (Nat.pow_pos hk (n:=2)) hp)
  exact ⟨L,fun n hn w => accuracy (prediction hp w) (h n hn)⟩

theorem balance (e : Estimate) : Problem2 := by
  intro k hk
  obtain ⟨L,h⟩ := uniform e 1 k (by decide) hk
  refine ⟨L,fun n hn => ?_⟩
  have ones : n - 2 * errors 1 n (fun _ => false) = D0 n := by
    unfold errors D0
    clear h hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [rsum_succ,rsum_succ n z]
      unfold z at *
      cases center n <;> simp at ih ⊢ <;> omega
  have t := h n hn (fun _ => false)
  rw [ones,sum_z] at t
  rwa [show 2*(blackCount n:Int)-n = -(n-2*(blackCount n:Int)) by omega,Int.natAbs_neg]

theorem aperiodic (h : Dips) : Problem1 := by
  rintro ⟨T,p,hp,per⟩
  let w := fun r => center (r+T*p)
  have same (t : Nat) (ht : T ≤ t) : center t = w (t%p) := by
    have reps (a q : Nat) (ha : T ≤ a) : center (a+q*p) = center a := by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul,← Nat.add_assoc,per _ (by omega),ih]
    have : T ≤ T*p := by simpa using Nat.mul_le_mul_left T hp
    unfold w
    rw [← reps t T ht,← reps (t%p+T*p) (t/p) (by omega)]
    have := Nat.div_add_mod t p
    rw [Nat.mul_comm (t/p)]
    congr 1
    omega
  have costT (n : Nat) : errors p n w ≤ min n T := by
    unfold errors
    induction n with
    | zero => simp
    | succ n ih =>
      rw [rsum_succ]
      by_cases old : T ≤ n
      · rw [ite_eq_left (same n old)]
        omega
      split <;> omega
  obtain ⟨n,hn,low⟩ := h (2^2*p) (by omega) (4*T+1)
  have gap := accuracy (k:=2) (prediction hp w) low
  have := costT n
  omega

theorem joint (e : Estimate) : Problem1 ∧ Problem2 := by
  refine ⟨aperiodic ?_,balance e⟩
  intro a ha L
  obtain ⟨B,h⟩ := e a ha
  exact ⟨L+B,by omega,h _ (by omega)⟩

end Thirty.Cancellation

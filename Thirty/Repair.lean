module
public import Thirty.Radix

/-! Fold a finite prefix into residue classes. Its squared norm is exactly
the sum of the correlations at multiples of the period, with both signs
of the lag included. This counts errors against arbitrary periodic words. -/
@[expose] public section
namespace Thirty.Repair
open Ruliology.CellularAutomata Rule30Prize Rule30SourceEnergy Radix

def fold (p n r : Nat) := rsum n fun i => if i%p = r then z i else 0

def errors (p n : Nat) (w : Nat → Bool) :=
  rsum n fun i => if center i = w (i%p) then 0 else 1

def mass (p n : Nat) := rsum n fun j => if p ∣ j+1 then corr n (j+1) else 0

private theorem select (p r : Nat) (a : Int) :
    rsum p (fun i => if r = i then a else 0) = if r < p then a else 0 := by
  induction p with
  | zero => simp
  | succ p ih => rw [rsum_succ,ih]; grind

private theorem reverse (n : Nat) (f : Nat → Int) :
    rsum n f = rsum n (fun j => f (n-1-j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rsum_succ n f, ih, show n+1 = 1+n by omega, rsum_split 1 n,
      rsum_succ 0,rsum_zero,Int.zero_add,Nat.sub_zero,show 1+n-1 = n by omega, Int.add_comm]
    congr 1
    apply rsum_congr
    intro j _
    rw [show n-(1+j) = n-1-j by omega]


private theorem more (p n : Nat) :
    mass p (n+1) = mass p n + fold p n (n%p) * z n := by
  unfold mass fold
  rw [rsum_succ, reverse n (fun i => if i%p = n%p then z i else 0)]
  have last : corr (n+1) (n+1) = 0 := by simp [corr]
  rw [last,ite_self,Int.add_zero,Int.mul_comm _ (z n),← rsum_mul, ← rsum_add]
  apply rsum_congr
  intro j hj
  have iff : (n-1-j)%p = n%p ↔ p ∣ j+1 := by
    constructor
    · intro he
      refine ⟨n/p-(n-1-j)/p, ?_⟩
      have := Nat.div_add_mod n p
      have := Nat.div_add_mod (n-1-j) p
      rw [Nat.mul_sub]
      omega
    · rintro ⟨a,ha⟩
      exact (Nat.add_mul_mod_self_left (n-1-j) p a).symm.trans
        (congrArg (· % p) (show n-1-j + p*a = n by omega))
  have add : corr (n+1) (j+1) = corr n (j+1) + z (n-1-j) * z n := by
    unfold corr
    rw [show n+1-(j+1) = n-(j+1)+1 by omega, rsum_succ,show n-(j+1)+(j+1)=n by omega,
      show n-1-j = n-(j+1) by omega]
  simp only [iff, add]
  split <;> simp [Int.mul_comm]


private theorem shift (p n : Nat) (hp : 0 < p) :
    rsum p (fun r => fold p (n+1) r ^ 2) =
      rsum p (fun r => fold p n r ^ 2) + (2 * (fold p n (n%p)*z n) + 1) := by
  have he := select p (n%p) (2 * (fold p n (n%p)*z n) + 1)
  rw [ite_eq_left (Nat.mod_lt n hp)] at he
  rw [← he, ← rsum_add]
  apply rsum_congr
  intro i _
  unfold fold
  rw [rsum_succ]
  by_cases eq : n%p = i
  · subst i
    simp only [↓reduceIte]
    have : z n ^ 2 = 1 := by unfold z; split <;> decide
    grind
  · simp [eq]

theorem energy (p n : Nat) (hp : 0 < p) :
    rsum p (fun r => fold p n r ^ 2) = n + 2*mass p n := by
  induction n with
  | zero => simp [fold, mass, rsum_const]
  | succ n ih => rw [shift p n hp, ih, more]; omega

theorem cost (p n : Nat) (hp : 0 < p) (w : Nat → Bool) :
    (n - 2 * errors p n w : Int)^2 ≤ p * ((n:Int) + 2*mass p n) := by
  let a := fun i => if w i then (-1:Int) else 1
  have sum : rsum p (fun i => a i*fold p n i) = n - 2*errors p n w := by
    simp only [fold,← rsum_mul]
    rw [rsum_comm]
    unfold errors
    induction n with
    | zero => simp
    | succ n ih =>
      rw [rsum_succ,rsum_succ n (fun i => if center i = w (i%p) then 0 else 1),ih]
      have one : rsum p (fun u => a u * (if n%p = u then z n else 0)) = a (n%p)*z n := by
        have single := select p (n%p) (a (n%p)*z n)
        rw [ite_eq_left (Nat.mod_lt n hp)] at single
        rw [← single]
        apply rsum_congr
        intro i _
        by_cases e : n%p = i <;> simp [e]
      rw [one]
      dsimp only [a,z]
      cases w (n%p) <;> cases center n <;> simp <;> omega
  rw [← sum,← energy p n hp]
  apply Int.le_trans (cauchy_schwarz p (fun i => a i*fold p n i))
  apply Int.le_of_eq
  congr 1
  apply rsum_congr
  intro i _
  dsimp only [a]
  split <;> grind


private theorem count_bound {n p : Nat} {C : Int} (hc : 0 ≤ C)
    (cap : ∀ d, 0 < d → d < n → corr n d ≤ C) :
    mass p n ≤ (n/p:Nat) * C := by
  have aux (k : Nat) (hk : k ≤ n) :
      (rsum k fun j => if p ∣ j+1 then corr n (j+1) else 0) ≤ (k/p:Nat) * C := by
    induction k with
    | zero => simp
    | succ k ih =>
      have pre := ih (by omega)
      have upper : corr n (k+1) ≤ C := by
        rcases Nat.eq_or_lt_of_le hk with same|lt
        · rw [same]
          simpa [corr] using hc
        · exact cap _ (by omega) lt
      rw [rsum_succ, Nat.succ_div]
      by_cases hit : p ∣ k+1
      · rw [ite_eq_left hit, ite_eq_left hit]
        rw [Int.natCast_add, Int.natCast_one]
        rw [Int.add_mul, Int.one_mul]
        omega
      · simpa only [ite_eq_right hit, Nat.add_zero, Int.add_zero] using pre
  exact aux n (by omega)

/-- Total errors made by any p-letter table. Only *positive* correlations
can weaken this bound. -/
theorem robust {p n : Nat} {C : Int} (hp : 0 < p) (hc : 0 ≤ C)
    (cap : ∀ d, 0 < d → d < n → corr n d ≤ C) (w : Nat → Bool) :
    (n - 2 * errors p n w : Int)^2 ≤ ((p:Int) + 2*C) * n := by
  have h := count_bound (p:=p) hc cap
  have hp' : (0:Int) ≤ p := by omega
  have M := Int.mul_le_mul_of_nonneg_left h hp'
  have d : (p:Int)*(n/p:Nat) ≤ n := by exact_mod_cast Nat.mul_div_le n p
  have := Int.mul_le_mul_of_nonneg_right d hc
  apply Int.le_trans (cost p n hp w)
  grind

end Thirty.Repair

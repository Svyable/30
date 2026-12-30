module
public import Thirty.Cancellation

/-!
# Testing a full lag budget on a small family of translates

Shift the zero-extended prefix inside a larger interval. The positive part
of an inner product can be realized by keeping or dropping the whole vector.
Only upper bounds on cross terms are needed, even for the selected subfamily.
-/
@[expose] public section
namespace Thirty.Translate
open Ruliology.CellularAutomata Rule30SourceEnergy Radix Cancellation

def gap (s t : Nat) := (s-t)+(t-s)
def row (n s u : Nat) : Int := if s ≤ u ∧ u < s+n then z (u-s) else 0
def score (n s t : Nat) : Int := max 0 (corr n (gap s t))

private theorem trim (l s n : Nat) (h : s+n ≤ l) (f : Nat → Int)
    (support : ∀ u, u < s ∨ s+n ≤ u → f u = 0) :
    rsum l f = rsum n (fun i => f (s+i)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [rsum_split, rsum_split]
  have left : rsum s f = rsum s (fun _ => 0) :=
    rsum_congr _ fun u hu => support u (Or.inl hu)
  have right : rsum d (fun i => f (s+n+i)) = rsum d (fun _ => 0) :=
    rsum_congr _ fun i _ => support _ (Or.inr (by omega))
  rw [left, right, rsum_const, rsum_const]
  simp

private theorem overlap (n s t l : Nat) (hs : s ≤ t) (ht : t+n ≤ l) :
    rsum l (fun u => row n s u * row n t u) = corr n (gap s t) := by
  rw [show gap s t = t-s by unfold gap; omega]
  unfold corr
  rw [trim l t (n-(t-s)) (by omega)]
  · apply rsum_congr
    intro i hi
    rw [row, row, ite_eq_left (by omega), ite_eq_left (by omega),
      show t+i-s = i+(t-s) by omega, show t+i-t = i by omega, Int.mul_comm]
  · intro u hu
    unfold row
    split <;> split <;> first | simp | omega
    all_goals omega

theorem inner (n s t l : Nat) (hs : s+n ≤ l) (ht : t+n ≤ l) :
    rsum l (fun u => row n s u * row n t u) = corr n (gap s t) := by
  rcases Nat.le_total s t with h|h
  · exact overlap n s t l h ht
  · rw [show gap s t = gap t s by unfold gap;omega, ← overlap n t s l h hs]
    exact rsum_congr _ fun _ _ => Int.mul_comm _ _

theorem origin (n : Nat) : corr n 0 = n := by
  unfold corr
  rw [Nat.sub_zero]
  have h : (rsum n fun i => z i*z (i+0)) = rsum n (fun _ => 1) := by
    apply rsum_congr
    intro i _
    simp only [Nat.add_zero,z]
    split <;> decide
  rw [h,rsum_const,Int.mul_one]

/-- Each interior translate sees the full budget exactly once. -/
theorem full (n s : Nat) (lo : n ≤ s) (hi : s < 2*n) :
    rsum (3*n) (score n s) = budget n := by
  let f := fun j => max 0 (corr n j)
  have a : rsum s (score n s) = rsum n (fun i => f (i+1)) := by
    have q : rsum s (score n s) = rsum s (fun i => f (s-i)) := by
      apply rsum_congr
      intro i h
      unfold score
      rw [show gap s i = s-i by unfold gap;omega]
    rw [q, rsum_reflect]
    apply trim s 0 n (by omega) (fun i => f (i+1)) _ |>.trans
    · simp
    · intro u hu
      simp [f,corr, show n-(u+1) = 0 by omega]
  have b : rsum (3*n-s) (fun i => score n s (s+i)) =
      (n:Int) + rsum n (fun i => f (i+1)) := by
    have q : rsum (3*n-s) (fun i => score n s (s+i)) = rsum (n+1) f := by
      rw [trim (3*n-s) 0 (n+1) (by omega)]
      · apply rsum_congr
        intro i _
        unfold score
        rw [show gap s (s+(0+i)) = i by unfold gap;omega]
      · intro u hu
        simp [score,corr,show n-gap s (s+u) = 0 by unfold gap; omega]
    rw [q, Nat.add_comm n 1, rsum_split, rsum_succ, rsum_zero]
    simp only [f,origin,Int.zero_add,Nat.add_comm 1]
    congr 1
  rw [show 3*n = s+(3*n-s) by omega, rsum_split, a, b]
  unfold budget
  unfold f
  omega

private theorem dual (n t l : Nat) (ht : t+n ≤ l) (f : Nat → Int) :
    (rsum l (fun u => row n t u * f u))^2 ≤ n * rsum l (fun u => f u ^ 2) := by
  rw [trim l t n ht _ (by intro u hu; simp [row, show ¬(t ≤ u ∧ u < t+n) by omega])]
  apply Int.le_trans (cauchy_schwarz _ _)
  apply Int.mul_le_mul_of_nonneg_left _ (by omega)
  have h := trim l t n ht (fun u => (row n t u * f u)^2)
    (by intro u hu; simp [row, show ¬(t ≤ u ∧ u < t+n) by omega])
  rw [← h]
  apply rsum_le_rsum
  intro i _
  unfold row z
  split
  · split <;> grind
  · simpa using Int.sq_nonneg (f i)

def load (n m : Nat) (s : Nat → Nat) :=
  rsum m fun i => rsum m fun j => score n (s i) (s j)

private theorem square (m l : Nat) (a : Nat → Nat → Int) :
    rsum l (fun u => (rsum m fun i => a i u)^2) =
    rsum m (fun i => rsum m fun j => rsum l fun u => a i u * a j u) := by
  conv => rhs; arg 2; ext i; rw [rsum_comm]
  rw [rsum_comm m l]
  apply rsum_congr
  intro u _
  simp only [rsum_mul]
  have h (i : Nat) : a i u * (rsum m fun j => a j u) =
      (rsum m fun j => a j u) * a i u := Int.mul_comm _ _
  simp only [h, rsum_mul, Int.pow_succ,Int.pow_zero,Int.one_mul]

private theorem projection (n m : Nat) (s : Nat → Nat) (hi : ∀ i < m, s i < 2*n)
    (t : Nat) (ht : t < 3*n) :
    (rsum m fun i => score n (s i) t)^2 ≤ n * load n m s := by
  let a := fun i u => if 0 < corr n (gap (s i) t) then row n (s i) u else 0
  let v := fun u => rsum m fun i => a i u
  have e : rsum (4*n) (fun u => row n t u * v u) =
      rsum m (fun i => score n (s i) t) := by
    unfold v
    simp only [← rsum_mul]
    rw [rsum_comm]
    apply rsum_congr
    intro i h
    have lhs := hi i h
    by_cases pos : 0 < corr n (gap (s i) t)
    · simp only [a, pos, ↓reduceIte,score]
      rw [inner n t (s i) _ (by omega) (by omega),show gap t (s i) = gap (s i) t by unfold gap;omega]
      omega
    · simp only [a,ite_eq_right pos, Int.mul_zero,rsum_const, score]
      omega
  rw [← e]
  apply Int.le_trans (dual n t (4*n) (by omega) v)
  apply Int.mul_le_mul_of_nonneg_left _ (by omega)
  unfold v load
  rw [square]
  apply rsum_le_rsum
  intro i h
  apply rsum_le_rsum
  intro j hj
  have := hi i h
  have := hi j hj
  by_cases si : 0 < corr n (gap (s i) t)
  · by_cases sj : 0 < corr n (gap (s j) t)
    · simp only [a,si,sj,↓reduceIte]
      rw [inner n (s i) (s j) _ (by omega) (by omega)]
      unfold score; omega
    · simp [a,sj,rsum_const,score]; omega
  · simp [a,si,rsum_const,score]; omega

/-- Any shifts inside the first n positions, including repetitions. -/
theorem translate (n m : Nat) (s : Nat → Nat) (lo : ∀ i < m, n ≤ s i)
    (hi : ∀ i < m, s i < 2*n) :
    ((m:Int)*budget n)^2 ≤ (3*n:Int)^2 * (n * load n m s) := by
  let f := fun t => rsum m fun i => score n (s i) t
  have h : rsum (3*n) f = (m:Int)*budget n := by
    unfold f
    rw [rsum_comm, ← rsum_const]
    apply rsum_congr
    intro i he
    exact full n _ (lo _ he) (hi _ he)
  have h' : rsum (3*n) (fun t => f t ^ 2) ≤ rsum (3*n) (fun _ => n * load n m s) :=
    rsum_le_rsum _ fun t ht => projection n m s hi t ht
  rw [← h]
  apply Int.le_trans (cauchy_schwarz _ _)
  rw [rsum_const] at h'
  have := Int.mul_le_mul_of_nonneg_left h' (show (0:Int) ≤ (3*n:Nat) by omega)
  rw [Int.pow_succ,Int.pow_one, Int.mul_assoc]
  simpa using this
end Thirty.Translate

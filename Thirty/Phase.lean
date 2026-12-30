module
public import Thirty.Balance
public import Thirty.Rays

/-!
# Aligned mismatch certificates force every residue to split

One certificate at n = 2ad, with m > 6d shifts divisible by d, forces
both colours in every residue modulo d between n/2 and 2n. Otherwise
one position in each of the last a blocks of size d has unanimous votes.
That would cost at least a m² energy against a budget of 3mn.

The hypothesis of the joint test implies this at arbitrarily large scales.
At dyadic strides this also gives an uncapped bit-length lower bound
in the kit's one-tape model. The hypothesis remains open.
-/

@[expose] public section
namespace Thirty.Balance
open Ruliology.CellularAutomata Rule30SourceEnergy Rule30Prize Rule30Problem3

private theorem phase_energy {d r m a : Nat} {x : Nat → Nat}
    (hr : r < d) (j : Nat)
    (unanimous : ∀ i < j, votes m x ((a+i)*d + r) ^ 2 = (m:Int) ^ 2) :
    j * (m:Int)^2 ≤ rsum ((a+j)*d) (fun t => votes m x t ^ 2) := by
  induction j with
  | zero =>
    simp only [Int.natCast_zero, Int.zero_mul]
    exact rsum_nonneg _ (fun _ _ => Int.sq_nonneg _)
  | succ j ih =>
    have prev := ih (fun i hi => unanimous i (by omega))
    let t := (a+j)*d + r
    let f := fun u => votes m x u ^ 2
    have l := rsum_mono_len (a := (a+j)*d) (b := t) (f := f)
      (by unfold t; omega) (fun _ => Int.sq_nonneg _)
    have h := rsum_mono_len (a := t+1) (b := (a+(j+1))*d) (f := f)
      (by rw [← Nat.add_assoc, Nat.succ_mul]; unfold t; omega) (fun _ => Int.sq_nonneg _)
    rw [rsum_succ] at h
    have e : f t = (m:Int)^2 := unanimous j (by omega)
    rw [e] at h
    rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    exact Int.le_trans (Int.add_le_add_right (Int.le_trans prev l) _) h

/-- A variable energy cap works whenever a single monochrome class would
already exceed the entire budget. -/
theorem split_of_energy {d m a : Nat} {x : Nat → Nat}
    (small : ∀ {i}, i < m → x i < (a+a)*d)
    (cap : rsum ((a+a)*d) (fun t => votes m x t ^ 2) < a * (m:Int)^2)
    (h : Aligned d m x) {r : Nat} (hr : r < d) :
    ∃ u v : Nat, a*d ≤ u ∧ u < 2*((a+a)*d) ∧ a*d ≤ v ∧ v < 2*((a+a)*d) ∧
      u % d = r ∧ v % d = r ∧ center u ≠ center v := by
  let n := (a+a)*d
  apply Classical.byContradiction
  intro none
  have unanimous (i : Nat) (hi : i < a) :
      votes m x ((a+i)*d+r) ^ 2 = (m:Int) ^ 2 := by
    let t := (a+i)*d+r
    have lo : a*d ≤ t := Nat.le_trans (Nat.mul_le_mul_right d (Nat.le_add_right a i))
      (Nat.le_add_right _ _)
    have up : t < n := by
      have h' := Nat.mul_le_mul_right d (show a+i+1 ≤ a+a by omega)
      rw [Nat.succ_mul] at h'
      unfold t n
      omega
    have rem : t % d = r := by
      unfold t
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left _ _),
        Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
    have same : votes m x t = (m:Int) * z t := by
      unfold votes
      rw [← rsum_const]
      apply rsum_congr
      intro j hj
      have low := small hj
      have rm : (x j+t) % d = r := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (h j hj), Nat.zero_add, Nat.mod_mod, rem]
      have e : center (x j + t) = center t := by
        apply Classical.byContradiction
        intro ne
        exact none ⟨x j+t,t,by omega,by unfold n at *; omega,lo,by unfold n at *; omega,rm,rem,ne⟩
      unfold z
      rw [e]
    have unit : z t ^ 2 = 1 := by unfold z; split <;> decide
    rw [same, Int.mul_pow, unit, Int.mul_one]
  exact Int.not_le_of_gt cap (phase_energy hr a unanimous)

/-- Finite test. One successful horizon forces a split in every residue,
including residues outside the phase sampled by the shifts. -/
theorem split_of_aligned {d k a : Nat} {x : Nat → Nat}
    (ha : 0 < a) (hm : 6*d < count k)
    (c : Certificate k ((a+a)*d) x) (h : Aligned d (count k) x)
    {r : Nat} (hr : r < d) :
    ∃ u v : Nat, a*d ≤ u ∧ u < 2*((a+a)*d) ∧ a*d ≤ v ∧ v < 2*((a+a)*d) ∧
      u % d = r ∧ v % d = r ∧ center u ≠ center v := by
  let m := count k
  let n := (a+a)*d
  have hK : 0 < k := by
    by_cases e : k = 0
    · simp [e,count] at hm
    · omega
  have small {i} (hi : i < m) : x i < n := by
    have first : x i < m * width k n :=
      Nat.lt_of_lt_of_le (c.1 i hi).2 (Nat.mul_le_mul_right _ hi)
    have hmn : m ≤ 4*k*m :=
      by simpa only [Nat.one_mul] using Nat.mul_le_mul_right m (show 1 ≤ 4*k by omega)
    exact Nat.lt_of_lt_of_le first (Nat.le_trans (Nat.mul_le_mul_right _ hmn)
      (Nat.mul_div_le n (4*k*m)))
  have cap : rsum n (fun t => votes m x t ^ 2) ≤ 3 * (m:Int) * n := by
    rw [energy_identity n c.1]
    have g : (m:Int) * (m-3:Int) * n ≤ 4 * total n m x := c.2
    grind
  apply split_of_energy small _ h hr
  apply Int.lt_of_le_of_lt cap
  have hbig : (6:Int) * d < m := by exact_mod_cast hm
  have pos : (0:Int) < a * (m:Int) := Int.mul_pos (by omega) (by omega)
  have := Int.mul_lt_mul_of_pos_left hbig pos
  unfold n
  push_cast
  grind

/-- The additional hypothesis of `both_of_aligned`. -/
def AlignedTest : Prop :=
  ∀ k, 0 < k → ∃ N, ∀ n, N ≤ n →
    ∃ x, Certificate k n x ∧ Aligned k (count k) x

/-- The upper cutoff B is shared across all residues. -/
theorem late_splits (h : AlignedTest) (d : Nat) (hd : 0 < d) (T : Nat) :
    ∃ B, ∀ r < d, ∃ u v : Nat, T ≤ u ∧ u < B ∧ T ≤ v ∧ v < B ∧
      u % d = r ∧ v % d = r ∧ center u ≠ center v := by
  obtain ⟨N,good⟩ := h d hd
  let a := T+N+1
  have big : T+N+1 ≤ a*d := by
    have e := Nat.mul_le_mul_left a hd
    rw [Nat.mul_one] at e
    exact e
  have enough : N ≤ (a+a)*d := by rw [Nat.add_mul]; omega
  obtain ⟨x,c,hx⟩ := good _ enough
  have hm : 6*d < count d := by
    have e := Nat.mul_le_mul_right (4*d) (show 4 ≤ 4*d by omega)
    unfold count
    rw [Nat.pow_two]
    omega
  refine ⟨2*((a+a)*d),fun r hr => ?_⟩
  obtain ⟨u,v,lu,hu,lv,hv,ru,rv,ne⟩ := split_of_aligned (by unfold a; omega) hm c hx hr
  exact ⟨u,v,by omega,hu,by omega,hv,ru,rv,ne⟩

/-- A conditional bit-length bound for every positive input. This is
logarithmic in n and leaves even the robust version of Problem 3 open. -/
theorem time_of_aligned (h : AlignedTest) {M : Machine} {T : Nat → Nat}
    (ok : Computes M center T) {n : Nat} (hn : 0 < n) : n.log2 + 2 ≤ T n := by
  let d := n.log2 + 1
  obtain ⟨B,splits⟩ := late_splits h (2^d) (Nat.two_pow_pos _) (2^(d-1))
  exact Rays.steps (N := B) (k := d) splits ok (Nat.le_refl d)
    (Nat.log2_self_le (Nat.ne_of_gt hn))

end Thirty.Balance

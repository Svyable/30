module
public import Thirty.Quartic

/-!
# A sparse test for both centre questions

One energy cap at each sufficiently large factorial stride suffices, even
with 4k in place of 3. The shorter prefixes covered by a single cap extend
back to the preceding factorial horizon. All conclusions about the prizes
are conditional. The energy estimate itself is open.
-/

@[expose] public section
namespace Thirty.Factorial
open Ruliology.CellularAutomata Rule30Prize Rule30Problem3 Rule30SourceEnergy
open Thirty.Balance Thirty.Quartic

def fac : Nat → Nat
  | 0 => 1
  | j+1 => (j+1)*fac j

def Pass (k : Nat) : Prop := energy k ≤ 4*(k:Int)*count k*horizon k

def Estimate : Prop := ∃ J, ∀ j ≥ J, Pass (fac j)

private theorem bands (k : Nat) (hk : 0 < k) :
    Bands k (count k) (fun i => i*k) := by
  intro i _
  rw [Nat.succ_mul]
  exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right hk⟩

private theorem cancel (a m n H V d : Int) (ha : 0 < a) (hm : 0 < m)
    (hh : 4*a*H ≤ n) (hl : m*(d-2*H) ≤ V) (hu : V ≤ m*(d+2*H))
    (hp : 4*a*m*V ≤ 2*n*m^2) (hn : -(4*a*m)*V ≤ 2*n*m^2) :
    -n ≤ a*d ∧ a*d ≤ n := by
  have mul : 0 ≤ 4*a*m := Int.le_of_lt (Int.mul_pos (by omega) hm)
  have := Int.mul_le_mul_of_nonneg_left hl mul
  have := Int.mul_le_mul_of_nonneg_left hu mul
  have := Int.mul_le_mul_of_nonneg_left hh (Int.sq_nonneg m)
  have pos : 0 < 4*m^2 := Int.mul_pos (by decide) (Int.pow_pos hm)
  constructor <;> apply Int.le_of_mul_le_mul_left _ pos <;> grind

/-- A single passing stride controls a whole interval of shorter prefixes.
The accuracy a can be chosen after the energy has been evaluated. -/
theorem prefix_bound {k n a : Nat} (hk : 0 < k) (ha : 0 < a) (pass : Pass k)
    (lo : 64*a^2*k^3 ≤ n) (hi : n ≤ horizon k) :
    a * (2*(blackCount n:Int)-n).natAbs ≤ n := by
  let m := count k
  let v := votes m (fun i => i*k)
  have hm : 0 < m := Nat.pow_pos (Nat.mul_pos (by decide) hk)
  have ha' : a ≤ a^2 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right ha (show 1 ≤ 2 by decide)
  have edge : 4*a*(m*k) ≤ n := by
    apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 ha')) lo)
    unfold m count
    grind
  have E : rsum n (fun i => v i ^ 2) ≤ 4*(k:Int)*m*horizon k :=
    Int.le_trans (rsum_mono_len hi (fun _ => Int.sq_nonneg _)) pass
  have enough : (2*(a:Int))^2 * rsum n (fun i => v i ^ 2) ≤ n * (m:Int)^2 := by
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_left E (Int.sq_nonneg _))
    have low : ((64*a^2*k^3:Nat):Int) ≤ n := by exact_mod_cast lo
    have := Int.mul_le_mul_of_nonneg_right low (Int.sq_nonneg (m:Int))
    unfold horizon
    change  (2*(a:Int))^2 * (4*(k:Int)*m*((4*k*m*k:Nat):Int)) ≤ _
    push_cast at this ⊢
    grind
  have sq (b : Int) := rsum_nonneg n (f:=fun i => (2*a*v i-b)^2) (fun _ _ => Int.sq_nonneg _)
  have pos := sq m
  have neg := sq (-(m:Int))
  rw [rsum_sq_expand] at pos neg
  have e : 4*(a:Int)*((m*k:Nat):Int) ≤ n := by exact_mod_cast edge
  have h := boundary (bands k hk) n
  have bound := cancel a m n (m*k:Nat) (rsum n v) (D0 n) (by omega) (by omega)
    e h.1 h.2 (by grind) (by grind)
  have := sum_z n
  have g : (a:Int) * ((2 * (blackCount n : Int) - n).natAbs:Int) ≤ n := by
    rcases Int.natAbs_eq (2 * (blackCount n : Int) - n) with h | h
    · rw [show ((2 * (blackCount n : Int) - n).natAbs:Int) = -D0 n by omega, Int.mul_neg]
      omega
    · rw [show ((2 * (blackCount n : Int) - n).natAbs:Int) = D0 n by omega]
      exact bound.2
  exact_mod_cast g

private theorem positive (j : Nat) : 0 < fac j := by
  induction j with
  | zero => decide
  | succ j ih => exact Nat.mul_pos (by omega) ih

private theorem grows (j : Nat) : j ≤ fac j := by
  cases j with
  | zero => omega
  | succ j =>
    simpa [fac] using Nat.mul_le_mul_left (j+1) (show 1 ≤ fac j from positive j)

/-- There is enough room between j! and (j+1)! to absorb the endpoint loss. -/
theorem cubic (j : Nat) (hj : 7 ≤ j) : (j-6)*(j+1)^3 ≤ fac j := by
  induction hj with
  | refl => decide
  | step hj ih =>
    rename_i j
    have h7 : 7 ≤ j := hj
    have step : (j+2)^3 ≤ 4*(j+1)^3 := by
      have h := Nat.pow_le_pow_left (show 2*(j+2) ≤ 3*(j+1) by omega) 3
      rw [Nat.mul_pow,Nat.mul_pow] at h
      omega
    have coef : (j+1-6)*4 ≤ (j+1)*(j-6) := by
      have h := Nat.mul_le_mul_right (j-6) (show 8 ≤ j+1 by omega)
      omega
    calc
      _ ≤ (j+1-6)*(4*(j+1)^3) := Nat.mul_le_mul_left _ step
      _ = (j+1-6)*4*(j+1)^3 := by rw [Nat.mul_assoc]
      _ ≤ (j+1)*(j-6)*(j+1)^3 := Nat.mul_le_mul_right _ coef
      _ ≤ fac (j+1) := by rw [fac,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ ih

theorem overlap {j a : Nat} (hj : a^2+7 ≤ j) :
    64*a^2*fac (j+1)^3 ≤ horizon (fac j) := by
  have step : a^2*(j+1)^3 ≤ fac j :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (cubic j (by omega))
  have h := Nat.mul_le_mul_left 64 (Nat.mul_le_mul_right (fac j ^ 3) step)
  rw [quartic,fac]
  grind

private theorem bracket {J n : Nat} (lo : horizon (fac J) ≤ n) :
    ∃ j ≥ J, horizon (fac j) ≤ n ∧ n < horizon (fac (j+1)) := by
  suffices h : ∀ r, J ≤ r → n < horizon (fac (r+1)) →
      ∃ j ≥ J, horizon (fac j) ≤ n ∧ n < horizon (fac (j+1)) by
    apply h (J+n) (by omega)
    have b := grows (J+n+1)
    have p := Nat.pow_le_pow_right (positive (J+n+1)) (show 1 ≤ 4 by decide)
    rw [Nat.pow_one] at p
    rw [quartic]
    omega
  intro r
  induction r with
  | zero => intro h hr; exact ⟨0,h,by simpa [show J = 0 by omega] using lo,hr⟩
  | succ r ih =>
    intro h hr
    by_cases fits : horizon (fac (r+1)) ≤ n
    · exact ⟨_,h,fits,hr⟩
    · have ne : J ≠ r+1 := by intro e; rw [e] at lo; exact fits lo
      exact ih (by omega) (by omega)

theorem balance (h : Estimate) : Problem2 := by
  obtain ⟨J,test⟩ := h
  intro a ha
  refine ⟨horizon (fac (J+a^2+7)),fun n hn => ?_⟩
  obtain ⟨j,hj,lo,hi⟩ := bracket hn
  exact prefix_bound (positive _) ha (test (j+1) (by omega))
    (Nat.le_trans (overlap (by omega)) lo) (by omega)

theorem divisor {d : Nat} (hd : 0 < d) {j : Nat} (hj : d ≤ j) : d ∣ fac j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [fac]
    by_cases e : d = j+1
    · rw [e]; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

theorem splits (h : Estimate) (d : Nat) (hd : 0 < d) (T : Nat) :
    ∃ B, ∀ r < d, ∃ u v : Nat, T ≤ u ∧ u < B ∧ T ≤ v ∧ v < B ∧
      u % d = r ∧ v % d = r ∧ center u ≠ center v := by
  obtain ⟨J,test⟩ := h
  let j := J+d+T
  have big := grows j
  refine ⟨2*horizon (fac j),fun r hr => ?_⟩
  obtain ⟨u,v,lu,hu,lv,hv,ru,rv,ne⟩ := split_budget (positive j)
    (test j (by unfold j; omega)) (divisor hd (by unfold j; omega)) hr
  exact ⟨u,v,by unfold j at *; omega,hu,by unfold j at *; omega,hv,ru,rv,ne⟩

theorem aperiodic (h : Estimate) : Problem1 := by
  rintro ⟨T,p,hp,per⟩
  obtain ⟨_,classes⟩ := splits h p hp T
  obtain ⟨u,v,lu,_,lv,_,ru,rv,ne⟩ := classes 0 hp
  have add (n : Nat) (hn : T ≤ n) (b : Nat) : center (n+p*b) = center n := by
    induction b with
    | zero => simp
    | succ b ih => rw [Nat.mul_succ, ← Nat.add_assoc, per _ (by omega), ih]
  apply ne
  rw [← add u lu (v/p),← add v lv (u/p)]
  have := Nat.mod_add_div u p
  have := Nat.mod_add_div v p
  congr 1
  omega

theorem time (h : Estimate) {M : Machine} {T : Nat → Nat}
    (ok : Computes M center T) {n : Nat} (hn : 0 < n) : n.log2+2 ≤ T n := by
  let d := n.log2+1
  obtain ⟨B,flips⟩ := splits h (2^d) (Nat.two_pow_pos _) (2^(d-1))
  exact Rays.steps (N:=B) (k:=d) flips ok (Nat.le_refl d) (Nat.log2_self_le (Nat.ne_of_gt hn))

/-- The older estimate implies this sparse estimate. -/
theorem of_quartic (h : Quartic.Estimate) : Estimate := by
  obtain ⟨K,good⟩ := h
  refine ⟨K,fun j hj => ?_⟩
  have := positive j
  apply Int.le_trans (good _ (Nat.le_trans hj (grows j)))
  exact Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_right (by omega) (by omega)) (by omega)

/-- One cap per factorial stride suffices. Proving those caps for
the single-seed orbit beyond all finite cutoffs is the open part. -/
theorem joint (h : Estimate) :
    Problem1 ∧ Problem2 ∧ ∀ (M : Machine) (T : Nat → Nat), Computes M center T →
      ∀ n, 0 < n → n.log2 + 2 ≤ T n :=
  ⟨aperiodic h,balance h,fun _ _ ok _ hn => time h ok hn⟩

end Thirty.Factorial

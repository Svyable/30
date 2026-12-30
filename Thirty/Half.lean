module
public import Thirty.DiagonalTest

/-!
# Cancellation on a sequence of horizons of bounded ratio

Cauchy–Schwarz against a common crop controls inner products on shorter
prefixes. A full positive budget estimate only at powers of two suffices.
-/

@[expose] public section
namespace Thirty.Half
open Ruliology.CellularAutomata Rule30SourceEnergy Rule30Prize
open Cancellation Radix Translate

private theorem crop_error {n N k i t : Nat} (hn : n ≤ N) (hk : k ≤ n)
    (hi : i < k) (ht : t < 3*n) :
    corr n (gap (n+i) t) ≤ (k:Int) +
      rsum (4*N) (fun u => row n t u * (if u < 2*n then row N (n+i) u else 0)) := by
  rw [← inner n _ t (4*N) (by omega) (by omega)]
  let g := fun u => row n t u * (if u < 2*n then row N (n+i) u else 0)
  rw [show 4*N = 2*n+k+(4*N-(2*n+k)) by omega,rsum_split,rsum_split,
    rsum_split (2*n+k) _ g,rsum_split (2*n) k g]
  have left : rsum (2*n) (fun u => row n (n+i) u * row n t u) = rsum (2*n) g := by
    apply rsum_congr
    intro u hu
    unfold g
    rw [ite_eq_left hu,Int.mul_comm]
    have : row n (n+i) u = row N (n+i) u := by
      unfold row;split <;> split <;> first | rfl | omega
    rw [this]
  have mid := (rsum_abs_le k (f:=fun u => row n (n+i) (2*n+u) * row n t (2*n+u))
    (by intro u;unfold row z;repeat' first | split | decide)).2
  have zero1 : rsum k (fun u => g (2*n+u)) = 0 := by
    have h (u : Nat) : ¬ 2*n+u < 2*n := by omega
    simp [g,h,rsum_const]
  have zero2 (l : Nat) : rsum l (fun u => g (2*n+k+u)) = 0 := by
    have h (u : Nat) : ¬ 2*n+k+u < 2*n := by omega
    simp [g,h,rsum_const]
  have zero3 (l : Nat) : rsum l (fun u => row n (n+i) (2*n+k+u) * row n t (2*n+k+u)) = 0 := by
    have h (u : Nat) : row n (n+i) (2*n+k+u) = 0 := by
      unfold row;split <;> first | rfl | omega
    simp [h,rsum_const]
  rw [left,zero1,zero2,zero3]
  omega

private theorem short_row {n N k : Nat} (hn : n ≤ N) (hk : k ≤ n) {i : Nat} (hi : i < k) :
    rsum k (fun j => score N (n+i) (n+j)) ≤ budget N := by
  have d : rsum k (fun j => score N (n+i) (n+j)) =
      rsum k (fun j => score N (N+i) (N+j)) := by
    apply rsum_congr
    intro j _
    unfold score
    rw [show gap (n+i) (n+j) = gap (N+i) (N+j) by unfold gap;omega]
  rw [d, ← full N (N+i) (by omega) (by omega)]
  have pos (t : Nat) : 0 ≤ score N (N+i) t := by unfold score;omega
  have le := rsum_mono_len (show N+k ≤ 3*N by omega) pos
  rw [rsum_split] at le
  have := rsum_nonneg N (f:=score N (N+i)) (fun t _ => pos t)
  omega

private theorem window {n N k t a : Nat} (hn : n ≤ N) (hk : k ≤ n) (ht : t < 3*n)
    (small : 6*a*k ≤ n) (cap : (6*(a:Int))^2 * budget N ≤ n*(k:Int)) :
    3*(a:Int)*(rsum k fun i => score n (n+i) t) ≤ n*(k:Int) := by
  let V := fun i u => if 0 < corr n (gap (n+i) t) then row N (n+i) u else 0
  let v := fun u => rsum k fun i => V i u
  let w := fun u => if u < 2*n then v u else 0
  let D := rsum (4*N) (fun u => row n t u * w u)
  have cost : rsum (4*N) (fun u => v u ^ 2) ≤ (k:Int)*budget N := by
    unfold v
    rw [square,← rsum_const]
    apply rsum_le_rsum
    intro i hi
    apply Int.le_trans _ (short_row hn hk hi)
    apply rsum_le_rsum
    intro j hj
    by_cases a1 : 0 < corr n (gap (n+i) t)
    · by_cases a2 : 0 < corr n (gap (n+j) t)
      · simp only [V,a1,a2,↓reduceIte]
        rw [inner N (n+i) (n+j) _ (by omega) (by omega)]
        unfold score; omega
      · simp [V,a2,rsum_const, score];omega
    · simp [V,a1,rsum_const,score];omega
  have sq : D^2 ≤ (n:Int)*(k*budget N) := by
    apply Int.le_trans (dual n t (4*N) (by omega) w)
    apply Int.mul_le_mul_of_nonneg_left _ (by omega)
    apply Int.le_trans _ cost
    apply rsum_le_rsum
    intro u _
    unfold w;split
    · omega
    · simpa using Int.sq_nonneg (v u)
  have upper : 6*(a:Int)*D ≤ n*(k:Int) := by
    have prod := Int.mul_le_mul_of_nonneg_left sq (Int.sq_nonneg (6*(a:Int)))
    have bound := Int.mul_le_mul_of_nonneg_left cap (show 0 ≤ (n:Int)*k from Int.mul_nonneg (by omega) (by omega))
    apply Int.le_of_not_gt
    intro h
    have np : 0 ≤ (n:Int)*k := Int.mul_nonneg (by omega) (by omega)
    have := Int.mul_pos (show 0 < 6*(a:Int)*D - n*k by omega) (show 0 < 6*(a:Int)*D+n*k by omega)
    grind
  have outer : rsum k (fun i => score n (n+i) t) ≤ (k:Int)*k+D := by
    have swap : D = rsum k (fun i => rsum (4*N) fun u =>
        row n t u * (if u < 2*n then V i u else 0)) := by
      rw [rsum_comm]
      apply rsum_congr
      intro u _
      by_cases h : u < 2*n
      · simp only [h, w,v,↓reduceIte,rsum_mul]
      · simp [w,h,rsum_const]
    rw [swap,← rsum_const,← rsum_add]
    apply rsum_le_rsum
    intro i hi
    by_cases a1 : 0 < corr n (gap (n+i) t)
    · simp only [V,a1,↓reduceIte,score,show max 0 (corr n (gap (n+i) t)) = corr n (gap (n+i) t) by omega]
      exact crop_error hn hk hi ht
    · simp [V,a1,rsum_const, score];omega
  have x := Int.mul_le_mul_of_nonneg_left outer (show 0 ≤ 6*(a:Int) by omega)
  have sk : 6*(a:Int)*k ≤ n := by exact_mod_cast small
  have y := Int.mul_le_mul_of_nonneg_right sk (show 0 ≤ (k:Int) by omega)
  grind

/-- Transfer from one horizon to its whole upper half. -/
theorem transfer {n N a : Nat} (ha : 0 < a) (large : 6*a ≤ n)
    (hn : n ≤ N) (hN : N ≤ 2*n)
    (h : (1728*(a:Int)^3)*budget N ≤ (N:Int)^2) :
    (a:Int)*budget n ≤ (n:Int)^2 := by
  let k := n/(6*a)
  have kp : 0 < k := (Nat.le_div_iff_mul_le (by omega : 0 < 6*a)).mpr (by rwa [Nat.one_mul])
  have up : 6*a*k ≤ n := Nat.mul_div_le n (6*a)
  have low : n ≤ 12*a*k := by
    have l := Nat.mod_lt n (by omega : 0 < 6*a)
    have r := Nat.mod_add_div n (6*a)
    have le := Nat.mul_le_mul_left (6*a) (show k+1 ≤ k+k by omega)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at le
    change n%(6*a)+6*a*k = n at r
    grind
  have cap : (6*(a:Int))^2 * budget N ≤ n*(k:Int) := by
    have t := Int.mul_self_le_mul_self (show (0:Int) ≤ N by omega) (show (N:Int) ≤ 2*n by omega)
    have l : (n:Int) ≤ 12*a*k := by exact_mod_cast low
    have y := Int.mul_le_mul_of_nonneg_left l (show 0 ≤ (n:Int) by omega)
    apply Int.le_of_mul_le_mul_left _ (show (0:Int)<48*a by omega)
    grind
  have s : rsum (3*n) (fun t => 3*(a:Int)*(rsum k fun i => score n (n+i) t)) ≤
      rsum (3*n) (fun _ => n*(k:Int)) :=
    rsum_le_rsum _ fun t ht => window hn (by have := Nat.le_mul_of_pos_left k (show 0 < 6*a by omega);omega) ht up cap
  rw [rsum_mul,rsum_comm,rsum_const] at s
  have ke := Nat.le_mul_of_pos_left k (show 0 < 6*a by omega)
  have e : rsum k (fun i => rsum (3*n) (score n (n+i))) = rsum k (fun _ => budget n) :=
    rsum_congr _ fun i hi => full n (n+i) (by omega) (by omega)
  rw [e,rsum_const] at s
  push_cast at s
  apply Int.le_of_mul_le_mul_left _ (show (0:Int) < 3*k by omega)
  grind

/-- Only powers of two need to be estimated. -/
def Powers := ∀ b : Nat, 0 < b → ∃ L : Nat, ∀ j : Nat, L ≤ 2^j →
  (b:Int)*budget (2^j) ≤ ((2^j:Nat):Int)^2

theorem iff_powers : Estimate ↔ Powers := by
  constructor
  · intro h b hb
    obtain ⟨L,H⟩ := h b hb
    exact ⟨L,fun j hj => H (2^j) hj⟩
  intro h a ha
  obtain ⟨L,H⟩ := h (1728*a^3) (Nat.mul_pos (by decide) (Nat.pow_pos ha))
  refine ⟨L+6*a,fun n hn => ?_⟩
  have top : n ≤ 2^(n.log2+1) := Nat.le_of_lt (Nat.lt_log2_self)
  have bot : 2^(n.log2+1) ≤ 2*n := by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))
  apply transfer ha (by omega) top bot
  simpa only [Int.natCast_mul,Int.natCast_pow,show ((1728:Nat):Int) = 1728 by rfl] using H (n.log2+1) (by omega)

theorem joint (h : Powers) : Problem1 ∧ Problem2 := Cancellation.joint (iff_powers.mpr h)

def Diagonals := ∀ m : Nat, 0 < m → ∃ L : Nat, ∀ j : Nat, L ≤ 2^j →
  ∃ p, DiagonalTest.Pass (2^j) m p

theorem iff_diagonals : Estimate ↔ Diagonals := by
  constructor
  · intro e m hm
    obtain ⟨L,H⟩ := DiagonalTest.iff_tail.mp e m hm
    exact ⟨L,fun j hj => H (2^j) hj⟩
  intro h
  apply iff_powers.mpr
  intro a ha
  have hm := Nat.mul_pos (by decide : 0 < 18) (Nat.pow_pos (n:=2) ha)
  obtain ⟨L,H⟩ := h _ hm
  refine ⟨L+48*(18*a^2), fun j hj => ?_⟩
  obtain ⟨p,hp⟩ := H j (by omega)
  exact Progression.accuracy ha (DiagonalTest.sound hm (by omega) hp)

theorem prizes (h : Diagonals) : Problem1 ∧ Problem2 :=
  Cancellation.joint (iff_diagonals.mpr h)

end Thirty.Half

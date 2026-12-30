module
public import Thirty.Cancellation

/-!
# Finding a progression with small positive correlations
Averaging over strides in the upper half of the admissible interval suffices,
even if a fixed positive integer is required to divide the stride. Only the
positive parts enter the averaging argument.
-/
@[expose] public section
namespace Thirty.Dilate
open Ruliology.CellularAutomata Rule30SourceEnergy Radix Cancellation

def Good (n m p : Nat) : Prop :=
  0 < p ∧ m*p ≤ n ∧ ∀ j : Nat, 0 < j → j < m → (m:Int)*corr n (j*p) ≤ n

def Every : Prop := ∀ m : Nat, 0 < m → ∃ L : Nat, ∀ n ≥ L, ∃ p, Good n m p
def Often : Prop := ∀ m : Nat, 0 < m → ∀ L : Nat, ∃ n ≥ L, ∃ p, Good n m p

private def cost (n h : Nat) : Int := max 0 (corr n (h+1))

private theorem nonneg (n h : Nat) : 0 ≤ cost n h := by unfold cost; omega

/-- A fixed multiple of the stride sees each selected positive lag once. -/
private theorem thin (n d K : Nat) (hd : 0 < d) (l : Nat) :
    rsum l (fun i => cost n (d*(K+i+1)-1)) ≤ rsum (d*(K+l)) (cost n) := by
  induction l with
  | zero => exact rsum_nonneg _ (fun i _ => nonneg n i)
  | succ l ih =>
    have gap : d*(K+l) ≤ d*(K+l+1)-1 := by rw [Nat.mul_succ]; omega
    have le := Int.le_trans ih (rsum_mono_len gap (nonneg n))
    have he : d*(K+(l+1)) = d*(K+l+1)-1+1 := by
      rw [← Nat.add_assoc, Nat.mul_succ]
      omega
    rw [he,rsum_succ,rsum_succ]
    exact Int.add_le_add_right le _

private def score (n m p : Nat) : Int :=
  rsum m (fun j => cost n ((j+1)*p-1))

private theorem aggregate {n m d K : Nat} (hd : 0 < d) (reach : 2*m*d*K ≤ n) :
    rsum K (fun i => score n m (d*(K+i+1))) ≤ (m:Int)*budget n := by
  unfold score
  rw [rsum_comm,← rsum_const]
  apply rsum_le_rsum
  intro j hj
  have cap : (j+1)*d*(K+K) ≤ n := by
    have := Nat.mul_le_mul_right (d*(K+K)) (show j+1 ≤ m by omega)
    grind
  simp only [← Nat.mul_assoc]
  apply Int.le_trans (thin n ((j+1)*d) K (Nat.mul_pos (by omega) hd) K)
  apply Int.le_trans (rsum_mono_len cap (nonneg n))
  have := rsum_nonneg n (f:=cost n) (fun i _ => nonneg n i)
  change rsum n (cost n) ≤ n + 2 * rsum n (cost n)
  omega

private theorem single {n m p j : Nat} (hp : 0 < p) (hj : 0 < j) (lt : j < m) :
    corr n (j*p) ≤ score n m p := by
  have h := rsum_mono_len (f:=fun i => cost n ((i+1)*p-1)) (Nat.le_of_lt lt)
    (fun i => nonneg n _)
  rw [show j = j-1+1 from (Nat.sub_add_cancel hj).symm, rsum_succ] at h
  have pos := rsum_nonneg (j-1) (f:=fun i => cost n ((i+1)*p-1)) (fun i _ => nonneg n _)
  rw [Nat.sub_add_cancel hj] at h
  have val : cost n (j*p-1) = max 0 (corr n (j*p)) := by
    unfold cost
    rw [Nat.sub_add_cancel (Nat.mul_pos hj hp)]
  rw [val] at h
  unfold score
  omega

/-- One stride works for all the dilates. The modulus can be prescribed. -/
theorem select_stride {m d n : Nat} (hm : 0 < m) (hd : 0 < d) (large : 2*m*d ≤ n)
    (cap : ((4*d*m^3:Nat):Int)*budget n ≤ (n:Int)^2) :
    ∃ p, d ∣ p ∧ n < 2*m*p ∧ Good n m p := by
  let b := 2*m*d
  let K := n/b
  have bp : 0 < b := Nat.mul_pos (Nat.mul_pos (by decide) hm) hd
  have kp : 0 < K := (Nat.le_div_iff_mul_le bp).2 (by rw [Nat.one_mul]; exact large)
  have reach : b*K ≤ n := Nat.mul_div_le n b
  have overlap : n < b*(K+1) := by
    have := Nat.mod_add_div n b
    have := Nat.mod_lt n bp
    rw [Nat.mul_succ]
    unfold K
    omega
  have upper : n ≤ 4*d*m*K := by
    have le := Nat.mul_le_mul_left b (show K+1 ≤ K+K by omega)
    apply Nat.le_trans (Nat.le_of_lt overlap)
    apply Nat.le_trans le
    unfold b
    grind
  have bound : (m:Int)*rsum K (fun i => score n m (d*(K+i+1))) ≤ K*(n:Int) := by
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_left (aggregate hd reach) (by omega))
    have hn : (n:Int) ≤ 4*d*m*K := by exact_mod_cast upper
    have top := Int.mul_le_mul_of_nonneg_right hn (show 0 ≤ (n:Int) by omega)
    have scale : 0 < 4*(d:Int)*m := Int.mul_pos (by omega) (by omega)
    apply Int.le_of_mul_le_mul_left _ scale
    push_cast at cap
    grind
  apply Classical.byContradiction
  intro no
  have bad : rsum K (fun _ => (n:Int)+1) ≤
      rsum K (fun i => (m:Int)*score n m (d*(K+i+1))) := by
    apply rsum_le_rsum
    intro i hi
    apply Int.add_one_le_of_lt
    apply Int.lt_of_not_ge
    intro ok
    let p := d*(K+i+1)
    have hp : 0 < p := Nat.mul_pos hd (by omega)
    have lo : n < 2*m*p := by
      apply Nat.lt_of_lt_of_le overlap
      unfold p b
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    have up : m*p ≤ n := by
      apply Nat.le_trans _ reach
      unfold p b
      have := Nat.mul_le_mul_left (m*d) (show K+i+1 ≤ 2*K by omega)
      grind
    apply no
    refine ⟨p,Nat.dvd_mul_right d _,lo,hp,up,fun j hj lt => ?_⟩
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (single hp hj lt) (by omega)) ok
  rw [rsum_const,rsum_mul,Int.mul_add,Int.mul_one] at bad
  omega

theorem every (e : Cancellation.Estimate) : Every := by
  intro m hm
  obtain ⟨L, h⟩ := e (4*1*m^3) (Nat.mul_pos (by decide) (Nat.pow_pos hm))
  refine ⟨L+2*m,fun n hn => ?_⟩
  obtain ⟨p,_,_,good⟩ := select_stride hm (by decide : 0 < 1) (by omega) (h n (by omega))
  exact ⟨p,good⟩

theorem often (e : Cancellation.Dips) : Often := by
  intro m hm L
  obtain ⟨n,hn,h⟩ := e (4*1*m^3) (Nat.mul_pos (by decide) (Nat.pow_pos hm)) (L+2*m)
  obtain ⟨p,_,_,good⟩ := select_stride hm (by decide : 0 < 1) (by omega) h
  exact ⟨n,by omega,p,good⟩

end Thirty.Dilate

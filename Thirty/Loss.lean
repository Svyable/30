module
public import Thirty.Cancellation
public import Ruliology.CellularAutomata.Rule30WhiteCountGrowth

/-!
# An unconditional loss in the positive-correlation budget

A sparse minority can only make the correlation negative in short overlaps.
There the two tested intervals are disjoint, and the sum of the negative
parts is bounded by the area of an integer triangle. We apply the kit's
erosion-based lower bound on both color counts to the resulting inequality.
-/
@[expose] public section
namespace Thirty.Loss
open Ruliology.CellularAutomata Rule30Prize Rule30SourceEnergy
open Radix Repair Cancellation
open Rule30CenterRuns (whiteCount)

def minority (n : Nat) := min (blackCount n) (whiteCount n)

private theorem partition (n : Nat) : blackCount n + whiteCount n = n :=
  (Rule30CenterRuns.blackCount_add_whiteCount_and_two_sided_bounds n).1

private theorem minority_indicator (n : Nat) :
    ∃ f : Nat → Int, (∀ i, 0 ≤ f i) ∧ rsum n f = minority n ∧
      ∀ i j, 1 + (-2)*(f i + f j) ≤ z i * z j := by
  let hit := fun (b : Bool) i => if center i = b then (1:Int) else 0
  have count (b : Bool) (a : Nat) :
      rsum a (hit b) = ((if b then blackCount a else whiteCount a : Nat) : Int) := by
    induction a with
    | zero => cases b <;> rfl
    | succ a ih =>
      rw [rsum_succ, ih, blackCount_succ, Rule30CenterRuns.whiteCount_succ]
      cases b <;> cases h : center a <;> simp [hit, h]
  let b := decide (blackCount n ≤ whiteCount n)
  refine ⟨hit b, fun i => by dsimp [hit]; split <;> decide, ?_, ?_⟩
  · rw [count]
    dsimp only [b,minority]
    split <;> simp_all only [decide_eq_true_eq] <;> omega
  · intro i j
    dsimp only [hit,z]
    cases b <;> cases center i <;> cases center j <;> decide

/-- Correlation can be negative only when the overlap is shorter than
twice the minority count, under this sparsity condition. -/
theorem short_overlap (n h : Nat) (hh : h ≤ n) (hs : 8 * minority n ≤ n) :
    max 0 (-corr n h) ≤ max 0 (min ((n-h:Nat):Int) (2 * (minority n:Int) - (n-h:Nat))) := by
  obtain ⟨f,hf,tot,pair⟩ := minority_indicator n
  have lo := rsum_le_rsum (n-h) (fun i _ => pair i (i+h))
  rw [rsum_add,rsum_const,Int.mul_one,rsum_mul,rsum_add] at lo
  have move : rsum (n-h) (fun i => f (i+h)) = rsum (n-h) (fun i => f (h+i)) :=
    rsum_congr _ fun i _ => by rw [Nat.add_comm]
  rw [move] at lo
  have all := rsum_split h (n-h) f
  rw [Nat.add_sub_of_le hh, tot] at all
  have bounds := rsum_abs_le (n-h) (f:=fun i => z i * z (i+h))
    (by intro i; unfold z; split <;> split <;> decide)
  unfold corr
  by_cases halves : n-h ≤ h
  · have := rsum_mono_len halves hf
    omega
  · have := rsum_mono_len (Nat.sub_le n h) hf
    have := rsum_nonneg h (fun i _ => hf i)
    omega

private theorem reverse (n : Nat) (f : Nat → Int) :
    rsum n (fun j => f (n-(j+1))) = rsum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n+1 = 1+n by omega,rsum_split,rsum_succ,rsum_zero,Int.zero_add,
      show 1+n-1 = n by omega,Int.add_comm,show 1+n = n+1 by omega,rsum_succ n f,← ih]
    congr 1
    exact rsum_congr n fun i _ => by rw [show n+1-(1+i+1) = n-(i+1) by omega]

private def tent (m d : Nat) : Int := max 0 (min (d:Int) (2*(m:Int)-d))

private theorem area (n m : Nat) (hm : 2*m ≤ n) : rsum n (tent m) = (m:Int)^2 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hm
  rw [hr,Nat.two_mul,rsum_split,rsum_split]
  have tail : rsum r (fun i => tent m (m+m+i)) = 0 := by
    rw [← show rsum r (fun _ => 0) = 0 by simp [rsum_const]]
    exact rsum_congr r fun i _ => by unfold tent; omega
  rw [tail,Int.add_zero,← rsum_add,Int.pow_succ,Int.pow_one,← rsum_const]
  exact rsum_congr m fun i _ => by unfold tent; omega

private theorem total (n : Nat) :
    ((n:Int)-2*minority n)^2 = n + 2*rsum n (fun j => corr n (j+1)) := by
  have e := energy 1 n (by decide)
  have simple : D0 n ^ 2 = n + 2*rsum n (fun j => corr n (j+1)) := by
    simpa [rsum_succ,fold,mass,D0,Nat.mod_one] using e
  rw [← simple,sum_z]
  have := partition n
  unfold minority
  rcases Nat.le_total (blackCount n) (whiteCount n) with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h]
    rw [show (n:Int)-2*whiteCount n = -((n:Int)-2*blackCount n) by omega]
    grind

/-- With a sparse minority, clipping the negative correlations costs at
most twice the square of the minority count in the budget. -/
theorem sparse (n : Nat) (hs : 8 * minority n ≤ n) :
    budget n ≤ ((n:Int)-2*minority n)^2 + 2*(minority n:Int)^2 := by
  have bound : rsum n (fun j => max 0 (corr n (j+1))) ≤
      rsum n (fun j => corr n (j+1)) + rsum n (fun j => tent (minority n) (n-(j+1))) := by
    rw [← rsum_add]
    apply rsum_le_rsum
    intro j hj
    unfold tent
    have := short_overlap n (j+1) hj hs
    omega
  rw [reverse, area _ _ (by omega)] at bound
  rw [total]
  unfold budget
  omega

private theorem overlap_sum (n : Nat) :
    (n:Int) + 2 * rsum n (fun j => ((n-(j+1):Nat):Int)) = (n:Int)^2 := by
  rw [reverse n (fun j => (j:Int))]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rsum_succ]
    push_cast
    grind

/-- Each positive contribution costs at most the number of matching
pairs at that lag. -/
theorem matching (n : Nat) :
    2 * budget n ≤ (n:Int)^2 + ((n:Int)-2*minority n)^2 := by
  have b : 2 * rsum n (fun j => max 0 (corr n (j+1))) ≤
      rsum n (fun j => ((n-(j+1):Nat):Int)) + rsum n (fun j => corr n (j+1)) := by
    rw [← rsum_mul,← rsum_add]
    apply rsum_le_rsum
    intro j _
    unfold corr
    have := rsum_abs_le (n-(j+1)) (f:=fun i => z i * z (i+(j+1)))
      (by intro i; unfold z; split <;> split <;> decide)
    omega
  rw [total,← overlap_sum]
  unfold budget
  omega

/-- A lower bound on each color count already forces a loss near four
times that count times the prefix length. -/
theorem of_counts {n k : Nat} (hb : k ≤ blackCount n) (hw : k ≤ whiteCount n)
    (large : 24*k ≤ n) : budget n ≤ ((n:Int)-2*k)^2 + 2*(k:Int)^2 := by
  have hkm : k ≤ minority n := by unfold minority; omega
  have hmn : 2*minority n ≤ n := by have := partition n; unfold minority; omega
  by_cases small : minority n ≤ 3*k
  · have a := sparse n (by omega)
    have e := Int.mul_nonneg (show 0 ≤ (minority n:Int)-k by omega)
      (show 0 ≤ 4*(n:Int)-6*(minority n+k) by omega)
    grind
  · have a := matching n
    have e := Int.mul_nonneg (show 0 ≤ (minority n:Int)-3*k by omega)
      (show 0 ≤ (n:Int)-minority n-3*k by omega)
    have g := Int.mul_nonneg (show 0 ≤ (k:Int) by omega)
      (show 0 ≤ (n:Int)-6*k by omega)
    grind

/-- Unconditional on the Rule 30 orbit. The index j may be any integer
up to log base 8/5 of (n+19)/20 subject to the linear cutoff. -/
theorem erosion (n j : Nat) (large : 24*(j+1) ≤ n) (scale : 20*8^j ≤ 5^j*(n+19)) :
    budget n ≤ ((n:Int)-2*(j+1:Nat))^2 + 2*((j+1:Nat):Int)^2 := by
  obtain ⟨hb,hw⟩ := Rule30WhiteCountGrowth.both_colors j n (by omega) scale
  exact of_counts hb hw large

private theorem geometric (q r : Nat) :
    24*(4*q+r+1) ≤ 2^(5+3*q+r) ∧
    20*8^(4*q+r) ≤ 5^(4*q+r)*2^(5+3*q+r) := by
  induction r with
  | zero =>
    simp only [Nat.add_zero]
    induction q with
    | zero => decide
    | succ q ih =>
      rw [Nat.mul_succ 3,Nat.mul_succ 4,← Nat.add_assoc 5,Nat.pow_add 2 (5+3*q),
        Nat.pow_add 8, Nat.pow_add 5]
      rw [Nat.mul_right_comm (5^(4*q)) (5^4) (2^(5+3*q)*2^3),
        ← Nat.mul_assoc (5^(4*q)), ← Nat.mul_assoc 20]
      omega
  | succ r ih =>
    rw [← Nat.add_assoc _ r 1,← Nat.add_assoc _ r 1, Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
    rw [Nat.mul_right_comm (5^(4*q+r)) 5 (2^(5+3*q+r)*2),
      ← Nat.mul_assoc (5^(4*q+r)), ← Nat.mul_assoc 20]
    omega

/-- Explicit logarithmic saving for every prefix, using truncated subtraction. -/
theorem logarithmic (n : Nat) :
    budget n + 5*(n:Int)*((n.log2-5:Nat):Int) ≤ (n:Int)^2 := by
  by_cases low : n.log2 ≤ 5
  · rw [Nat.sub_eq_zero_of_le low, Int.natCast_zero, Int.mul_zero, Int.add_zero]
    simpa using of_counts (k:=0) (n:=n) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  let q := (n.log2-5)/3
  let r := (n.log2-5)%3
  have h : 5+3*q+r = n.log2 := by dsimp [q,r]; omega
  have hpos : n ≠ 0 := by intro e; rw [e,Nat.log2_zero] at low; omega
  have hn := Nat.log2_self_le hpos
  rw [← h] at hn
  obtain ⟨size,scale⟩ := geometric q r
  have large := Nat.le_trans size hn
  have e := erosion n (4*q+r) large
    (Nat.le_trans scale (Nat.mul_le_mul_left _ (Nat.le_trans hn (Nat.le_add_right _ _))))
  let k := 4*q+r+1
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  have step := Int.mul_nonneg (show 0 ≤ (n:Int) by omega)
    (show 0 ≤ 15*(k:Int) - 20*((n.log2-5:Nat):Int) by dsimp only [k]; omega)
  have margin := Int.mul_nonneg (show 0 ≤ (k:Int) by omega)
    (show 0 ≤ (n:Int)-24*(k:Int) by dsimp only [k]; omega)
  change budget n ≤ ((n:Int)-2*k)^2 + 2*(k:Int)^2 at e
  grind

end Thirty.Loss

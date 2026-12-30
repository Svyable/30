module

public import Ruliology.CellularAutomata.Rule30SourceEnergy

/-!
# Predicting the western edge of the centre's light cone

At each of the first n ages group the rows by the 2d cells at sites
1-d,...,d. Within each group, count the excess of white over black at site
-d. The sum of absolute excesses is the advantage of the best possible
predictor of the missing bit, measured in hits minus misses.

Rule 30 transports this advantage to a simultaneous upper bound for
predictors using the preceding d centre bits. The resulting finite bounds
hold for the actual single seed. The small-advantage hypothesis is open.
-/

@[expose] public section

namespace Thirty.EdgeBias
open Ruliology.CellularAutomata
open Rule30Jen (cell rule)
open Rule30Prize (center blackCount Problem1 Problem2)
open Rule30SourceEnergy (rsum rsum_zero rsum_succ rsum_const rsum_mul rsum_split
  rsum_comm rsum_congr rsum_le_rsum rsum_nonneg rsum_abs_le D0 sum_z z)

/-- The binary code for a horizontal interval, first site least significant. -/
def code (t : Nat) (x : Int) : Nat → Nat
  | 0 => 0
  | k+1 => (cell t x).toNat + 2 * code t (x+1) k

theorem code_lt (t : Nat) (x : Int) (k : Nat) : code t x k < 2^k := by
  induction k generalizing x with
  | zero => simp [code]
  | succ k ih =>
    have := ih (x+1)
    rw [code, Nat.pow_succ]
    cases cell t x <;> simp <;> omega

theorem code_inj {s t : Nat} {x : Int} {k : Nat} (h : code s x k = code t x k)
    (y : Int) (lo : x ≤ y) (hi : y < x + k) : cell s y = cell t y := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rw [code, code] at h
    have parts : cell s x = cell t x ∧ code s (x+1) k = code t (x+1) k := by
      revert h; cases cell s x <;> cases cell t x <;> simp <;> omega
    by_cases he : x = y
    · subst y; exact parts.1
    · exact ih parts.2 (by omega) (by omega)

/-- Position −d is omitted. All other sites of the radius-d cone are included. -/
def context (d t : Nat) := code t (1 - (d : Int)) (2*d)

private theorem shrink {d s t : Nat} (h : context d s = context d t) (j : Nat)
    (x : Int) (lo : 1 - (d : Int) + j ≤ x) (hi : x + j ≤ d) :
    cell (s+j) x = cell (t+j) x := by
  induction j generalizing x with
  | zero => exact code_inj (k := 2*d) (x := 1 - (d : Int)) h _ (by omega) (by omega)
  | succ j ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, cell, cell]
    rw [ih (x-1) (by omega) (by omega), ih x (by omega) (by omega),
      ih (x+1) (by omega) (by omega)]

/-- In a single group the preceding d centre readings agree. -/
theorem same_past {d s t : Nat} (h : context d s = context d t) (j : Nat) (hj : j < d) :
    center (s+j) = center (t+j) :=
  shrink h j 0 (by omega) (by omega)

/-- In a single group the next centre readings differ exactly when the
missing bits differ. No hypothesis on the other cells is needed. -/
theorem same_tip_iff {d s t : Nat} (h : context d s = context d t) :
    center (s+d) = center (t+d) ↔ cell s (-(d : Int)) = cell t (-(d : Int)) := by
  have line : ∀ j, j ≤ d →
      (cell (s+j) ((j : Int)-d) = cell (t+j) ((j : Int)-d) ↔
        cell s (-(d : Int)) = cell t (-(d : Int))) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      let x := ((j+1:Nat):Int)-d
      have tip : x-1 = (j:Int)-d := by dsimp [x]; omega
      change cell (s+(j+1)) x = cell (t+(j+1)) x ↔ _
      rw [← Nat.add_assoc, ← Nat.add_assoc, cell, cell, tip,
        shrink h j x (by dsimp [x];omega) (by dsimp [x];omega),
        shrink h j (x+1) (by dsimp [x];omega) (by dsimp [x];omega), ← ih (by omega)]
      exact (show ∀ a b c e, rule a c e = rule b c e ↔ a = b by decide) _ _ _ _
  simpa [center] using line d (Nat.le_refl d)

def sign (b : Bool) : Int := if b then -1 else 1

def skew (d n v : Nat) : Int :=
  rsum n fun t => if context d t = v then sign (cell t (-(d : Int))) else 0

/-- Sum of absolute count differences by horizontal group. -/
def advantage (d n : Nat) : Int :=
  rsum (2^(2*d)) fun v => (skew d n v).natAbs

private theorem single (v : Nat) (a : Int) (m : Nat) :
    rsum m (fun i => if v = i then a else 0) = if v < m then a else 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [rsum_succ,ih]; grind

private theorem regroup (d n : Nat) (f : Nat → Int) :
    rsum n f = rsum (2^(2*d)) (fun v => rsum n fun t => if context d t = v then f t else 0) := by
  rw [rsum_comm]
  apply rsum_congr
  intro t _
  rw [single, context, ite_eq_left (code_lt _ _ _)]

/-- A sign or a selective abstention based on the past d centre readings.
A positive prediction favours white, a negative one black. -/
def Strategy (d : Nat) (f : Nat → Int) : Prop :=
  (∀ t, -1 ≤ f t ∧ f t ≤ 1) ∧
  ∀ s t, (∀ j, j < d → center (s+j) = center (t+j)) → f s = f t

/-- A predictor can also see the entire open horizontal context. -/
def Local (d : Nat) (f : Nat → Int) : Prop :=
  (∀ t, -1 ≤ f t ∧ f t ≤ 1) ∧
  ∀ s t, context d s = context d t → f s = f t

private theorem bucket (d n v : Nat) {f : Nat → Int} (hf : Local d f) :
    rsum n (fun t => if context d t = v then f t * sign (center (t+d)) else 0) ≤
      (skew d n v).natAbs := by
  by_cases existsV : ∃ t, context d t = v
  · obtain ⟨s, hs⟩ := existsV
    let c := f s * sign (center (s+d)) * sign (cell s (-(d : Int)))
    have unit : -1 ≤ c ∧ c ≤ 1 := by
      have := hf.1 s
      dsimp [c,sign]
      cases center (s+d) <;> cases cell s (-(d:Int)) <;> simp <;> omega
    have mul : rsum n (fun t => if context d t = v then f t * sign (center (t+d)) else 0)
        = c * skew d n v := by
      unfold skew
      rw [← rsum_mul]
      apply rsum_congr
      intro t _
      by_cases hv : context d t = v
      · have eq := hv.trans hs.symm
        rw [ite_eq_left hv, ite_eq_left hv, hf.2 t s eq]
        dsimp [c]
        have bool : ∀ a b u w : Bool, (a=b ↔ u=w) → ∀ x : Int,
            x*sign a = x*sign b*sign w*sign u := by
          intro a b u w
          cases a <;> cases b <;> cases u <;> cases w <;> simp [sign]
        exact bool _ _ _ _ (same_tip_iff eq) _
      · simp [hv]
    rw [mul]
    rcases (show c = -1 ∨ c = 0 ∨ c = 1 by omega) with h|h|h <;> rw [h] <;> simp <;> omega
  · have h : ∀ t, context d t ≠ v := fun t ht => existsV ⟨t,ht⟩
    simp [h,rsum_const]

theorem local_bound (d n : Nat) {f : Nat → Int} (hf : Local d f) :
    rsum n (fun t => f t * sign (center (t+d))) ≤ advantage d n := by
  rw [regroup d]
  exact rsum_le_rsum _ fun v _ => bucket d n v hf

/-- Uniform bound over all strategies including nonlinear ones. -/
theorem prediction_bound (d n : Nat) {f : Nat → Int} (hf : Strategy d f) :
    rsum n (fun t => f t * sign (center (t+d))) ≤ advantage d n :=
  local_bound d n ⟨hf.1, fun s t eq => hf.2 s t (same_past eq)⟩

private theorem unit (b : Bool) : -1 ≤ sign b ∧ sign b ≤ 1 := by cases b <;> decide

/-- A period fitting from T on with length at most d costs at most T
mistakes by a predictor of the missing horizontal bit. -/
theorem period_bound {d p T : Nat} (hp : 0 < p) (hd : p ≤ d)
    (per : ∀ t, T ≤ t → center (t+p) = center t) (n : Nat) :
    (n:Int) - 2*T ≤ advantage d n := by
  let f := fun t => sign (center (t+(d-p)))
  have hf : Strategy d f := ⟨fun t => unit _, fun s t eq => congrArg sign (eq _ (by omega))⟩
  apply Int.le_trans _ (prediction_bound d n hf)
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [rsum_succ]
    push_cast
    by_cases late : T ≤ n
    · have he : center (n+d) = center (n+(d-p)) := by
        rw [show n + d = n + (d-p) + p by omega, per _ (by omega)]
      rw [he]
      have sq : f n * sign (center (n+(d-p))) = 1 := by
        unfold f; cases center (n+(d-p)) <;> decide
      rw [sq]
      omega
    · have lim := rsum_abs_le (n+1)
        (f := fun t => f t * sign (center (t+d))) (by
          intro t; unfold f
          cases center (t+(d-p)) <;> cases center (t+d) <;> decide)
      rw [rsum_succ] at lim
      omega

/-- At each depth, only an unbounded number of mistakes is needed. -/
theorem problem1_of_misses
    (h : ∀ p T : Nat, 0 < p → ∃ d n, p ≤ d ∧ advantage d n < (n:Int) - 2*T) :
    Problem1 := by
  rintro ⟨T,p,hp,per⟩
  obtain ⟨d,n,hd,score⟩ := h p T hp
  exact Int.not_lt_of_ge (period_bound hp hd per n) score

/-- A second P1 route. One late pair in one group with opposite
missing bits suffices for each depth, even at different phases. -/
theorem problem1_of_twins
    (h : ∀ p T : Nat, 0 < p → ∃ d s t, p ≤ d ∧ T ≤ s ∧ T ≤ t ∧
      context d s = context d t ∧ cell s (-(d:Int)) ≠ cell t (-(d:Int))) : Problem1 := by
  rintro ⟨T,p,hp,per⟩
  obtain ⟨d,s,t,hd,hs,ht,eq,ne⟩ := h p T hp
  apply ne
  apply (same_tip_iff eq).mp
  rw [show s+d=s+(d-p)+p by omega,show t+d=t+(d-p)+p by omega,
    per _ (by omega), per _ (by omega)]
  exact same_past eq _ (by omega)

private theorem move {g : Nat → Int} (hg : ∀ t, -1 ≤ g t ∧ g t ≤ 1) (s n : Nat) :
    rsum n g ≤ rsum n (fun t => g (t+s)) + 2*s := by
  have h := rsum_split n s g
  rw [Nat.add_comm, rsum_split, show (fun i => g (s+i)) = (fun t => g (t+s)) by
    funext i; rw [Nat.add_comm]] at h
  have := rsum_abs_le s hg
  have := rsum_abs_le s (f := fun t => g (n+t)) (fun t => hg _)
  omega

/-- A length-k word read from a stream u. -/
def matchesAt (u : Nat → Bool) (t : Nat) : Nat → Bool
  | 0 => true
  | k+1 => matchesAt u t k && (center (t+k) == u k)

theorem matches_iff (u : Nat → Bool) (t k : Nat) :
    matchesAt u t k = true ↔ ∀ j, j < k → center (t+j) = u j := by
  induction k with
  | zero => simp [matchesAt]
  | succ k ih =>
    rw [matchesAt, Bool.and_eq_true, ih, beq_iff_eq]
    constructor
    · rintro ⟨h,last⟩ j hj
      by_cases he : j=k
      · rwa [he]
      · exact h j (by omega)
    · exact fun h => ⟨fun j hj => h j (by omega), h k (by omega)⟩

/-- Number of occurrences starting at ages 0 through n−1. -/
def occurrences (u : Nat → Bool) (k n : Nat) : Int :=
  rsum n fun t => if matchesAt u t k then 1 else 0

private theorem rsum_sub (n : Nat) (f g : Nat → Int) :
    rsum n (fun i => f i - g i) = rsum n f - rsum n g := by
  induction n with
  | zero => simp
  | succ n ih => rw [rsum_succ,rsum_succ,rsum_succ,ih]; omega

private theorem split_count (u : Nat → Bool) (k n : Nat) :
    rsum n (fun t => (if matchesAt u t k then sign (u k) else 0) * sign (center (t+k))) =
    2*occurrences u (k+1) n - occurrences u k n := by
  unfold occurrences
  rw [← rsum_mul, ← rsum_sub]
  apply rsum_congr
  intro t _
  rw [matchesAt]
  cases matchesAt u t k <;> cases center (t+k) <;> cases u k <;> decide

/-- Conditional bias of either one-bit extension of any length-k prefix. -/
theorem extension_bias {d k : Nat} (hk : k ≤ d) (u : Nat → Bool) (n : Nat) :
    ((2*occurrences u (k+1) n - occurrences u k n).natAbs:Int) ≤
      advantage d n + 2*(d-k : Int) := by
  let s := d-k
  let f := fun t => if matchesAt u t k then sign (u k) else (0 : Int)
  let g := fun t => f t * sign (center (t+k))
  have unitG : ∀ t, -1 ≤ g t ∧ g t ≤ 1 := by
    intro t
    unfold g f
    cases matchesAt u t k <;> cases center (t+k) <;> cases u k <;> decide
  have hf : Strategy d (fun t => f (t+s)) := by
    constructor
    · intro t; dsimp only [f]
      cases matchesAt u (t+s) k <;> cases u k <;> decide
    · intro a b past
      have eq : matchesAt u (a+s) k = true ↔ matchesAt u (b+s) k = true := by
        rw [matches_iff, matches_iff]
        have H (j : Nat) (hj : j < k) : center (a+s+j) = center (b+s+j) := by
          rw [Nat.add_assoc,Nat.add_assoc]
          exact past _ (by dsimp [s]; omega)
        exact ⟨fun ha j hj => (H j hj).symm.trans (ha j hj),
          fun hb j hj => (H j hj).trans (hb j hj)⟩
      simp only [f,eq]
  have hf' : Strategy d (fun t => -f (t+s)) :=
    ⟨fun t => by have h := hf.1 t; dsimp only at h ⊢; omega, fun a b h => congrArg (fun x : Int => -x) (hf.2 a b h)⟩
  have adj : ∀ t, g (t+s) = f (t+s)*sign (center (t+d)) := by
    intro t
    unfold g
    rw [show t+s+k=t+d by dsimp [s];omega]
  have pos := move unitG s n
  have neg := move (g := fun t => -g t) (fun t => by have := unitG t; omega) s n
  have negSum (v : Nat → Int) : rsum n (fun t => -v t) = -rsum n v := by
    simpa using rsum_mul n (-1) v
  rw [negSum, negSum] at neg
  have up := prediction_bound d n hf
  have dn := prediction_bound d n hf'
  simp only [Int.neg_mul, negSum] at dn
  simp only [adj] at pos neg
  have res : rsum n g = 2*occurrences u (k+1) n - occurrences u k n := split_count _ _ _
  dsimp [s] at *
  omega

/-- Every length-k block frequency is controlled by the same score.
Starts are counted even if the block extends past n. -/
theorem frequency_bound {d k : Nat} (hk : k ≤ d+1) (u : Nat → Bool) (n : Nat) :
    (((2:Int)^k * occurrences u k n - n).natAbs:Int) ≤
      ((2:Int)^k - 1)*(advantage d n + 2*d) := by
  induction k with
  | zero => simp [occurrences,matchesAt,rsum_const]
  | succ k ih =>
    have prev := ih (by omega)
    have e := extension_bias (d := d) (k := k) (by omega) u n
    have he : ((2*occurrences u (k+1) n - occurrences u k n).natAbs:Int) ≤
        advantage d n + 2*d := by omega
    have hp : 0 ≤ (2:Int)^k := Int.pow_nonneg (by decide)
    have hi := Int.mul_le_mul_of_nonneg_left he hp
    have eq : (2:Int)^(k+1)*occurrences u (k+1) n - n =
        (2:Int)^k*(2*occurrences u (k+1) n - occurrences u k n) +
        ((2:Int)^k*occurrences u k n - n) := by rw [Int.pow_succ]; grind
    have eq' : ((2:Int)^(k+1) - 1)*(advantage d n + 2*d) =
        (2:Int)^k*(advantage d n + 2*d) + ((2:Int)^k-1)*(advantage d n + 2*d) := by
      rw [Int.pow_succ]; grind
    rw [eq,eq']
    have absprod : ((((2:Int)^k)*(2*occurrences u (k+1) n - occurrences u k n)).natAbs:Int) ≤
        (2:Int)^k*(advantage d n + 2*d) := by
      rw [Int.natAbs_mul, Int.natCast_mul, Int.natAbs_of_nonneg hp]; exact hi
    omega

/-- Finite estimate for the exact official discrepancy. -/
theorem balance_bound (d n : Nat) :
    ((2*(blackCount n:Int)-n).natAbs:Int) ≤ advantage d n + 2*d := by
  have h := frequency_bound (d := d) (k := 1) (by omega) (fun _ => true) n
  have eq : occurrences (fun _ => true) 1 n = (blackCount n:Int) := by
    clear h
    induction n with
    | zero => simp [occurrences,blackCount]
    | succ n ih =>
      unfold occurrences at *
      rw [rsum_succ, ih, Rule30SourceEnergy.blackCount_succ]
      simp [matchesAt]
      cases center n <;> simp
  rw [eq] at h
  simpa using h

/-- One horizontal count test for both prizes. Depth can grow as slowly
as needed. Its cost in the numerator includes both endpoints. -/
def SmallAdvantage : Prop :=
  ∀ k p : Nat, 0 < k → ∃ N, ∀ n : Nat, N ≤ n → ∃ d, p ≤ d ∧
    (k : Int) * (advantage d n + 2*d) ≤ n

theorem both_of_small (h : SmallAdvantage) : Problem1 ∧ Problem2 := by
  constructor
  · apply problem1_of_misses
    intro p T _
    obtain ⟨N, bound⟩ := h 2 p (by decide)
    obtain ⟨d, hd, lim⟩ := bound (N+4*T+1) (by omega)
    exact ⟨d,N+4*T+1,hd,by omega⟩
  · intro k hk
    obtain ⟨N, bound⟩ := h k 0 hk
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨d, _, lim⟩ := bound n hn
    have hs := Int.mul_le_mul_of_nonneg_left (balance_bound d n) (show 0 ≤ (k:Int) by omega)
    rw [← Int.natCast_mul] at hs
    omega

/-- The same hypothesis gives all finite word frequencies, simultaneously
for every word of a fixed length. -/
theorem normal_of_small (h : SmallAdvantage) (w k : Nat) (hk : 0 < k) :
    ∃ N, ∀ n : Nat, N ≤ n → ∀ u : Nat → Bool,
      k * ((2:Int)^w * occurrences u w n - n).natAbs ≤ n := by
  obtain ⟨N, bound⟩ := h (k*2^w) w (Nat.mul_pos hk (Nat.two_pow_pos w))
  refine ⟨N, fun n hn u => ?_⟩
  obtain ⟨d, hd, lim⟩ := bound n hn
  have low : 0 ≤ advantage d n := rsum_nonneg _ (fun _ _ => by omega)
  have hs := Int.mul_le_mul_of_nonneg_left
    (frequency_bound (k := w) (d := d) (by omega) u n) (show 0 ≤ (k:Int) by omega)
  have hs' : (k:Int)*(((2:Int)^w-1)*(advantage d n+2*d)) ≤ n := by
    push_cast at lim
    have := Int.mul_nonneg (show 0 ≤ (k:Int) by omega) (show 0 ≤ advantage d n + 2*d by omega)
    grind
  rw [← Int.natCast_mul] at hs
  omega


/-- Unbounded depth suffices without a lower bound on the ages. -/
theorem problem1_of_unbounded_twins
    (h : ∀ D : Nat, ∃ d s t, D ≤ d ∧ context d s = context d t ∧
      cell s (-(d:Int)) ≠ cell t (-(d:Int))) : Problem1 := by
  rintro ⟨T,p,hp,per⟩
  obtain ⟨d,s,t,hd,eq,ne⟩ := h (T+p)
  apply ne
  apply (same_tip_iff eq).mp
  rw [show s+d=s+(d-p)+p by omega,show t+d=t+(d-p)+p by omega,
    per _ (by omega), per _ (by omega)]
  exact same_past eq _ (by omega)

/-- The bound for predictors using the full open context is attained.
Choose the majority missing bit in each group, then transport it to the tip. -/
theorem local_optimum (d n : Nat) : ∃ f, Local d f ∧
    rsum n (fun t => f t * sign (center (t+d))) = advantage d n := by
  let vote := fun v => if 0 ≤ skew d n v then (1:Int) else -1
  let f := fun t => vote (context d t) * sign (cell t (-(d:Int))) * sign (center (t+d))
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro t
    dsimp only [f, vote]
    cases cell t (-(d:Int)) <;> cases center (t+d) <;> split <;> decide
  · intro s t eq
    dsimp only [f]
    rw [eq]
    have bool : ∀ a b u w : Bool, (a=b ↔ u=w) → ∀ x : Int,
        x * sign u * sign a = x * sign w * sign b := by
      intro a b u w
      cases a <;> cases b <;> cases u <;> cases w <;> simp [sign]
    exact bool _ _ _ _ (same_tip_iff eq) _
  · rw [regroup d]
    apply rsum_congr
    intro v _
    have eq : ((skew d n v).natAbs:Int) = vote v * skew d n v := by
      dsimp only [vote]
      split <;> simp <;> omega
    rw [eq, skew, ← rsum_mul]
    apply rsum_congr
    intro t _
    by_cases h : context d t = v
    · dsimp only [f]
      rw [h,ite_eq_left rfl, ite_eq_left rfl]
      cases center (t+d) <;> simp [sign]
    · simp [h]

private theorem code_congr {s t : Nat} {x : Int} {k : Nat}
    (eq : ∀ y : Int, x ≤ y → y < x+k → cell s y = cell t y) :
    code s x k = code t x k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [code,code,eq x (by omega) (by omega),ih (x:=x+1) (fun y hy hy' => eq y (by omega) (by omega))]

/-- Controlling a deep cone also controls every shallower one. The
endpoint-corrected score is monotone in d. -/
theorem depth_mono {d e : Nat} (h : d ≤ e) (n : Nat) :
    advantage d n + 2*d ≤ advantage e n + 2*e := by
  obtain ⟨f,hf,score⟩ := local_optimum d n
  let r := e-d
  have loc : Local e (fun t => f (t+r)) := by
    refine ⟨fun t => hf.1 _, ?_⟩
    intro s t he
    apply hf.2
    apply code_congr
    exact fun y hy hy' => shrink he r y (by dsimp [r];omega) (by dsimp [r];omega)
  have moved := move (g:=fun t => f t*sign (center (t+d))) (fun t => by
    have := hf.1 t
    cases center (t+d) <;> simp [sign] <;> omega) r n
  have upper := local_bound e n loc
  rw [score] at moved
  simp only [Nat.add_assoc,show r+d=e by dsimp [r];omega] at moved
  dsimp only [r] at moved upper
  omega

end Thirty.EdgeBias

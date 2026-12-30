module

public import Thirty.GateDrift
import all Thirty.GateDrift
import Thirty.EqualityGraph

/-!
# A uniform linear gap for both gate potentials

At fixed rank, a stretch of equality forces one of two 29-periodic
sample words. The eastern strip excludes 1891 consecutive samples of
either word, in every phase. Each such interval therefore gains at least
one unit, uniformly in the starting time. The phases also fix the meter
residue modulo four on every equality edge. This yields a four-unit gain
in 1897 observations and a fixed window obstruction.
-/

@[expose] public section

namespace Thirty.GateDrift

open Ruliology.CellularAutomata Rule30Jen

private theorem no_pattern {S : Nat} (h : Stripe S) (r p : Nat) (hp : p < 29) :
    ¬ ∀ k, k < 1891 → sample S k = pattern r ((p+k)%29) := by
  let row (t i : Nat) := cell (S+t) i
  have law (t i : Nat) :
      row (t+1) (i+1) = bne (row t i) (row t (i+1) || row t (i+2)) := by
    unfold row
    rw [← Nat.add_assoc, cell, show ((i+1:Nat):Int)-1 = (i:Int) by omega,
      show ((i+1:Nat):Int)+1 = ((i+2:Nat):Int) by omega]
    rfl
  have alt (t : Nat) : row t 0 = decide (t%2 = 1) := by
    unfold row
    obtain ⟨k,rfl|rfl⟩ : ∃ k, t = 2*k ∨ t = 2*k+1 := ⟨t/2,by omega⟩
    · rw [decide_eq_false (by omega)]
      exact (h k).1
    · rw [decide_eq_true (by omega)]
      exact (h k).2
  intro read
  apply Thirty.EqualityGraph.missing row (decide (r%2 ≠ 1)) p hp law alt
  intro k fit
  change sample S k = _
  rw [read k fit]
  by_cases low : r%2 = 1 <;> simp [pattern,low]

private theorem strict_block {S r : Nat} {x : Nat → Nat}
    (flow : ∀ k, x k < 662 ∧ rank (x k) = r ∧
      edgeOK (x k) (x (k+1)) (sample S k) = true)
    (h : Stripe S) (k : Nat) :
    meter S r x k < meter S r x (k+1891) := by
  have mono (a b : Nat) (lt : a ≤ b) : meter S r x a ≤ meter S r x b := by
    induction b with
    | zero => rw [show a = 0 by omega]; exact Int.le_refl _
    | succ b ih =>
      by_cases p : a = b+1
      · rw [p]; exact Int.le_refl _
      exact Int.le_trans (ih (by omega)) (metered flow b).1
  apply Int.lt_of_not_ge
  intro flat
  have tight (i : Nat) (fit : i < 1891) :
      phase (x (k+i+1)) = (phase (x (k+i))+1)%29 ∧
      sample S (k+i) = pattern r (phase (x (k+i))) := by
    apply (metered flow (k+i)).2
    exact Int.le_antisymm (metered flow (k+i)).1
      (Int.le_trans (mono _ _ (by omega)) (Int.le_trans flat (mono _ _ (by omega))))
  have spin (i : Nat) (fit : i < 1891) : phase (x (k+i)) = (phase (x k)+i)%29 := by
    induction i with
    | zero => exact (Nat.mod_eq_of_lt (bounds (flow k).1).2).symm
    | succ i ih =>
      rw [← Nat.add_assoc k i 1,(tight i (by omega)).1,ih (by omega)]
      omega
  apply no_pattern (shift h k) r (phase (x k)) (bounds (flow k).1).2
  intro i hi
  have eq : sample (S+2*k) i = sample S (k+i) := by
    unfold sample
    rw [show S+2*k+2*i = S+2*(k+i) by omega]
  rw [eq,(tight i hi).2,spin i hi]

/-! The data carry more information than monotonicity.
On a flat edge the meter belongs to a fixed residue modulo four. -/

private noncomputable def congruent (i : Nat) : Bool :=
  (phase i == 0) || (pot i % 4 == if rank i % 2 = 1 then 0 else 3)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem labels_ok : (List.range 662).all congruent = true := by decide +kernel

private theorem fixed_residue {S r : Nat} {x : Nat → Nat}
    (flow : ∀ k, x k < 662 ∧ rank (x k) = r ∧
      edgeOK (x k) (x (k+1)) (sample S k) = true) (i : Nat)
    (eq : meter S r x i = meter S r x (i+1)) :
    meter S r x i % 4 = if r%2 = 1 then 0 else 1 := by
  have at_phase (j : Nat) (nz : phase (x j) ≠ 0) :
      meter S r x j % 4 = if r%2 = 1 then 0 else 1 := by
    have b := List.all_eq_true.mp labels_ok (x j) (List.mem_range.mpr (flow j).1)
    simp only [congruent,Bool.or_eq_true,beq_iff_eq,(flow j).2.1] at b
    have p := b.resolve_left nz
    unfold meter
    by_cases low : r%2 = 1 <;> simp only [low,ite_true,ite_false] at p ⊢ <;> omega
  by_cases hz : phase (x i) = 0
  · rw [eq]
    apply at_phase
    rw [((metered flow i).2 eq).1,hz]
    decide
  exact at_phase i hz

/-- Each end has a flat edge among four consecutive edges unless the
gain is already four. Two such edges enclose at least 1891 steps.
Their levels differ strictly and are congruent modulo four. -/
private theorem jump_four (f : Nat → Int) (R : Int)
    (step : ∀ i, f i ≤ f (i+1))
    (jump : ∀ i, f i < f (i+1891))
    (res : ∀ i, f i = f (i+1) → f i % 4 = R) (k : Nat) :
    f k + 4 ≤ f (k+1897) := by
  have mono (a b : Nat) (lt : a ≤ b) : f a ≤ f b := by
    induction b with
    | zero => rw [show a = 0 by omega]; exact Int.le_refl _
    | succ b ih =>
      by_cases h : a = b+1
      · rw [h]; exact Int.le_refl _
      exact Int.le_trans (ih (by omega)) (step b)
  apply Classical.byContradiction
  intro bad
  have flat (s : Nat) (lo : k ≤ s) (hi : s+4 ≤ k+1897) :
      ∃ i, s ≤ i ∧ i ≤ s+3 ∧ f i = f (i+1) := by
    by_cases a : f s = f (s+1)
    · exact ⟨s,by omega,by omega,a⟩
    by_cases b : f (s+1) = f (s+2)
    · exact ⟨s+1,by omega,by omega,b⟩
    by_cases c : f (s+2) = f (s+3)
    · exact ⟨s+2,by omega,by omega,c⟩
    refine ⟨s+3,by omega,by omega,?_⟩
    change f (s+3) = f (s+4)
    have := mono k s lo
    have := mono (s+4) (k+1897) hi
    have := step s
    have : f (s+1) ≤ f (s+2) := step (s+1)
    have : f (s+2) ≤ f (s+3) := step (s+2)
    have : f (s+3) ≤ f (s+4) := step (s+3)
    omega
  obtain ⟨i,a,b,e⟩ := flat k (by omega) (by omega)
  obtain ⟨j,c,d,h⟩ := flat (k+1893) (by omega) (by omega)
  have := mono k i a
  have := mono j (k+1897) (by omega)
  have := jump i
  have := mono (i+1891) (j+1) (by omega)
  have := res i e
  have := res j h
  omega

private theorem linear_drift {S r : Nat} {x : Nat → Nat}
    (flow : ∀ k, x k < 662 ∧ rank (x k) = r ∧
      edgeOK (x k) (x (k+1)) (sample S k) = true)
    (h : Stripe S) (n : Nat) :
    costSum S r n + 4*(n/1897) ≤ paySum S r n + 215 := by
  let f := meter S r x
  have gain (m : Nat) : f 0 + 4*(m/1897:Nat) ≤ f m := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases hm : 1897 ≤ m
      · have a := ih (m-1897) (by omega)
        have b : f (m-1897) + 4 ≤ f m := by
          simpa only [Nat.sub_add_cancel hm] using
            jump_four f _ (fun k => (metered flow k).1) (strict_block flow h)
              (fixed_residue flow) (m-1897)
        omega
      · cases m with
        | zero => simp
        | succ m =>
          have a := ih m (by omega)
          have b : f m ≤ f (m+1) := (metered flow m).1
          omega
  have g := gain n
  have p := (bounds (flow 0).1).1
  simp only [f,meter,K] at g
  unfold costSum paySum
  split at g <;> rename_i side <;> simp only [side,ite_true,ite_false] <;> omega

/-- A period-two tail forces a fixed sign and a linear separation from
7/29, uniformly over all later white starts. -/
private theorem raw_gap {T : Nat}
    (hp : ∀ t, T ≤ t → Rule30Prize.center (t+2) = Rule30Prize.center t) :
    ∃ S ≥ T, Stripe S ∧
      ((∀ j n, 116*K (S+2*j) n + 4*(n/1897) ≤ 28*n + 215) ∨
       (∀ j n, 28*n + 4*(n/1897) ≤ 116*K (S+2*j) n + 215)) := by
  obtain ⟨A,late,h⟩ := normalize hp
  obtain ⟨x,live⟩ := path h
  have falling (i : Nat) (_ : 0 ≤ i) : rank (x (i+1)) ≤ rank (x i) := by
    have a := (live i).2
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp a).1
  obtain ⟨m,_,flat⟩ := Rule30StripCertificates.antitone_eventually_const
    (fun i => rank (x i)) 0 falling
  let S := A+2*m
  have stripe : Stripe S := shift h m
  refine ⟨S,by unfold S; omega,stripe,?_⟩
  have gap (j n : Nat) : costSum (S+2*j) (rank (x m)) n + 4*(n/1897) ≤
      paySum (S+2*j) (rank (x m)) n + 215 := by
    apply linear_drift (x:=fun i => x (m+j+i)) (h:=shift stripe j)
    intro k
    have a : sample (S+2*j) k = sample A (m+j+k) := by
      unfold sample
      rw [show S+2*j+2*k = A+2*(m+j+k) by unfold S; omega]
    rw [a,← Nat.add_assoc (m+j) k 1]
    exact ⟨(live _).1,flat _ (by omega),(live _).2⟩
  by_cases low : rank (x m)%2 = 1
  · left; simpa only [costSum,paySum,low,ite_true] using gap
  · right; simpa only [costSum,paySum,low,ite_false] using gap

/-- The gap grows by one unit of the unscaled discrepancy every
1897 observations. The branch and overhead are uniform on the tail. -/
theorem linear_dichotomy {T : Nat}
    (hp : ∀ t, T ≤ t → Rule30Prize.center (t+2) = Rule30Prize.center t) :
    ∃ S ≥ T, Stripe S ∧
      ((∀ j n, 29*K (S+2*j) n + n/1897 ≤ 7*n + 53) ∨
       (∀ j n, 7*n + n/1897 ≤ 29*K (S+2*j) n + 53)) := by
  obtain ⟨S,late,stripe,side⟩ := raw_gap hp
  refine ⟨S,late,stripe,?_⟩
  rcases side with low|high
  · left
    intro j n
    have := low j n
    omega
  · right
    intro j n
    have := high j n
    omega

/-- Two families of arbitrarily late white starts can rule out both
branches, even if neither family crosses the line of slope 7/29. -/
theorem exclude_band
    (above : ∀ A, ∃ S ≥ A, cell S 0 = false ∧ ∃ n, 7*n+54 ≤ 29*K S n + n/1897)
    (below : ∀ A, ∃ S ≥ A, cell S 0 = false ∧ ∃ n, 29*K S n + 54 ≤ 7*n + n/1897) :
    ¬ ∃ T, ∀ t, T ≤ t → Rule30Prize.center (t+2) = Rule30Prize.center t := by
  rintro ⟨T,hp⟩
  obtain ⟨S,_,stripe,side⟩ := linear_dichotomy hp
  have even (B : Nat) (late : S ≤ B) (white : cell B 0 = false) :
      B = S+2*((B-S)/2) := by
    apply Classical.byContradiction
    intro h
    have e := (stripe ((B-S)/2)).2
    rw [show S+2*((B-S)/2)+1=B by omega,white] at e
    contradiction
  rcases side with low|high
  · obtain ⟨B,late,white,n,step⟩ := above S
    rw [even B late white] at step
    have := low ((B-S)/2) n
    omega
  · obtain ⟨B,late,white,n,step⟩ := below S
    rw [even B late white] at step
    have := high ((B-S)/2) n
    omega

/-- One sufficiently close window per cutoff already excludes period two.
For example, any exact return to 7/29 after at least 102438 pairs fits. -/
theorem exclude_close
    (close : ∀ A, ∃ S ≥ A, cell S 0 = false ∧ ∃ n,
      (29*K S n : Int) - 7*n ≤ (n/1897 : Nat) - (54:Int) ∧
      7*(n:Int) - 29*K S n ≤ (n/1897 : Nat) - (54:Int)) :
    ¬ ∃ T, ∀ t, T ≤ t → Rule30Prize.center (t+2) = Rule30Prize.center t := by
  apply exclude_band
  · intro A
    obtain ⟨S,late,w,n,_,b⟩ := close A
    exact ⟨S,late,w,n,by omega⟩
  · intro A
    obtain ⟨S,late,w,n,a,_⟩ := close A
    exact ⟨S,late,w,n,by omega⟩

/-- A single fixed window length now suffices. -/
theorem exclude_fixed
    (hits : ∀ A, ∃ S ≥ A, cell S 0 = false ∧ K S 102457 = 24731) :
    ¬ ∃ T, ∀ t, T ≤ t → Rule30Prize.center (t+2) = Rule30Prize.center t := by
  apply exclude_close
  intro A
  obtain ⟨S,late,w,k⟩ := hits A
  refine ⟨S,late,w,102457,?_⟩
  rw [k]
  decide

end Thirty.GateDrift

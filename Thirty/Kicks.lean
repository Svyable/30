module

public import Ruliology.CellularAutomata.Rule30QuantitativeMaskedJen

/-!
# Lag-two OR-mask defects beside an alternating column

Sample the eastern neighbour at white ticks, starting with a white tick.
These samples are the kicks of the alternating-column literature. The spacing
constraints (no 11, no 00000) are known, for example from the kit's
`Rule30PeriodTwoWidth5`. A three-cell countdown proves them here directly,
with no waiting time. A five-sample potential then charges discrepancies at
lags 5 and 2 to the two margins of the lag-1 discrepancy count. The kit's
quantitative masked Jen theorem makes *both* margins grow logarithmically
when the configuration has a leftmost black cell.

All statements concerning a periodic centre are conditional.
-/

@[expose] public section

namespace Thirty.Kicks

open Ruliology.CellularAutomata
open Rule30Jen (rule cell)
open Rule30Realization (evol seed evol_seed)
open Rule30QuantitativeMaskedJen (count finite_left_edge_all_period_log_lower_bound)

/-- The alternating column starts with white at time T. -/
def Alternates (x : Int → Bool) (i : Int) (T : Nat) : Prop :=
  ∀ k, evol x (T+2*k) i = false ∧ evol x (T+2*k+1) i = true

/-- The kick at sample k. -/
def kick (x : Int → Bool) (i : Int) (T k : Nat) : Bool :=
  evol x (T+2*k) (i+1)

private def rank (a b c : Bool) : Nat :=
  if a then 0 else 1 + b.toNat + 2 * c.toNat

private theorem local_drop : ∀ a b c d e : Bool,
    let p := rule false a b
    let q := rule a b c
    let r := rule b c d
    let s := rule c d e
    let A := rule true p q
    let B := rule p q r
    let C := rule q r s
    (a = true → A = false) ∧ (a = false → rank A B C < rank a b c) := by
  decide +kernel

private def height (x : Int → Bool) (i : Int) (T k : Nat) : Nat :=
  rank (kick x i T k) (evol x (T+2*k) (i+2)) (evol x (T+2*k) (i+3))

variable {x : Int → Bool} {i : Int} {T : Nat}

private theorem drop (h : Alternates x i T) (k : Nat) :
    (kick x i T k = true → kick x i T (k+1) = false) ∧
    (kick x i T k = false → height x i T (k+1) < height x i T k) := by
  have tick (t : Nat) (a b c : Int) (ab : b-1 = a) (bc : b+1 = c) :
      evol x (t+1) b = rule (evol x t a) (evol x t b) (evol x t c) := by
    rw [evol, ab, bc]
  let t := T+2*k
  have w : evol x t i = false := (h k).1
  have b : evol x (t+1) i = true := (h k).2
  unfold height kick
  rw [show T+2*(k+1) = t+1+1 by unfold t; omega]
  simp only [tick (t+1) i (i+1) (i+2) (by omega) (by omega),
    tick (t+1) (i+1) (i+2) (i+3) (by omega) (by omega),
    tick (t+1) (i+2) (i+3) (i+4) (by omega) (by omega),
    tick t i (i+1) (i+2) (by omega) (by omega),
    tick t (i+1) (i+2) (i+3) (by omega) (by omega),
    tick t (i+2) (i+3) (i+4) (by omega) (by omega),
    tick t (i+3) (i+4) (i+5) (by omega) (by omega), w, b]
  exact local_drop (evol x t (i+1)) (evol x t (i+2)) (evol x t (i+3))
    (evol x t (i+4)) (evol x t (i+5))

private theorem small (a b c : Bool) : rank a b c ≤ 4 ∧ (a = false → 0 < rank a b c) := by
  cases a <;> cases b <;> cases c <;> decide

/-- A binary sample stream has isolated kicks and never misses five straight samples. -/
def Spacing (u : Nat → Bool) : Prop :=
  ∀ k, (u k = true → u (k+1) = false) ∧
    (u k = false → u (k+1) = false → u (k+2) = false → u (k+3) = false → u (k+4) = true)

theorem spacing (h : Alternates x i T) : Spacing (kick x i T) := by
  intro k
  refine ⟨(drop h k).1, ?_⟩
  intro a b c d
  have A := (drop h k).2 a
  have B := (drop h (k+1)).2 b
  have C := (drop h (k+2)).2 c
  have D := (drop h (k+3)).2 d
  have H (j : Nat) : height x i T j ≤ 4 ∧
      (kick x i T j = false → 0 < height x i T j) :=
    small (kick x i T j) (evol x (T+2*j) (i+2)) (evol x (T+2*j) (i+3))
  have first := (H k).1
  cases e : kick x i T (k+4) with
  | true => rfl
  | false =>
    have last := (H (k+4)).2 e
    simp only [Nat.add_assoc, Nat.reduceAdd] at B C D
    omega

/-- A potential on the 12 admissible five-bit windows. -/
private def pot (a b c d e : Bool) : Nat :=
  if a then (if c && e then 5 else if c || d || e then 4 else 3)
  else if b then (if d || e then 7 else 6)
  else if c then (if e then 5 else 4)
  else if d then 2 else 0

private theorem pot_le : ∀ a b c d e : Bool, pot a b c d e ≤ 7 := by decide +kernel

private theorem charge : ∀ a b c d e f : Bool,
    (a = true → b = false) → (b = true → c = false) →
    (c = true → d = false) → (d = true → e = false) → (e = true → f = false) →
    (a = false → b = false → c = false → d = false → e = true) →
    (b = false → c = false → d = false → e = false → f = true) →
    2 + (a ^^ f).toNat + pot a b c d e ≤ 5 * (a ^^ b).toNat + pot b c d e f := by
  decide +kernel

private theorem triangle : ∀ a b c : Bool,
    (a ^^ b).toNat + (b ^^ c).toNat + (a ^^ c).toNat ≤ 2 := by decide +kernel

private def V (u : Nat → Bool) (k : Nat) : Nat :=
  pot (u k) (u (k+1)) (u (k+2)) (u (k+3)) (u (k+4))

/-- Finite tradeoff. D₅ and D₂ measure the deficits from the sparse and dense endpoints. -/
theorem tradeoff {u : Nat → Bool} (h : Spacing u) (n : Nat) :
    2*n + count u 5 n ≤ 5 * count u 1 n + 7 ∧
    2 * count u 1 n + count u 2 n ≤ 2*n + 1 := by
  have main (m : Nat) :
      2*m + count u 5 m + V u 0 ≤ 5 * count u 1 m + V u m ∧
      2 * count u 1 m + count u 2 m + (u m ^^ u (m+1)).toNat ≤
        2*m + (u 0 ^^ u 1).toNat := by
    induction m with
    | zero => simp [count]
    | succ m ih =>
      have c : 2 + (u m ^^ u (m+5)).toNat + V u m ≤
          5 * (u m ^^ u (m+1)).toNat + V u (m+1) :=
        charge _ _ _ _ _ _ (h m).1 (h (m+1)).1 (h (m+2)).1 (h (m+3)).1
          (h (m+4)).1 (h m).2 (h (m+1)).2
      have d := triangle (u m) (u (m+1)) (u (m+2))
      simp only [count, Nat.add_assoc, Nat.reduceAdd]
      omega
  have r := main n
  have v : V u n ≤ 7 := pot_le _ _ _ _ _
  have z : (u 0 ^^ u 1).toNat ≤ 1 := by cases (u 0 ^^ u 1) <;> decide
  omega

/-- OR mask of column i from age T. -/
def mask (x : Int → Bool) (i : Int) (T j : Nat) : Bool :=
  Rule30FiniteMaskedJen.orCol x i (T+j)

private theorem even (h : Alternates x i T) (k : Nat) :
    mask x i T (2*k) = kick x i T k := by
  simp only [mask, Rule30FiniteMaskedJen.orCol, (h k).1, Bool.false_or, kick]

private theorem odd (h : Alternates x i T) (k : Nat) :
    mask x i T (2*k+1) = true := by
  simp only [mask, Rule30FiniteMaskedJen.orCol, ← Nat.add_assoc, (h k).2, Bool.true_or]

/-- Physical lag 2p over 2n ticks gives precisely lag p over n kicks. -/
theorem sampling (h : Alternates x i T) (p n : Nat) :
    count (mask x i T) (p*2) (2*n) = count (kick x i T) p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, count, count, ih, count,
      show 2*n+1+p*2 = 2*(n+p)+1 by omega, show 2*n+p*2 = 2*(n+p) by omega,
      even h, even h, odd h, odd h]
    rfl

private theorem period (h : Alternates x i T) (t : Nat) (ht : T ≤ t) :
    evol x (t+2) i = evol x t i := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, t = T + 2*k ∨ t = T + 2*k + 1 :=
    ⟨(t-T)/2, by omega⟩
  · rw [show T+2*k+2 = T+2*(k+1) by omega, (h (k+1)).1, (h k).1]
  · rw [show T+2*k+1+2 = T+2*(k+1)+1 by omega, (h (k+1)).2, (h k).2]

/-- For any leftmost black cell, either margin from the two endpoints grows at
least logarithmically. Here `n` counts samples and `2*n` counts physical ticks. -/
theorem two_margins {lo : Int} (edge : x lo = true) (outside : ∀ j, j < lo → x j = false)
    (right : lo ≤ i) (h : Alternates x i T) (n : Nat) :
    2*n + (1 + (2*n) / (T + 10 + (i-lo).toNat)).log2 ≤ 5 * count (mask x i T) 2 (2*n) + 7 ∧
    2 * count (mask x i T) 2 (2*n) + (1 + (2*n) / (T + 4 + (i-lo).toNat)).log2 ≤ 2*n + 1 := by
  have lb (p : Nat) (hp : 0 < p) :
      (1 + (2*n) / (T + p*2 + (i-lo).toNat)).log2 ≤ count (kick x i T) p n := by
    rw [← sampling h p n]
    exact finite_left_edge_all_period_log_lower_bound x lo i edge outside right T 2 p
      (2*n) (by decide) hp (period h)
  have a := lb 5 (by decide)
  have b := lb 2 (by decide)
  have c := tradeoff (spacing h) n
  rw [show 2 = 1*2 from rfl, sampling h 1 n]
  simp only [Nat.reduceMul] at a b ⊢
  omega

/-- The exact singleton OR-mask count from time T over the next 2n ticks. -/
def D (T n : Nat) : Nat := count (fun j => Rule30MaskedJen.orCol 0 (T+j)) 2 (2*n)

private theorem D_eq (T n : Nat) : D T n = count (mask seed 0 T) 2 (2*n) := by
  unfold D
  refine congrArg (fun u => count u 2 (2*n)) ?_
  funext j
  simp only [mask, Rule30FiniteMaskedJen.orCol, evol_seed, Rule30MaskedJen.orCol]

/-- Beginning and ending a comparison on a black centre tick does not change the count. -/
private theorem slide (u : Nat → Bool) (n : Nat) :
    count (fun i => u (i+1)) 2 n + (u 0 ^^ u 2).toNat =
    count u 2 n + (u n ^^ u (n+2)).toNat := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count, count, show n+2+1 = n+1+2 by omega]
    omega

/-- A period-two tail at any proposed onset would force logarithmic
separation from *both* the 1/5 and 1/2 density bounds. -/
theorem center_margins (hp : ∀ t, T ≤ t → Rule30Prize.center (t+2) = Rule30Prize.center t)
    (n : Nat) :
    2*n + (1 + (2*n)/(T+11)).log2 ≤ 5 * D T n + 7 ∧
    2 * D T n + (1 + (2*n)/(T+5)).log2 ≤ 2*n + 1 := by
  have per (k t : Nat) (ht : T ≤ t) : cell (t+2*k) 0 = cell t 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show t+2*(k+1) = t+2*k+2 by omega]
      exact (hp _ (by omega)).trans ih
  have diff : cell T 0 ≠ cell (T+1) 0 := by
    intro eq
    apply Rule30Prize.center_not_eventually_constant
    refine ⟨T, cell T 0, ?_⟩
    intro t ht
    obtain ⟨k, rfl | rfl⟩ : ∃ k, t = T + 2*k ∨ t = T+1 + 2*k :=
      ⟨(t-T)/2, by omega⟩
    · exact per k T (by omega)
    · exact (per k (T+1) (by omega)).trans eq.symm
  have align : ∃ S, S ≤ T+1 ∧ Alternates seed 0 S ∧ D T n = D S n := by
    cases a : cell T 0 with
    | false =>
      have b : cell (T+1) 0 = true := by cases e : cell (T+1) 0 <;> simp_all
      refine ⟨T, by omega, ?_, rfl⟩
      intro k
      rw [evol_seed, evol_seed, per k T (by omega), show T+2*k+1 = T+1+2*k by omega,
        per k (T+1) (by omega)]
      exact ⟨a,b⟩
    | true =>
      have b : cell (T+1) 0 = false := by cases e : cell (T+1) 0 <;> simp_all
      refine ⟨T+1, by omega, ?_, ?_⟩
      · intro k
        rw [evol_seed, evol_seed, per k (T+1) (by omega),
          show T+1+2*k+1 = T+2*(k+1) by omega, per (k+1) T (by omega)]
        exact ⟨b,a⟩
      · let u := fun j => Rule30MaskedJen.orCol 0 (T+j)
        have on (k : Nat) : u (2*k) = true := by
          simp [u, Rule30MaskedJen.orCol, per k T (by omega), a]
        have eq := slide u (2*n)
        rw [show u 0 = true from on 0, show u 2 = true from on 1, on n,
          show 2*n+2 = 2*(n+1) by omega, on (n+1)] at eq
        have shift : (fun j => u (j+1)) = fun j => Rule30MaskedJen.orCol 0 (T+1+j) := by
          funext j
          simp only [u, show T+(j+1) = T+1+j by omega]
        rw [shift] at eq
        exact (Nat.add_right_cancel eq).symm
  obtain ⟨S, le, alt, eq⟩ := align
  have outside : ∀ j, j < (0:Int) → seed j = false := by
    intro j hj
    simp [seed, show j ≠ 0 by omega]
  have limits := two_margins (lo:=0) rfl outside (by decide) alt n
  simp only [Int.sub_self, Int.toNat_zero, Nat.add_zero] at limits
  rw [eq, D_eq]
  have shrink {a b : Nat} (ab : a ≤ b) (pa : 0 < a) :
      (1 + (2*n)/b).log2 ≤ (1 + (2*n)/a).log2 := by
    have nz (m : Nat) : 1 + m ≠ 0 := by omega
    apply (Nat.le_log2 (nz ((2*n)/a))).2
    exact Nat.le_trans (Nat.log2_self_le (nz ((2*n)/b)))
      (Nat.add_le_add_left (Nat.div_le_div_left ab pa) 1)
  exact ⟨Nat.le_trans (Nat.add_le_add_left (shrink (by omega : S+10 ≤ T+11) (by omega)) _) limits.1,
    Nat.le_trans (Nat.add_le_add_left (shrink (by omega : S+4 ≤ T+5) (by omega)) _) limits.2⟩


private def stripe (t : Nat) := decide (t%2=1)

private theorem realize (R : Int → Bool) :
    Alternates (Rule30Realization.conf R stripe) 0 0 ∧
    kick (Rule30Realization.conf R stripe) 0 0 = fun k => Rule30Realization.rh R stripe (2*k) 1 := by
  constructor
  · intro k
    rw [(Rule30Realization.realize R stripe).2, (Rule30Realization.realize R stripe).2]
    simp [stripe, show (2*k+1)%2 = 1 by omega]
  · funext k
    unfold kick
    rw [Rule30Realization.evol_conf, ite_eq_left (by decide), Nat.zero_add]
    rfl

/-- Both additive constants in `tradeoff` are necessary even for actual
Rule 30 histories with a prescribed alternating column. The left halves
are unrestricted. This does not witness alternation of the single seed. -/
theorem tradeoff_sharp :
    (∃ x, Alternates x 0 0 ∧
      2*3 + count (kick x 0 0) 5 3 = 5 * count (kick x 0 0) 1 3 + 7) ∧
    (∃ x, Alternates x 0 0 ∧
      2 * count (kick x 0 0) 1 1 + count (kick x 0 0) 2 1 = 2*1 + 1) := by
  constructor
  · -- Eastern cells 2 through 5 are black, giving the prefix 00001010.
    let R := fun j : Int => decide (2 ≤ j ∧ j ≤ 5)
    refine ⟨_, (realize R).1, ?_⟩
    rw [(realize R).2]
    unfold R
    decide +kernel
  · -- Only eastern cell 1 is black, giving the prefix 100.
    let R := fun j : Int => decide (j = 1)
    refine ⟨_, (realize R).1, ?_⟩
    rw [(realize R).2]
    unfold R
    decide +kernel

end Thirty.Kicks

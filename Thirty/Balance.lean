module

public import Ruliology.CellularAutomata.Rule30SourceEnergy

/-!
# An adaptive mismatch test for the Rule 30 balance problem

The kit's `Rule30SourceEnergy` gives a sufficient estimate at fixed dyadic
shifts. Here the shifts are chosen from disjoint bands and may depend on the
prefix. This makes a sparse test necessary as well as sufficient. The
argument uses only the signs of the column and works for any binary word.
It gives no unconditional cancellation estimate on the single seed.

For accuracy k, take m = (4k)² bands of width b = floor(n/(4km)).
Compare m length-n windows, one starting in each band. The total number
of disagreements among their unordered pairs must be ≥ m(m-3)n/4.
One good selection for each sufficiently large n suffices. Conversely,
under Problem 2, **every** partial selection can be extended with total
disagreements against the previous i windows ≥ (i - 1/q)n/2, for any
fixed positive q and all sufficiently large n. No pointwise decorrelation
of a prescribed pair is required.
-/

@[expose] public section
namespace Thirty.Balance
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30SourceEnergy

/-- The charter's D(p,T,n). -/
def mismatch (p T n : Nat) : Int :=
  rsum n fun t => if center (T+t) = center (T+t+p) then 0 else 1

/-- Offset i is chosen from the i-th band, with no overlaps. -/
def Bands (b m : Nat) (x : Nat → Nat) : Prop :=
  ∀ i, i < m → i*b ≤ x i ∧ x i < (i+1)*b

/-- Disagreements of the candidate y against the first i windows.
Only calls with y larger than every prior offset are used. -/
def gain (n i : Nat) (x : Nat → Nat) (y : Nat) : Int :=
  rsum i fun j => mismatch (y - x j) (x j) n

/-- Each pair occurs once. -/
def total (n m : Nat) (x : Nat → Nat) : Int :=
  rsum m fun i => gain n i x (x i)

def count (k : Nat) : Nat := (4*k)^2
def width (k n : Nat) : Nat := n / (4*k*count k)

/-- A finite, directly checkable witness. -/
def Certificate (k n : Nat) (x : Nat → Nat) : Prop :=
  Bands (width k n) (count k) x ∧
  (count k : Int) * (count k - 3 : Int) * n ≤ 4 * total n (count k) x

/-- Extension by one offset is guaranteed even for adversarial earlier choices. -/
def Extension (n m b q : Nat) : Prop :=
  ∀ i, i < m → ∀ x, Bands b i x →
    ∃ y, i*b ≤ y ∧ y < (i+1)*b ∧
      (q : Int) * ((i : Int) * n - 2 * gain n i x y) ≤ n

def votes (i : Nat) (x : Nat → Nat) (t : Nat) : Int :=
  rsum i fun j => z (x j + t)

private def dot (n : Nat) (v : Nat → Int) (y : Nat) : Int :=
  rsum n fun t => v t * z (y+t)

private theorem unit (t : Nat) : -1 ≤ z t ∧ z t ≤ 1 := by
  unfold z
  split <;> omega

private theorem earlier {b i : Nat} {x : Nat → Nat} (h : Bands b i x)
    (j : Nat) (hj : j < i) : x j < i*b :=
  Nat.lt_of_lt_of_le (h j hj).2 (Nat.mul_le_mul_right _ hj)

private theorem pair (n a y : Nat) (ha : a ≤ y) :
    rsum n (fun t => z (a+t) * z (y+t)) = n - 2 * mismatch (y-a) a n := by
  unfold mismatch
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rsum_succ,rsum_succ,ih,show a+n+(y-a) = y+n by omega]
    unfold z
    cases center (a+n) <;> cases center (y+n) <;> simp <;> omega

private theorem dot_gain (n i : Nat) (x : Nat → Nat) (y : Nat)
    (hy : ∀ j, j < i → x j ≤ y) :
    dot n (votes i x) y = i * (n : Int) - 2 * gain n i x y := by
  unfold gain
  induction i with
  | zero => simp [dot, votes, rsum_const]
  | succ i ih =>
    have hd : dot n (votes (i+1) x) y =
        dot n (votes i x) y + rsum n (fun t => z (x i+t)*z (y+t)) := by
      unfold dot votes
      simp only [rsum_succ, Int.add_mul, rsum_add]
    rw [hd, ih (fun j hj => hy j (by omega)), pair n _ _ (hy i (by omega)), rsum_succ]
    push_cast
    grind

/-- Exact identity between the finite sum of squares and the mismatch score. -/
theorem energy_identity {b m : Nat} {x : Nat → Nat} (n : Nat) (h : Bands b m x) :
    rsum n (fun t => votes m x t ^ 2) =
      (m : Int)^2 * n - 4 * total n m x := by
  induction m with
  | zero => simp [votes, rsum_const, total]
  | succ i ih =>
    have hi : Bands b i x := fun j hj => h j (by omega)
    have step : rsum n (fun t => votes (i+1) x t ^ 2) =
        rsum n (fun t => votes i x t ^ 2) + 2 * dot n (votes i x) (x i) + n := by
      unfold dot
      rw [← rsum_mul, ← rsum_add, show (n : Int) = rsum n (fun _ => 1) by
        rw [rsum_const, Int.mul_one], ← rsum_add]
      apply rsum_congr
      intro t _
      have hz : z (x i+t) ^ 2 = 1 := by unfold z; split <;> decide
      rw [show votes (i+1) x t = votes i x t + z (x i+t) from rfl]
      grind
    rw [step, ih hi, dot_gain n i x (x i)
      (fun j hj => Nat.le_trans (Nat.le_of_lt (earlier hi j hj)) (h i (by omega)).1)]
    unfold total
    rw [rsum_succ]
    push_cast
    grind

private theorem partial_choice {n m b q : Nat} (hq : 0 < q)
    (ext : Extension n m b q) (i : Nat) (hi : i ≤ m) :
    ∃ x, Bands b i x ∧ (i:Int) * (i-3:Int) * n ≤ 4 * total n i x := by
  induction i with
  | zero => exact ⟨fun _ => 0, fun _ hj => by omega, by simp [total]⟩
  | succ i ih =>
    obtain ⟨x, hx, H⟩ := ih (by omega)
    obtain ⟨y, lo, high, cost⟩ := ext i hi x hx
    let w := fun j => if j = i then y else x j
    have same : ∀ j, j < i → w j = x j := fun j hj => ite_eq_right (by omega)
    have last : w i = y := ite_eq_left rfl
    refine ⟨w, ?_, ?_⟩
    · intro j hj
      by_cases hji : j = i
      · subst j
        rw [last]
        exact ⟨lo,high⟩
      · rw [same j (by omega)]
        exact hx _ (by omega)
    · have eqGain : ∀ j, j ≤ i → ∀ u, gain n j w u = gain n j x u := by
        intro j hj u
        apply rsum_congr
        intro a ha
        rw [same _ (by omega)]
      have old : total n i w = total n i x := by
        apply rsum_congr
        intro j hj
        rw [same j hj, eqGain j (by omega)]
      have cost' : (i:Int) * n - 2 * gain n i x y ≤ n := by
        apply Int.le_of_mul_le_mul_left _ (show 0 < (q : Int) by omega)
        exact Int.le_trans cost (by
          have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (q:Int) by omega)
            (show 0 ≤ (n : Int) by omega)
          omega)
      rw [show total n (i+1) w = total n i w + gain n i w (w i) from rfl,
        old, last, eqGain i (by omega)]
      push_cast
      grind

theorem certificate_of_extension {k n q : Nat} (hq : 0 < q)
    (ext : Extension n (count k) (width k n) q) : ∃ x, Certificate k n x :=
  partial_choice hq ext _ (Nat.le_refl _)

private theorem shifted (s n : Nat) :
    D0 n - 2*s ≤ rsum n (fun t => z (s+t)) ∧
    rsum n (fun t => z (s+t)) ≤ D0 n + 2*s := by
  have h := rsum_split s n z
  rw [Nat.add_comm, rsum_split] at h
  have := rsum_abs_le s unit
  have := rsum_abs_le s (f := fun j => z (n+j)) (fun _ => unit _)
  unfold D0
  omega

private theorem boundary {b m : Nat} {x : Nat → Nat} (hx : Bands b m x) (n : Nat) :
    (m:Int) * (D0 n - 2*(m*b:Nat)) ≤ rsum n (votes m x) ∧
    rsum n (votes m x) ≤ (m:Int) * (D0 n + 2*(m*b:Nat)) := by
  unfold votes
  rw [rsum_comm, ← rsum_const, ← rsum_const]
  constructor
  · apply rsum_le_rsum
    intro j hj
    have := earlier hx j hj
    have := shifted (x j) n
    omega
  · apply rsum_le_rsum
    intro j hj
    have := earlier hx j hj
    have := shifted (x j) n
    omega

private theorem tangent (n : Nat) (v : Nat → Int) (a : Int)
    (h : rsum n (fun t => v t ^ 2) ≤ 3 * (a ^ 2) * n) :
    a * rsum n v ≤ 2 * (a ^ 2) * n := by
  have he := rsum_nonneg n (f := fun i => (1 * v i - a)^2) (fun _ _ => Int.sq_nonneg _)
  rw [rsum_sq_expand] at he
  grind

private theorem arithmetic (k m n H V d : Int) (hk : 0 < k) (hm : m = (4*k)^2)
    (hh : 4*k*H ≤ n) (hl : m*(d-2*H) ≤ V) (hu : V ≤ m*(d+2*H))
    (hp : 4*k*V ≤ 2*m*n) (hn : -(4*k)*V ≤ 2*m*n) :
    -(n) ≤ k*d ∧ k*d ≤ n := by
  have hm' : 0 < m := hm.symm ▸ Int.pow_pos (by omega : 0 < 4*k)
  have := Int.mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*k by omega)
  have := Int.mul_le_mul_of_nonneg_left hu (show 0 ≤ 4*k by omega)
  have := Int.mul_le_mul_of_nonneg_left hh (show 0 ≤ m by omega)
  constructor <;> apply Int.le_of_mul_le_mul_left _ hm' <;> grind

/-- The finite certificate controls the true prefix, including both edges. -/
theorem discrepancy_of_certificate {k n : Nat} {x : Nat → Nat}
    (hk : 0 < k) (c : Certificate k n x) :
    k * (2 * (blackCount n : Int) - n).natAbs ≤ n := by
  let m := count k
  let b := width k n
  have hm : (m:Int) = (4*(k:Int))^2 := by unfold m count; push_cast; rfl
  have he : rsum n (fun t => votes m x t ^ 2) ≤ 3 * (m:Int) * n := by
    rw [energy_identity n c.1]
    have h : (m:Int) * (m-3:Int) * n ≤ 4 * total n m x := c.2
    grind
  have hp := tangent n (votes m x) (4*k) (by rw [←hm]; exact he)
  have hn := tangent n (votes m x) (-(4*k)) (by
    rw [show (-(4*(k:Int)))^2 = (m:Int) by grind]
    exact he)
  have hh : 4*(k:Int)*((m*b:Nat):Int) ≤ n := by
    have h : 4*k*m*b ≤ n := Nat.mul_div_le n (4*k*m)
    have h' : ((4*k*m*b:Nat):Int) ≤ n := by omega
    push_cast at h' ⊢
    grind
  have bounds := boundary c.1 n
  have hd := arithmetic k m n (m*b:Nat) (rsum n (votes m x)) (D0 n) (by omega) hm hh
    bounds.1 bounds.2 (by rw [hm]; exact hp) (by grind)
  have H := sum_z n
  have g : (k:Int) * ((2 * (blackCount n : Int) - n).natAbs:Int) ≤ n := by
    rcases Int.natAbs_eq (2 * (blackCount n : Int) - n) with h | h
    · rw [show ((2 * (blackCount n : Int) - n).natAbs:Int) = -D0 n by omega, Int.mul_neg]
      omega
    · rw [show ((2 * (blackCount n : Int) - n).natAbs:Int) = D0 n by omega]
      exact hd.2
  rw [← Int.natCast_mul] at g
  omega

private theorem average {b : Nat} (hb : 0 < b) (f : Nat → Int) (n : Int)
    (h : rsum b f ≤ b * n) : ∃ j, j < b ∧ f j ≤ n := by
  apply Classical.byContradiction
  intro no
  have bad : rsum b (fun _ => n+1) ≤ rsum b f := by
    apply rsum_le_rsum
    intro j hj
    exact Int.add_one_le_of_lt (Int.lt_of_not_ge (fun g => no ⟨j,hj,g⟩))
  rw [rsum_const, Int.mul_add, Int.mul_one] at bad
  omega

private theorem signed_product {a c v m b : Int}
    (lim : -(m) ≤ v ∧ v ≤ m) (tl : -b ≤ m*(a*c)) (tr : m*(a*c) ≤ b) :
    a * (v*c) ≤ b := by
  by_cases pos : 0 ≤ a*c
  · have := Int.mul_le_mul_of_nonneg_right lim.2 pos
    grind
  · have := Int.mul_le_mul_of_nonneg_right lim.1 (show 0 ≤ -(a*c) by omega)
    grind

private theorem average_dot {b n m q : Nat} (hb : 0 < b) (s : Nat)
    (h : ∀ t, t < n →
      - (b:Int) ≤ (m:Int) * (q * rsum b (fun j => z (s+t+j))) ∧
      (m:Int) * (q * rsum b (fun j => z (s+t+j))) ≤ b)
    (v : Nat → Int) (hv : ∀ t, -(m:Int) ≤ v t ∧ v t ≤ m) :
    ∃ j, j < b ∧ (q:Int) * dot n v (s+j) ≤ n := by
  apply average hb (fun j => q * dot n v (s+j)) n
  have eq : rsum b (fun j => q * dot n v (s+j)) =
      rsum n (fun t => q * (v t * rsum b (fun j => z (s+t+j)))) := by
    unfold dot
    rw [rsum_mul, rsum_comm, rsum_mul]
    congr 1
    apply rsum_congr
    intro t _
    rw [← rsum_mul]
    apply rsum_congr
    intro j _
    rw [show s+j+t = s+t+j by omega]
  rw [eq, Int.mul_comm (b:Int), ← rsum_const]
  apply rsum_le_rsum
  intro t ht
  exact signed_product (hv t) (h t ht).1 (h t ht).2

/-- Transfer an all-prefix discrepancy bound to a greedy extension
at one horizon. Each candidate interval averages a length-b sliding sum. -/
theorem extension_of_prefix_bound {b n m q : Nat} (hb : 0 < b) (fit : m*b ≤ n)
    (h : ∀ u, u ≤ 2*n → 2*m*q*(D0 u).natAbs ≤ b) :
    Extension n m b q := by
  intro i hi x hx
  have hv : ∀ t, -(m:Int) ≤ votes i x t ∧ votes i x t ≤ m := by
    intro t
    unfold votes
    have := rsum_abs_le i (f := fun j => z (x j+t)) (fun _ => unit _)
    omega
  have bounds : ∀ u, u ≤ 2*n →
      -(b:Int) ≤ 2*m*q*D0 u ∧ 2*m*q*D0 u ≤ b := by
    intro u hu
    have he : ((2*m*q*(D0 u).natAbs : Nat):Int) ≤ b := by have := h u hu; omega
    push_cast at he
    have hn : 0 ≤ ((2*m*q*(D0 u).natAbs : Nat):Int) := by omega
    push_cast at hn
    rcases Int.natAbs_eq (D0 u) with hp|hp
    · rw [hp]
      omega
    · rw [hp, Int.mul_neg]
      omega
  have win : ∀ t, t < n →
      -(b:Int) ≤ (m:Int) * (q * rsum b (fun j => z (i*b+t+j))) ∧
      (m:Int) * (q * rsum b (fun j => z (i*b+t+j))) ≤ b := by
    intro t ht
    have hfit := Nat.mul_le_mul_right b hi
    rw [Nat.succ_mul] at hfit
    have lo := bounds (i*b+t) (by omega)
    have up := bounds (i*b+t+b) (by omega)
    unfold D0 at lo up
    rw [rsum_split] at up
    grind
  obtain ⟨j,hj,d⟩ := average_dot hb (i*b) win (votes i x) hv
  refine ⟨i*b+j, by omega, by rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
  rw [dot_gain _ _ _ _ (fun a ha => by have := earlier hx a ha; omega)] at d
  exact d

private theorem uniform_bound (h : Problem2) (d A : Nat) (hd : 0 < d) (ha : 0 < A) :
    ∃ N, ∀ n, N ≤ n → 0 < n/d ∧ ∀ u, u ≤ 2*n → A * (D0 u).natAbs ≤ n/d := by
  obtain ⟨N,hN⟩ := h (2*d*A) (Nat.mul_pos (Nat.mul_pos (by decide) hd) ha)
  refine ⟨d * (A*N + 1), fun n hn => ?_⟩
  have big : A*N + 1 ≤ n/d := (Nat.le_div_iff_mul_le hd).2 (by rw [Nat.mul_comm]; exact hn)
  refine ⟨by omega, fun u hu => ?_⟩
  by_cases late : N ≤ u
  · have ht := hN u late
    have eq : (D0 u).natAbs = (2 * (blackCount u : Int) - u).natAbs := by
      rw [sum_z, ← Int.natAbs_neg (a := (u:Int) - 2 * (blackCount u : Int))]
      congr 1
      omega
    rw [eq]
    apply (Nat.le_div_iff_mul_le hd).2
    rw [Nat.mul_comm, ← Nat.mul_assoc]
    rw [Nat.mul_assoc 2 d A, Nat.mul_assoc 2] at ht
    omega
  · have hu' : (D0 u).natAbs ≤ N := by
      unfold D0
      have := rsum_abs_le u unit
      omega
    exact Nat.le_trans (Nat.mul_le_mul_left A hu') (by omega)

/-- Any prescribed precision can be used in the extension test. -/
theorem extension_of_problem2 (h : Problem2) (k q : Nat) (hk : 0 < k) (hq : 0 < q) :
    ∃ N, ∀ n, N ≤ n → Extension n (count k) (width k n) q := by
  have h4 := Nat.mul_pos (show 0 < 4 by decide) hk
  have hm : 0 < count k := Nat.pow_pos h4
  obtain ⟨N,hN⟩ := uniform_bound h (4*k*count k) (2*count k*q)
    (Nat.mul_pos h4 hm) (Nat.mul_pos (Nat.mul_pos (by decide) hm) hq)
  refine ⟨N, fun n hn => extension_of_prefix_bound (hN n hn).1 ?_ (hN n hn).2⟩
  have hh : count k ≤ 4*k*count k := Nat.le_mul_of_pos_left _ h4
  exact Nat.le_trans (Nat.mul_le_mul_right _ hh) (Nat.mul_div_le _ _)

/-- Existence of a single successful sparse selection at each late horizon
is equivalent to the official density assertion. -/
theorem problem2_iff_sparse_mismatches :
    Problem2 ↔ ∀ k, 0 < k → ∃ N, ∀ n, N ≤ n → ∃ x, Certificate k n x := by
  constructor
  · intro h k hk
    obtain ⟨N,hN⟩ := extension_of_problem2 h k 1 hk Nat.one_pos
    exact ⟨N, fun n hn => certificate_of_extension Nat.one_pos (hN n hn)⟩
  · intro h k hk
    obtain ⟨N,hN⟩ := h k hk
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨x,hx⟩ := hN n hn
    exact discrepancy_of_certificate hk hx

/-- A worst-case test over partial selections, equivalent to the same assertion. -/
theorem problem2_iff_greedy_extensions :
    Problem2 ↔ ∀ k q, 0 < k → 0 < q →
      ∃ N, ∀ n, N ≤ n → Extension n (count k) (width k n) q := by
  refine ⟨extension_of_problem2, ?_⟩
  intro h
  apply problem2_iff_sparse_mismatches.mpr
  intro k hk
  obtain ⟨N,hN⟩ := h k 1 hk Nat.one_pos
  exact ⟨N, fun n hn => certificate_of_extension Nat.one_pos (hN n hn)⟩

/-! ## Transfer to Problem 1 by alignment

The unrestricted test is compatible with balanced periodic tails. For
period p, require the offsets to be multiples of p. All the shifted
windows then agree after the transient, forcing a large sum of squares.
-/

/-- A single phase of the candidate period is sampled. -/
def Aligned (p m : Nat) (x : Nat → Nat) : Prop := ∀ i, i < m → p ∣ x i

private theorem same_phase {p T t s : Nat} (per : ∀ u, T ≤ u → center (u+p) = center u)
    (ht : T ≤ t) (hs : p ∣ s) : z (s+t) = z t := by
  obtain ⟨r, rfl⟩ := hs
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, show p*r+p+t = p*r+t+p by omega]
    unfold z at *
    rw [per _ (by omega)]
    exact ih

private theorem forced_energy {p m T : Nat} {x : Nat → Nat}
    (per : ∀ u, T ≤ u → center (u+p) = center u) (h : Aligned p m x) (n : Nat) :
    (m:Int)^2 * (n - T : Int) ≤ rsum n (fun t => votes m x t ^ 2) := by
  induction n with
  | zero =>
    rw [rsum_zero]
    exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.sq_nonneg _) (by omega)
  | succ n ih =>
    rw [rsum_succ]
    by_cases late : T ≤ n
    · have hv : votes m x n = (m:Int) * z n := by
        unfold votes
        rw [← rsum_const]
        exact rsum_congr m fun i hi => same_phase per late (h i hi)
      have hl : z n ^ 2 = 1 := by unfold z; split <;> decide
      rw [hv, Int.mul_pow, hl]
      push_cast
      grind
    · have he := rsum_nonneg (n+1) (f := fun t => votes m x t ^ 2)
        (fun _ _ => Int.sq_nonneg _)
      exact Int.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos
        (Int.sq_nonneg _) (by omega)) he

/-- Aligned offsets force any transient T at period p to satisfy
T ≥ (1−3/m)n, with m = (4k)². This is a finite implication. -/
theorem transient_of_aligned {k n p T : Nat} {x : Nat → Nat}
    (hk : 0 < k) (c : Certificate k n x) (h : Aligned p (count k) x)
    (per : ∀ u, T ≤ u → center (u+p) = center u) :
    count k * n ≤ count k * T + 3*n := by
  have hE := forced_energy per h n
  rw [energy_identity n c.1] at hE
  have hp : 0 < count k := Nat.pow_pos (Nat.mul_pos (by decide) hk)
  have hG := c.2
  have bound : ((count k*n:Nat) : Int) ≤ ((count k*T + 3*n:Nat) : Int) := by
    push_cast
    apply Int.le_of_mul_le_mul_left _ (show 0 < (count k : Int) by omega)
    grind
  omega

/-- For each proposed p one fixed positive accuracy k suffices, and the
aligned tests need only succeed on cofinally many horizons. -/
theorem problem1_of_cofinal_aligned
    (h : ∀ p, 0 < p → ∃ k, 0 < k ∧
      ∀ N, ∃ n, N ≤ n ∧ ∃ x, Certificate k n x ∧ Aligned p (count k) x) :
    Problem1 := by
  rintro ⟨T,p,hp,per⟩
  obtain ⟨k,hk,good⟩ := h p hp
  obtain ⟨n,hn,x,hx,ha⟩ := good (2*T+1)
  have ht := transient_of_aligned hk hx ha per
  have hm : 16 ≤ count k := Nat.pow_le_pow_left (show 4 ≤ 4*k by omega) 2
  have hu := Nat.mul_le_mul_right n hm
  have hv := Nat.mul_le_mul_left (count k) hn
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at hv
  omega

/-- A single stronger test sufficient for both prizes. Alignment at stride
k is an additional open hypothesis beyond the exact Problem 2 test. -/
theorem both_of_aligned
    (h : ∀ k, 0 < k → ∃ N, ∀ n, N ≤ n →
      ∃ x, Certificate k n x ∧ Aligned k (count k) x) : Problem1 ∧ Problem2 := by
  constructor
  · apply problem1_of_cofinal_aligned
    intro p hp
    obtain ⟨N,good⟩ := h p hp
    exact ⟨p,hp,fun t => ⟨t+N,by omega,good _ (by omega)⟩⟩
  · apply problem2_iff_sparse_mismatches.mpr
    intro k hk
    obtain ⟨N,good⟩ := h k hk
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨x,hx,_⟩ := good n hn
    exact ⟨x,hx⟩

end Thirty.Balance

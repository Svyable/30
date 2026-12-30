module
public import Thirty.Balance
public import Thirty.Cone

/-!
# A simultaneous test of all aperiodic autocorrelations
The trace is stored newest bit first. Spread the bits across 22-bit digits,
reverse one copy and multiply the two sign polynomials at 2^22. The low
digits of the product encode every positive lag. Shifting each coefficient
by a fixed offset makes the top bit detect a violation of the desired cap.
-/

@[expose] public section
namespace Thirty.Radix
open Ruliology.CellularAutomata Rule30Prize Rule30SourceEnergy

/-- Reduce a block to a numeral before passing it down, as in PrizeKit GateCover. -/
noncomputable def pass (x : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (f 0) (fun n _ => f (Nat.succ n)) x

noncomputable def spread (rev : Bool) : Nat → Nat → Nat
  | 0, x => x % 2
  | k+1, x =>
    let h := 2^k
    let low := pass (x % (2^h)) (spread rev k)
    let high := pass (x >>> h) (spread rev k)
    if rev then (low <<< (22*h)) + high else (high <<< (22*h)) + low

def unitWord (n : Nat) := (2^(22*n)-1)/(2^22-1)

noncomputable def pack (rev : Bool) (k l s : Nat) :=
  let low := pass (s % (2^(2^k))) (spread rev k)
  let high := pass (s >>> (2^k)) (spread rev l)
  if rev then (low <<< (22*2^l)) + high else (high <<< (22*2^k)) + low

noncomputable def value (k l s : Nat) : Int :=
  let u := (unitWord (2^k+2^l) : Int)
  (u-2*(pack true k l s : Int)) * (u-2*(pack false k l s : Int))

def flag (n : Nat) (v : Int) (cap : Nat) : Nat :=
  ((v + (2097151-(cap:Int)) * unitWord n) % (2^(22*n) : Int)).toNat &&&
    (2097152 * unitWord n)

private abbrev base : Int := 4194304

private def ev (n : Nat) (f : Nat → Int) : Int := rsum n fun i => f i * base^i

private theorem scale (i : Nat) : (2:Int)^(22*i) = base^i := by
  rw [Int.pow_mul]; rfl

private theorem cyl {n : Nat} {f g : Nat → Int} (e : ∀ i < n, f i = g i) :
    ev n f = ev n g := rsum_congr n fun i hi => by rw [e i hi]

private theorem cat (n m : Nat) (f : Nat → Int) :
    ev (n+m) f = ev n f + ev m (fun i => f (n+i)) * base^n := by
  unfold ev
  rw [rsum_split, Int.mul_comm _ (base^n), ← rsum_mul]
  congr 1
  apply rsum_congr
  intro i _
  rw [Int.pow_add]; grind

private theorem join {n m : Nat} {f g h : Nat → Int} {x y : Nat}
    (a : (x:Int) = ev n g) (b : (y:Int) = ev m h)
    (l : ∀ i < n, g i = f i) (r : ∀ i < m, h i = f (n+i)) :
    (((y <<< (22*n)) + x : Nat) : Int) = ev (n+m) f := by
  rw [Nat.shiftLeft_eq, cat, ← cyl l, ← cyl r]
  push_cast
  rw [scale, a, b, Int.add_comm]

private def symbol (r : Bool) (n x i : Nat) : Int :=
  if x.testBit (if r then n-1-i else i) then 1 else 0

private theorem pass_eq (x : Nat) (f : Nat → Nat) : pass x f = f x := by cases x <;> rfl

private theorem join_bits {n m x a b : Nat} {r : Bool}
    (l : (a:Int) = ev n (symbol r n (x % 2^n)))
    (h : (b:Int) = ev m (symbol r m (x >>> n))) :
    ((if r then (a <<< (22*m)) + b else (b <<< (22*n)) + a : Nat) : Int) =
      ev (n+m) (symbol r (n+m) x) := by
  cases r
  · refine join l h ?_ ?_
    · intro i hi; simp [symbol,Nat.testBit_mod_two_pow,hi]
    · intro i hi; simp [symbol,Nat.testBit_shiftRight]
  · rw [Nat.add_comm n m]
    refine join h l ?_ ?_
    · intro i hi
      simp only [symbol, ↓reduceIte, Nat.testBit_shiftRight, show n + (m-1-i) = m+n-1-i by omega]
    · intro i hi
      simp [symbol,Nat.testBit_mod_two_pow, show n-1-i < n by omega, show m+n-1-(m+i) = n-1-i by omega]

private theorem spread_ok (r : Bool) (k x : Nat) :
    (spread r k x : Int) = ev (2^k) (symbol r (2^k) x) := by
  induction k generalizing x with
  | zero =>
    simp [ev, rsum_succ, symbol, spread, Nat.testBit_eq_decide_div_mod_eq]
    split <;> omega
  | succ k ih =>
    rw [spread, Nat.pow_succ, Nat.mul_two]
    simp only [pass_eq]
    exact join_bits (ih _) (ih _)

private theorem pack_ok (r : Bool) (k l x : Nat) :
    (pack r k l x : Int) = ev (2^k+2^l) (symbol r (2^k+2^l) x) := by
  simp only [pack, pass_eq]
  exact join_bits (spread_ok ..) (spread_ok ..)

private theorem unit_ok (n : Nat) : (unitWord n : Int) = ev n (fun _ => 1) := by
  have h : ev n (fun _ => 1) * (base-1) = base^n-1 := by
    induction n with
    | zero => simp [ev]
    | succ n ih =>
      unfold ev at *
      rw [rsum_succ, Int.add_mul, ih, Int.pow_succ, Int.one_mul]
      grind
  unfold unitWord
  rw [Int.natCast_ediv, Int.natCast_sub (Nat.one_le_pow _ _ (by decide : 0 < 2))]
  rw [Int.natCast_pow]
  change ((2:Int)^(22*n)-1)/(base-1) = _
  rw [scale, ← h]
  exact Int.mul_ediv_cancel _ (by decide : base-1 ≠ 0)

private def coeff (f g : Nat → Int) (d : Nat) := rsum (d+1) fun i => f i * g (d-i)

private theorem next (f g : Nat → Int) (d : Nat) :
    coeff f g (d+1) = f 0*g (d+1) + coeff (fun i => f (1+i)) g d := by
  unfold coeff
  rw [show d+1+1 = 1+(d+1) by omega, rsum_split]
  simp only [rsum_succ 0, rsum_zero, Int.zero_add, Nat.sub_zero]
  congr 1
  apply rsum_congr
  intro i _
  rw [show d+1-(1+i) = d-i by omega]

private theorem peel (n : Nat) (f : Nat → Int) :
    ev (n+1) f = f 0 + ev n (fun i => f (1+i)) * base := by
  rw [Nat.add_comm n 1, cat]
  simp [ev, rsum_succ,Int.pow_one]

private theorem linear (n : Nat) (a b : Int) (f g : Nat → Int) :
    ev n (fun i => a*f i + b*g i) = a*ev n f + b*ev n g := by
  unfold ev
  rw [← rsum_mul, ← rsum_mul, ← rsum_add]
  apply rsum_congr
  intro i _
  grind

private theorem conv (n : Nat) (f g : Nat → Int) :
    ∃ q, ev n f * ev n g = ev n (coeff f g) + base^n*q := by
  induction n generalizing f with
  | zero => exact ⟨0, by simp [ev]⟩
  | succ n ih =>
    let F := fun i => f (1+i)
    obtain ⟨q,h⟩ := ih F
    have step : ev (n+1) (coeff f g) = f 0 * ev (n+1) g + ev n (coeff F g)*base := by
      rw [peel _ (coeff f g), peel _ g]
      have tail : ev n (fun i => coeff f g (1+i)) =
          f 0 * ev n (fun i => g (1+i)) + 1 * ev n (coeff F g) := by
        rw [← linear]
        apply cyl
        intro i _
        rw [Nat.add_comm 1 i, next, Int.one_mul]
      have ini : coeff f g 0 = f 0 * g 0 := by simp [coeff,rsum_succ]
      rw [ini, tail]
      grind
    have last : ev (n+1) g = ev n g + g n*base^n := rfl
    refine ⟨q + ev n F * g n, ?_⟩
    rw [step, peel _ f, last, Int.pow_succ]
    change (f 0 + ev n F * base) * _ = _
    grind

private theorem flip (n : Nat) (a : Nat → Int) :
    ev n (fun i => 1-2*a i) = ev n (fun _ => 1) - 2*ev n a := by
  have h := linear n 1 (-2) (fun _ => 1) a
  simp only [Int.one_mul, Int.neg_mul, ← Int.sub_eq_add_neg] at h
  exact h

def corr (N p : Nat) := rsum (N-p) fun i => z i * z (i+p)

private theorem actual {k l s a x N : Nat} (size : N = 2^k+2^l)
    (h : Prefix s N N a x) :
    ∃ q, value k l s = ev N (fun i => corr N (N-1-i)) + base^N*q := by
  let g := fun j => z (N-1-j)
  have fwd : (unitWord N:Int)-2*(pack true k l s:Int) = ev N z := by
    rw [unit_ok,pack_ok,← size,← flip]
    apply cyl
    intro i hi
    simp only [symbol,↓reduceIte,h.2 i hi,z]
    cases center i <;> decide
  have rev : (unitWord N:Int)-2*(pack false k l s:Int) = ev N g := by
    rw [unit_ok,pack_ok,← size,← flip]
    apply cyl
    intro i hi
    have e := h.2 (N-1-i) (by omega)
    rw [show N-1-(N-1-i) = i by omega] at e
    simp only [symbol,Bool.false_eq_true,↓reduceIte,e,g,z]
    cases center (N-1-i) <;> decide
  obtain ⟨q,hq⟩ := conv N z g
  refine ⟨q,?_⟩
  simp only [value, ← size, fwd, rev, hq]
  congr 1
  apply cyl
  intro i hi
  unfold coeff corr
  rw [show N-(N-1-i) = i+1 by omega]
  apply rsum_congr
  intro j hj
  dsimp only [g]
  rw [show N-1-(i-j) = j+(N-1-i) by omega]


private theorem noCarry {n : Nat} {f : Nat → Int} (hf : ∀ i < n, 0 ≤ f i ∧ f i < base) :
    0 ≤ ev n f ∧ ev n f < base^n := by
  induction n with
  | zero => simp [ev]
  | succ n ih =>
    have pre := ih fun i hi => hf i (by omega)
    have part := hf n (by omega)
    have pos : 0 < base^n := Int.pow_pos (by decide)
    have bot := Int.mul_nonneg part.1 (Int.le_of_lt pos)
    have top := Int.mul_le_mul_of_nonneg_right
      (show f n ≤ 4194303 by unfold base at part; omega) (Int.le_of_lt pos)
    change 0 ≤ ev n f + f n * base^n ∧ ev n f + f n * base^n < _
    rw [Int.pow_succ]
    unfold base at *
    omega

private theorem top {n i x : Nat} {f : Nat → Int} (hi : i < n)
    (hx : (x:Int) = ev n f) (hf : ∀ j < n, 0 ≤ f j ∧ f j < base) :
    x.testBit (22*i+21) = true ↔ 2097152 ≤ f i := by
  have h : 0 < base^i := Int.pow_pos (by decide)
  have lo := noCarry (n:=i) (f:=f) (fun j hj => hf j (by omega))
  let y := ev (n-(i+1)) (fun j => f (i+1+j))
  have split : (x:Int) = ev i f + base^i * (f i + base*y) := by
    have step := cat (i+1) (n-(i+1)) f
    rw [show i+1+(n-(i+1)) = n by omega] at step
    rw [hx,step, Int.pow_succ]
    change ev i f + f i * base^i + y * (base^i * base) = _
    grind
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,← Int.natCast_inj,
    Int.natCast_emod,Int.natCast_ediv,Int.natCast_pow]
  change (x:Int) / (2:Int)^(22*i+21) % 2 = 1 ↔ _
  rw [Int.pow_add,scale,← Int.ediv_ediv_of_nonneg (Int.le_of_lt h),split,
    Int.add_mul_ediv_left _ _ (Int.ne_of_gt h),Int.ediv_eq_zero_of_lt lo.1 lo.2,
    Int.zero_add]
  have bound := hf i hi
  change (f i + 4194304*y) / 2097152 % 2 = 1 ↔ _
  unfold base at bound
  rw [show f i + 4194304*y = f i + 2097152*(2*y) by grind,
    Int.add_mul_ediv_left _ _ (by decide : (2097152:Int) ≠ 0),Int.add_mul_emod_self_left]
  omega


private theorem detect {n i cap : Nat} {v q : Int} {f : Nat → Int}
    (hi : i < n) (small : cap ≤ 1000000)
    (ok : v = ev n f + base^n*q)
    (bd : ∀ j < n, -1000000 ≤ f j ∧ f j ≤ 1000000) :
    (flag n v cap).testBit (22*i+21) = true ↔ (cap:Int) < f i := by
  let a := 2097151 - (cap:Int)
  let d := fun j => f j + a
  have good : ∀ j < n, 0 ≤ d j ∧ d j < base := by
    intro j hj
    have := bd j hj
    dsimp [d,a,base]
    omega
  have mask : (↑(2097152 * unitWord n : Nat) : Int) = ev n (fun _ => 2097152) := by
    rw [Int.natCast_mul, unit_ok]
    unfold ev
    rw [← rsum_mul]
    apply rsum_congr
    intro j _
    rw [Int.one_mul]
    rfl
  have on := (top hi mask (fun _ _ => by decide)).mpr (by decide)
  have exactVal : v + a*unitWord n = ev n d + base^n*q := by
    have val := linear n 1 a f (fun _ => 1)
    simp only [Int.one_mul, Int.mul_one] at val
    rw [ok, unit_ok, show ev n d = _ from val]
    grind
  have lim := noCarry good
  unfold flag
  rw [Nat.testBit_and, on, Bool.and_true, scale, exactVal, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt lim.1 lim.2, top hi (Int.toNat_of_nonneg lim.1) good]
  dsimp [d,a]
  omega

private theorem corr_range (N p : Nat) : -(N:Int) ≤ corr N p ∧ corr N p ≤ N := by
  have h := rsum_abs_le (N-p) (f:=fun i => z i * z (i+p)) (by
    intro i
    unfold z
    split <;> split <;> decide)
  unfold corr
  omega


/-- Each top bit tests a specified correlation of the *actual* centre.
Multiplying by -1 swaps the upper and lower tests. -/
theorem probe {k l s a x n : Nat} (size : n+1 = 2^k+2^l)
    (h : Prefix s (n+1) (n+1) a x) (small : n+1 ≤ 1000000)
    {p cap : Nat} (hp : 0 < p) (le : p ≤ n) (hc : cap ≤ 1000000)
    {b : Int} (hb : b = 1 ∨ b = -1) :
    (flag n (b * value k l s) cap).testBit (22*(n-p)+21) = true ↔
      (cap:Int) < b * corr (n+1) p := by
  let f := fun i => corr (n+1) (n-i)
  obtain ⟨q,hq⟩ := actual size h
  change value k l s = ev n f + f n * base^n + base^(n+1)*q at hq
  have e : b * value k l s = ev n (fun i => b * f i) + base^n*(b*(f n+base*q)) := by
    have v := linear n b 0 f f
    simp only [Int.zero_mul, Int.add_zero] at v
    rw [v,hq,Int.pow_succ]
    grind
  have bound : ∀ j < n, -1000000 ≤ b*f j ∧ b*f j ≤ 1000000 := by
    intro j _
    have := corr_range (n+1) (n-j)
    unfold f
    rcases hb with rfl|rfl <;> simp only [Int.one_mul,Int.neg_mul] <;> omega
  rw [detect (by omega) hc e bound]
  simp only [f, Nat.sub_sub_self le]

end Thirty.Radix

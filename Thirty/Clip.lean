module
public import Thirty.Radix

/-!
# Sum the positive parts of a complete packed autocorrelation

The top bit of each offset digit indicates a nonnegative coefficient.
Filter the lower bits, then sum even and odd addresses modulo b²−1.
-/

@[expose] public section
namespace Thirty.Clip
open Ruliology.CellularAutomata Rule30SourceEnergy Radix

private theorem chunk (x y a b : Nat) (ha : a < 2^22) (hb : b < 2^22) :
    ((a+2^22*x) &&& (b+2^22*y)) = (a &&& b) + 2^22*(x &&& y) := by
  rw [← Nat.mod_add_div ((a+2^22*x) &&& (b+2^22*y)) (2^22),
    Nat.and_mod_two_pow,← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb,Nat.add_mul_div_left _ _ (by decide),Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb, Nat.zero_add,Nat.zero_add]

private theorem pieces {n x : Nat} {f : Nat → Int}
    (hx : (x:Int) = ev (n+1) f) (hf : ∀ i < n+1, 0 ≤ f i ∧ f i < base) :
    (x:Int) = f 0 + base*ev n (fun i => f (1+i)) ∧
    x = (f 0).toNat + 2^22 * (ev n (fun i => f (1+i))).toNat := by
  have t := (noCarry (n:=n) (f:=fun i => f (1+i)) (fun i hi => hf _ (by omega))).1
  rw [peel, Int.mul_comm _ base] at hx
  have := hf 0 (by omega)
  unfold base at *
  exact ⟨hx, by omega⟩

private theorem bitwise {n x y : Nat} {f g : Nat → Int}
    (hx : (x:Int) = ev n f) (hy : (y:Int) = ev n g)
    (hf : ∀ i < n, 0 ≤ f i ∧ f i < base) (hg : ∀ i < n, 0 ≤ g i ∧ g i < base) :
    ((x &&& y : Nat):Int) = ev n (fun i => ((f i).toNat &&& (g i).toNat : Nat)) := by
  induction n generalizing x y f g with
  | zero =>
    simp [ev] at hx hy
    simp [ev,hx,hy]
  | succ n ih =>
    let F := fun i => f (1+i)
    let G := fun i => g (1+i)
    have ff (i) (hi : i<n) : 0 ≤ F i ∧ F i < base := hf _ (by omega)
    have gg (i) (hi : i<n) : 0 ≤ G i ∧ G i < base := hg _ (by omega)
    have p := ih (Int.toNat_of_nonneg (noCarry ff).1) (Int.toNat_of_nonneg (noCarry gg).1) ff gg
    have af := hf 0 (by omega)
    have ag := hg 0 (by omega)
    unfold base at af ag
    rw [(pieces hx hf).2, (pieces hy hg).2, chunk _ _ _ _ (by omega) (by omega),peel]
    rw [Int.natCast_add,Int.natCast_mul, p,Int.mul_comm _ base]
    rfl

def positive (n : Nat) (v : Int) : Nat :=
  let u := 2097152 * unitWord n
  let x := ((v + u) % (base^n)).toNat
  x &&& (((x &&& u) / 2097152)*2097151)

private theorem topBit (x : Nat) (h : x < 4194304) :
    x &&& 2097152 = if 2097152 ≤ x then 2097152 else 0 := by
  change x &&& 2^21 = if 2097152 ≤ x then 2^21 else 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  by_cases e : 21=i
  · subst i
    rw [Nat.testBit_eq_decide_div_mod_eq]
    split
    · rw [Nat.testBit_two_pow]; simp; omega
    · simp; omega
  · split
    · rw [Nat.testBit_two_pow]; simp [e]
    · simp [e]

private theorem trimBit (x : Nat) (h : x < 4194304) :
    x &&& (if 2097152 ≤ x then 2097151 else 0) = x-2097152 := by
  split
  · rw [show 2097151 = 2^21-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · rw [Nat.and_zero]
    omega

private theorem scalar (n : Nat) (v : Int) (f : Nat → Int) :
    ev n (fun i => v*f i) = v*ev n f := by
  simpa using linear n v 0 f f

theorem positive_ok {n : Nat} {v q : Int} {f : Nat → Int}
    (eq : v = ev n f + base^n*q) (bd : ∀ i < n, -1000000 ≤ f i ∧ f i ≤ 1000000) :
    (positive n v : Int) = ev n (fun i => max 0 (f i)) := by
  let u := 2097152 * unitWord n
  let x := ((v+u) % base^n).toNat
  let g := fun i => f i + 2097152
  let a := fun i => if 0 ≤ f i then (1:Int) else 0
  have gu : (u:Int) = ev n (fun _ => 2097152) := by
    simpa only [Int.mul_one, ←unit_ok, u,Int.natCast_mul,show ((2097152:Nat):Int) = 2097152 by rfl] using
      (scalar n 2097152 (fun _ => 1)).symm
  have gb (i : Nat) (hi : i<n) : 0 ≤ g i ∧ g i < base := by
    have := bd i hi
    unfold g base;omega
  have gx : (x:Int) = ev n g := by
    have h : v+u = ev n g + base^n*q := by
      have e := linear n 1 1 f (fun _ => 2097152)
      simp only [Int.one_mul] at e
      unfold g
      rw [e,gu,eq];grind
    have he := noCarry gb
    unfold x
    rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt he.1 he.2, Int.toNat_of_nonneg he.1]
  have mult : ((x &&& u : Nat):Int) = 2097152 * ev n a := by
    rw [bitwise gx gu gb (fun _ _ => by decide),← scalar]
    unfold ev
    apply rsum_congr
    intro i hi
    have b := gb i hi
    unfold base at b
    dsimp only
    rw [show Int.toNat 2097152 = 2097152 by rfl]
    rw [topBit _ (by omega)]
    dsimp only [a,g]
    split <;> split <;> first | rfl | omega
  have mask : (↑(((x &&& u) / 2097152)*2097151:Nat):Int) =
      ev n (fun i => 2097151*a i) := by
    rw [Int.natCast_mul, Int.natCast_ediv, mult, scalar]
    change 2097152 * ev n a / 2097152 * 2097151 = _
    rw [Int.mul_ediv_cancel_left _ (by decide : (2097152:Int) ≠ 0), Int.mul_comm]
  have small : ∀ i < n, 0 ≤ 2097151*a i ∧ 2097151*a i < base := by
    intro i _
    unfold a;split <;> decide
  unfold positive
  rw [bitwise gx mask gb small]
  unfold ev
  apply rsum_congr
  intro i hi
  have b := gb i hi
  unfold base at b
  have e : (2097151*a i).toNat = if 2097152 ≤ (g i).toNat then 2097151 else 0 := by
    unfold a g;split <;> split <;> omega
  dsimp only
  rw [e, trimBit _ (by omega)]
  apply congrArg (fun y : Int => y * base^i)
  unfold g;omega

def evenMask (k : Nat) := (2^(44*k)-1) / 4194305

private theorem shape (k : Nat) :
    2^(44*k) = 4194305*evenMask k + 1 ∧
    evenMask (k+1) = 4194303+4194304*(0+4194304*evenMask k) := by
  have rep (d : Nat) : 2^(44*d) = 4194305*evenMask d+1 := by
    induction d with
    | zero => decide
    | succ d ih =>
      unfold evenMask
      rw [Nat.mul_succ,Nat.pow_add,ih]
      omega
  have h := rep (k+1)
  rw [Nat.mul_succ,Nat.pow_add,rep k] at h
  exact ⟨rep k, by omega⟩

def mix (k x : Nat) : Int :=
  let e := x &&& evenMask k
  (e:Int) + ((x:Int)-e)/base

private theorem step (k a b y : Nat) (ha : a < 2^22) (hb : b < 2^22) (hy : k = 0 → y = 0) :
    mix (k+1) (a+4194304*(b+4194304*y)) =
      (a:Int)+b+17592186044416*mix k y := by
  unfold mix
  rw [(shape k).2,chunk _ _ _ _ ha (by decide),chunk _ _ _ _ hb (by decide),
    Nat.and_zero,show 4194303 = 2^22-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt ha]
  unfold base
  have e : (y &&& evenMask k) % 4194304 = y % 4194304 := by
    change (y &&& evenMask k) % (2^22) = _
    rw [Nat.and_mod_two_pow]
    have h : evenMask k % 2^22 = 2^22-1 ∨ y = 0 := by
      cases k with
      | zero => right;exact hy rfl
      | succ k => left; rw [(shape k).2];omega
    rcases h with he|he
    · rw [he,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod]
    · simp [he]
  dsimp only
  omega

private theorem collect {n x : Nat} {f : Nat → Int} (hx : (x:Int) = ev (2*n) f)
    (hf : ∀ i < 2*n, 0 ≤ f i ∧ f i < base) :
    mix n x % 17592186044415 = rsum (2*n) f % 17592186044415 := by
  induction n generalizing x f with
  | zero =>
    simp [ev] at hx
    rw [hx]
    rw [rsum_zero];decide
  | succ k ih =>
    rw [Nat.mul_succ] at hx hf ⊢
    let g := fun i => f (1+i)
    let w := fun i => g (1+i)
    have hg (i) (hi : i<2*k+1) : 0 ≤ g i ∧ g i < base := hf _ (by omega)
    have hw (i) (hi : i<2*k) : 0 ≤ w i ∧ w i < base := hg _ (by omega)
    have tail := Int.toNat_of_nonneg (noCarry hg).1
    have u := ih (Int.toNat_of_nonneg (noCarry hw).1) hw
    have h0 := hf 0 (by omega)
    have h1 := hg 0 (by omega)
    unfold base at h0 h1
    have e : x = (f 0).toNat+4194304*((g 0).toNat+4194304*(ev (2*k) w).toNat) := by
      rw [(pieces hx hf).2]
      change _ + 4194304*(ev (2*k+1) g).toNat = _
      rw [(pieces tail hg).2]
    have r : rsum (2*k+2) f = f 0 + g 0 + rsum (2*k) w := by
      rw [Nat.add_comm (2*k),rsum_split,rsum_succ 1,rsum_succ 0,rsum_zero, Int.zero_add]
      have hh (i : Nat) : f (2+i) = w i := by unfold w g;rw [← Nat.add_assoc]
      simp only [hh];rfl
    rw [e,step _ _ _ _ (by omega) (by omega) (by intro eq;rw [eq];simp [ev]),r,Int.toNat_of_nonneg h0.1,Int.toNat_of_nonneg h1.1]
    have reduce (a b : Int) :
        (a + 17592186044416*b) % 17592186044415 = (a+b%17592186044415)%17592186044415 := by
      rw [show a+17592186044416*b = (a+b)+17592186044415*b by omega,
        Int.add_mul_emod_self_left,Int.add_emod_emod]
    rw [reduce, u, Int.add_emod_emod]

def total (k : Nat) (v : Int) : Int :=
  mix k (positive (2*k) v) % 17592186044415

theorem total_ok {k l s a x r : Nat} (size : 2*r = 2^k+2^l)
    (h : Prefix s (2*r) (2*r) a x) (hn : 2*r ≤ 1000000) :
    total r (value k l s) =
      rsum (2*r) (fun i => max 0 (corr (2*r) (2*r-1-i))) := by
  let f := fun i => corr (2*r) (2*r-1-i)
  obtain ⟨q,hq⟩ := actual size h
  have lim (i : Nat) (_hi : i < 2*r) : -1000000 ≤ f i ∧ f i ≤ 1000000 := by
    have := corr_range (2*r) (2*r-1-i)
    dsimp only [f];omega
  have g (i : Nat) (hi : i < 2*r) : 0 ≤ max 0 (f i) ∧ max 0 (f i) < base := by
    have := lim i hi
    unfold base;omega
  have hi : (rsum (2*r) fun i => max 0 (f i)) ≤ rsum (2*r) (fun _ => 1000000) :=
    rsum_le_rsum _ (fun i le => by have := lim i le;omega)
  rw [rsum_const] at hi
  exact (collect (positive_ok hq lim) g).trans
    (Int.emod_eq_of_lt (rsum_nonneg _ fun i le => (g i le).1) (by unfold f at hi;omega))

end Thirty.Clip

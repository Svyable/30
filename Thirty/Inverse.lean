module
public import Thirty.Width

/-!
# Lifted period tests at the first free inverse bit

To test a candidate period p, allow the observed repeat length d to be
a multiple of p just beyond the support radius T. Only inverse depth d
is read. For the single black seed this is exactly the discrepancy at lag d.
Two aligned tests detect every failure at lag p. The required slack 3p is
optimal among tests of this form on general binary words.
-/

@[expose] public section
namespace Thirty.Inverse
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Prize
open Width

/-- The Boolean derivative at the last argument of the inverse triangle is one. -/
theorem last (R : Int → Bool) (w v : Nat → Bool) (m t : Nat)
    (h : ∀ i < m+t, w i = v i) :
    xor (lc R w m t) (lc R v m t) = xor (w (m+t)) (v (m+t)) := by
  induction m generalizing t with
  | zero => simp [lc]
  | succ m ih =>
    have cancel (a b c : Bool) : xor (xor a c) (xor b c) = xor a b := by
      cases a <;> cases b <;> cases c <;> rfl
    cases m with
    | zero =>
      rw [lc,lc,ycol,ycol,h t (by omega),rh_congr R t (fun i hi => h i (by omega)) 1,
        cancel, show 0+1+t = t+1 by omega]
    | succ m =>
      rw [lc,lc,lc_congr R (c:=w) (c':=v) (m+1) t (fun i hi => h i (by omega)),
        lc_congr R (c:=w) (c':=v) m t (fun i hi => h i (by omega)),cancel,
        ih (t+1) (fun i hi => h i (by omega)),show m+1+(t+1)=m+1+1+t by omega]

/-- A mismatch after an exact prefix is transported, without delay or sign loss,
to a black inverse bit outside the support. -/
theorem law {T d : Nat} (hd : T < d) {w : Nat → Bool}
    (h : ∀ i < d, w i = center (T+i)) :
    lc (cell T) w d 0 = xor (w d) (center (T+d)) := by
  have e := last (cell T) w (fun i => center (T+i)) d 0 h
  rw [reconstruction T d (fun i => center (T+i)) (fun _ _ => rfl),
      cell_eq_false_of_lt _ _ (by omega),Bool.xor_false] at e
  exact e

def probe (T d : Nat) := lc (cell T) (replay T d) d 0

theorem probe_eq {T d : Nat} (hd : T < d) :
    probe T d = xor (center T) (center (T+d)) := by
  have h (i : Nat) (hi : i < d) : replay T d i = center (T+i) := by
    rw [replay,Nat.mod_eq_of_lt hi]
  rw [probe, law hd h, replay, Nat.mod_self, Nat.add_zero]

/-- At every depth after the support radius the inverse and temporal
first discrepancies coincide, provided their common prefix is long enough. -/
theorem exact_horizon {T q : Nat} (hq : T < q) (n : Nat) :
    (∀ d : Nat, T < d → d ≤ n → lc (cell T) (replay T q) d 0 = false) ↔
      (∀ i : Nat, i ≤ n → replay T q i = center (T+i)) := by
  constructor
  · intro clean i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases e : i < q
      · rw [replay,Nat.mod_eq_of_lt e]
      have t := clean i (by omega) hi
      rw [law (by omega) (fun j hj => ih j hj (by omega))] at t
      exact (show ∀ a b : Bool, xor a b = false → a=b by decide) _ _ t
  · intro agree d hd hn
    rw [reconstruction T d _ (fun i hi => agree i (by omega)),cell_eq_false_of_lt _ _ (by omega)]

/-- A common future endpoint cancels, leaving exactly the requested lag. -/
theorem aligned {T p q : Nat} (hq : T+p < q) :
    xor (probe T (q+p)) (probe (T+p) q) = xor (center T) (center (T+p)) := by
  rw [probe_eq (by omega),probe_eq hq,show T+(q+p) = T+p+q by omega]
  exact (show ∀ a b c : Bool, xor (xor a c) (xor b c) = xor a b by decide) _ _ _

/-- Only the first and third p-wide bands are used. -/
def Band (p s : Nat) : Prop := 0 < s ∧ (s ≤ p ∨ (2*p < s ∧ s ≤ 3*p))

def Fires (p T : Nat) : Prop :=
  ∃ s, Band p s ∧ p ∣ T+s ∧ probe T (T+s) = true

theorem detect {T p : Nat} (hp : 0 < p) (fail : center (T+p) ≠ center T) :
    Fires p T ∨ Fires p (T+p) := by
  let q := p*(T/p+2)
  have bound : T+p < q ∧ q ≤ T+2*p := by
    have := Nat.div_add_mod T p
    have := Nat.mod_lt T hp
    unfold q
    rw [Nat.mul_add];omega
  have dv : p ∣ q := Nat.dvd_mul_right p _
  have clash := aligned bound.1
  have hit : probe T (q+p) = true ∨ probe (T+p) q = true := by
    exact (show ∀ a b c d : Bool, xor a b = xor c d → d ≠ c → a = true ∨ b = true by decide)
      _ _ _ _ clash fail
  rcases hit with left|right
  · left
    refine ⟨q+p-T, by unfold Band;omega, ?_⟩
    rw [Nat.add_sub_of_le (show T ≤ q+p by omega)]
    exact ⟨Nat.dvd_add dv (Nat.dvd_refl _),left⟩
  · right
    refine ⟨q-(T+p),by unfold Band;omega,?_⟩
    rw [Nat.add_sub_of_le (show T+p ≤ q by omega)]
    exact ⟨dv,right⟩

theorem lift {f : Nat → Bool} {p Q : Nat} (per : ∀ t ≥ Q, f (t+p) = f t)
    (t : Nat) (ht : Q ≤ t) (k : Nat) : f (t+p*k) = f t := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,per _ (by omega),ih]

theorem tail {p Q : Nat} (hp : 0 < p) :
    (∀ t ≥ Q, center (t+p) = center t) ↔ ∀ T ≥ Q, ¬ Fires p T := by
  constructor
  · rintro per T hT ⟨s,band,dv,bit⟩
    rw [probe_eq (show T < T+s by have := band.1;omega)] at bit
    obtain ⟨k,hk⟩ := dv
    have e := lift per T hT k
    rw [← hk] at e
    rw [e] at bit
    exact (show ∀ a : Bool, xor a a ≠ true by decide) _ bit
  · intro silent t ht
    apply Classical.byContradiction
    intro bad
    exact (detect hp bad).elim (silent t ht) (silent (t+p) (by omega))

theorem criterion : Problem1 ↔ ∀ p : Nat, 0 < p → ∀ Q : Nat, ∃ T ≥ Q, Fires p T := by
  constructor
  · intro openSeed p hp Q
    apply Classical.byContradiction
    intro no
    exact openSeed ⟨Q,p,hp,(tail hp).mpr fun T ht h => no ⟨T,ht,h⟩⟩
  · rintro h ⟨Q,p,hp,per⟩
    obtain ⟨T,ht,b⟩ := h p hp Q
    exact (tail hp).mp per T ht b

/-! ## Lower bound for the comparison method on arbitrary binary traces -/

/-- Read the second most significant bit, treating small inputs as zero. -/
def fork (n : Nat) : Bool :=
  if n ≤ 3 then decide (n = 3) else fork (n/2)
termination_by n
decreasing_by omega

theorem children {n : Nat} (hn : 2 ≤ n) :
    fork (2*n) = fork n ∧ fork (2*n+1) = fork n := by
  constructor
  · rw [fork,ite_eq_right (by omega),show 2*n/2 = n by omega]
  · rw [fork,ite_eq_right (by omega),show (2*n+1)/2 = n by omega]

private theorem power (j : Nat) : j+1 ≤ 2^j := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ];omega

private theorem block (j t : Nat) (lo : 2*2^j ≤ t) (hi : t < 4*2^j) :
    fork t = decide (3*2^j ≤ t) := by
  induction j generalizing t with
  | zero =>
    simp only [Nat.pow_zero] at lo hi
    rw [fork,ite_eq_left (by omega)]
    simp only [Nat.pow_zero]
    simp only [show t = 3 ↔ 3*1 ≤ t by omega]
  | succ j ih =>
    rw [Nat.pow_succ] at lo hi ⊢
    have := power j
    rw [fork,ite_eq_right (by omega),ih (t/2) (by omega) (by omega)]
    simp only [show 3*2^j ≤ t/2 ↔ 3*(2^j*2) ≤ t by omega]

private theorem jump (a Q q : Nat) (hq : 0 < q) :
    ∃ i ≥ Q, fork (i+a) = false ∧ fork (i+q+a) = true := by
  let j := a+Q+q
  have e := power (a+Q+q)
  change a+Q+q+1 ≤ 2^j at e
  refine ⟨3*2^j-q-a,by omega,?_⟩
  rw [block j _ (by omega) (by omega),block j _ (by omega) (by omega),
    decide_eq_false (by omega),decide_eq_true (by omega)]
  exact ⟨rfl,rfl⟩

def witness (p r a t : Nat) := if t%p = r then fork (t/p+a) else false

private theorem read {p r : Nat} (hr : r<p) (a i : Nat) :
    witness p r a (p*i+r) = fork (i+a) := by
  rw [witness,Nat.add_comm (p*i),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,
    ite_eq_left rfl,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hr,Nat.zero_add]

theorem no_period {p r : Nat} (hr : r<p) (a : Nat) :
    ¬ EventuallyPeriodic (witness p r a) := by
  rintro ⟨Q,q,hq,per⟩
  obtain ⟨i,hi,b,w⟩ := jump a Q q hq
  have lower := Nat.le_mul_of_pos_left i (show 0 < p by omega)
  have eq := lift per (p*i+r) (by omega) p
  rw [Nat.mul_comm q p,show p*i+r+p*q=p*(i+q)+r by rw [Nat.mul_add];omega,
    read hr,read hr,b,w] at eq
  contradiction

/-- If a residue can see at most two consecutive admissible slacks then
a genuinely nonperiodic binary sequence can pass all these equality tests. -/
theorem obstruction {p r a : Nat} (hr : r<p) (S : Nat → Prop)
    (sparse : ∀ s, S s → p ∣ r+s → r+s = p*a ∨ r+s = p*(a+1)) :
    ∃ f : Nat → Bool, ¬ EventuallyPeriodic f ∧
      ∀ T ≥ 2*p, ∀ s, S s → p ∣ T+s → f (T+(T+s)) = f T := by
  refine ⟨witness p r a,no_period hr a,?_⟩
  intro T hT s hs hd
  by_cases yes : T%p = r
  · let k := T/p
    have repr : p*k+r = T := by rw [← yes];exact Nat.div_add_mod T p
    have hk : 2 ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr hT
    have dv : p ∣ r+s := by
      rw [← yes]
      exact Nat.dvd_of_mod_eq_zero (by rw [Nat.mod_add_mod];exact Nat.mod_eq_zero_of_dvd hd)
    have u := children (show 2 ≤ k+a by omega)
    rcases sparse _ hs dv with one|two
    · have h : T+(T+s) = p*(2*k+a)+r := by
        rw [Nat.mul_add, Nat.mul_left_comm p 2];omega
      rw [h,read hr,← repr,read hr,show 2*k+a+a = 2*(k+a) by omega]
      exact u.1
    · rw [Nat.mul_succ] at two
      have h : T+(T+s) = p*(2*k+a+1)+r := by
        rw [Nat.mul_succ,Nat.mul_add, Nat.mul_left_comm p 2];omega
      rw [h,read hr,← repr,read hr,show 2*k+a+1+a = 2*(k+a)+1 by omega]
      exact u.2
  · obtain ⟨u,hu⟩ := hd
    have e : (T+(T+s))%p = T%p := by rw [hu,Nat.add_mul_mod_self_left]
    rw [witness,witness,e,ite_eq_right yes,ite_eq_right yes]

/-- Sharpness among general binary traces, not a Rule 30 configuration. -/
theorem sharp {p : Nat} (hp : 0 < p) :
    ∃ f : Nat → Bool, ¬ EventuallyPeriodic f ∧
      ∀ T ≥ 2*p, ∀ s : Nat, (0 < s ∧ s < 3*p) → p ∣ T+s → f (T+(T+s)) = f T := by
  apply obstruction (r:=0) (a:=1) hp
  rintro s ⟨pos,lt⟩ ⟨k,e⟩
  have bound : k < 3 := by
    by_cases h : 3 ≤ k
    · have := Nat.mul_le_mul_left p h
      omega
    · omega
  have : 0 < k := by
    apply Classical.byContradiction
    intro k0
    rw [show k = 0 by omega,Nat.mul_zero] at e
    omega
  rcases (show k = 1 ∨ k = 2 by omega) with h|h
  · rw [h] at e
    exact Or.inl e
  · rw [h] at e
    exact Or.inr e

end Thirty.Inverse

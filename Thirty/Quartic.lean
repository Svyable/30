module
public import Thirty.Phase

/-!
# One fixed family of tests for the actual single seed

For k > 0 let m = 16k², N = 64k⁴. At each t below N sum the m signs
at t, t+k, ..., t+(m-1)k. Let E(k) be the sum of their squared votes.
We show that E(k) ≤ 3mN for all sufficiently large k would settle Problems
1 and 2 and give a logarithmic time lower bound. The estimate remains open.

Each scale has one prescribed length and one prescribed set of shifts.
No assertion about success at any other length is required.
-/

@[expose] public section
namespace Thirty.Quartic
open Ruliology.CellularAutomata Rule30Problem3 Rule30Prize Rule30SourceEnergy
open Thirty.Balance

def horizon (k : Nat) := 4*k*count k*k
def energy (k : Nat) : Int :=
  rsum (horizon k) (fun t => (votes (count k) (fun i => i*k) t)^2)
def Good (k : Nat) := energy k ≤ 3 * (count k : Int) * horizon k
def Estimate := ∃ K, ∀ k ≥ K, Good k

theorem quartic (k : Nat) : horizon k = 64*k^4 := by
  unfold horizon count
  grind

theorem certificate {k : Nat} (hk : 0 < k) (g : Good k) :
    Certificate k (horizon k) (fun i => i*k) := by
  have pos : 0 < 4*k*count k := Nat.mul_pos (Nat.mul_pos (by decide) hk)
    (Nat.pow_pos (Nat.mul_pos (by decide) hk))
  have e : width k (horizon k) = k := Nat.mul_div_cancel_left _ pos
  have bands : Bands (width k (horizon k)) (count k) (fun i => i*k) := by
    rw [e]
    intro i _
    rw [Nat.succ_mul]
    exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right hk⟩
  refine ⟨bands, ?_⟩
  unfold Good energy at g
  rw [energy_identity _ bands] at g
  grind

/-- Moving the endpoint by l changes the signed discrepancy by at most l. -/
theorem move (n l : Nat) :
    (2*(blackCount (n+l):Int) - (n+l:Nat)).natAbs ≤
      (2*(blackCount n:Int) - n).natAbs + l := by
  have hu := rsum_abs_le l (f := fun i => z (n+i))
    (fun i => by unfold z; split <;> omega)
  have h : D0 (n+l) = D0 n + rsum l (fun i => z (n+i)) := rsum_split n l z
  rw [sum_z,sum_z] at h
  omega

private theorem gap_poly (k : Int) (hk : 0 ≤ k) :
    k * (64*(k+1)^4 - 64*k^4) ≤ 4*(64*(k+1)^4) := by
  have h₂ : 0 ≤ k^2 := Int.pow_nonneg hk
  have h₃ : 0 ≤ k^3 := Int.pow_nonneg hk
  grind

theorem gap {k n : Nat} (lo : horizon k ≤ n) (hi : n < horizon (k+1)) :
    k * (n-horizon k) ≤ 4*n := by
  have h : k * (horizon (k+1) - horizon k) ≤ 4*horizon (k+1) := by
    have e := gap_poly k (by omega)
    rw [quartic, quartic]
    rw [quartic] at hi lo
    have lt : 64*k^4 ≤ 64*(k+1)^4 := by omega
    have : ((k:Nat):Int) * ((64*(k+1)^4-64*k^4:Nat):Int) ≤ ((4*(64*(k+1)^4):Nat):Int) := by
      rw [Int.natCast_sub lt]
      push_cast
      exact e
    exact_mod_cast this
  by_cases small : k ≤ 4
  · exact Nat.le_trans (Nat.mul_le_mul_right _ small) (Nat.mul_le_mul_left _ (by omega))
  have e := Nat.mul_le_mul_right (horizon (k+1)-n) (show 4 ≤ k by omega)
  rw [show horizon (k+1)-horizon k = n-horizon k+(horizon (k+1)-n) by omega,
    Nat.mul_add] at h
  omega

/-- One test at the left endpoint controls every intermediate prefix. -/
theorem interpolate {k n : Nat} (hk : 0 < k) (g : Good k)
    (lo : horizon k ≤ n) (hi : n < horizon (k+1)) :
    k * (2*(blackCount n:Int) - n).natAbs ≤ 5*n := by
  have e := move (horizon k) (n-horizon k)
  rw [Nat.add_sub_of_le lo] at e
  have h := Nat.mul_le_mul_left k e
  rw [Nat.mul_add] at h
  have := discrepancy_of_certificate hk (certificate hk g)
  have := gap lo hi
  omega

private theorem locate {K n : Nat} (lo : horizon K ≤ n) :
    ∃ k ≥ K, horizon k ≤ n ∧ n < horizon (k+1) := by
  suffices s : ∀ a, K ≤ a → n < horizon (a+1) →
      ∃ k ≥ K, horizon k ≤ n ∧ n < horizon (k+1) by
    have e := Nat.pow_le_pow_right (show 0 < n+1 by omega) (show 1 ≤ 4 by decide)
    rw [Nat.pow_one] at e
    have step := Nat.pow_le_pow_left (show n+1 ≤ n+K+1 by omega) 4
    exact s (n+K) (by omega) (by rw [quartic]; omega)
  intro a
  induction a with
  | zero => intro h h'; exact ⟨0,h,by rw [quartic]; simp,h'⟩
  | succ a ih =>
    intro h h'
    by_cases fits : horizon (a+1) ≤ n
    · exact ⟨_,h,fits,h'⟩
    · have ne : K ≠ a+1 := by intro e; rw [e] at lo; exact fits lo
      exact ih (by omega) (by omega)

theorem balance (h : Estimate) : Problem2 := by
  obtain ⟨K,good⟩ := h
  intro a ha
  refine ⟨horizon (K+5*a), fun n hn => ?_⟩
  obtain ⟨k,big,lo,hi⟩ := locate hn
  have e := interpolate (by omega) (good k (by omega)) lo hi
  have mul := Nat.mul_le_mul_right (2*(blackCount n:Int) - n).natAbs (show 5*a ≤ k by omega)
  rw [Nat.mul_assoc] at mul
  omega

/-- A looser energy budget still forces both colours in every class. -/
theorem split_budget {k d : Nat} (hk : 0 < k)
    (g : energy k ≤ 4*(k:Int)*count k*horizon k) (hd : d ∣ k)
    {r : Nat} (hr : r < d) :
    ∃ u v : Nat, k ≤ u ∧ u < 2*horizon k ∧ k ≤ v ∧ v < 2*horizon k ∧
      u%d = r ∧ v%d = r ∧ center u ≠ center v := by
  let a := 2*k*count k
  have pos : 0 < a := Nat.mul_pos (Nat.mul_pos (by decide) hk)
    (Nat.pow_pos (Nat.mul_pos (by decide) hk))
  have shape : horizon k = (a+a)*k := by unfold horizon a; grind
  have small {i : Nat} (hi : i < count k) : i*k < (a+a)*k := by
    apply Nat.mul_lt_mul_of_pos_right _ hk
    have h := Nat.mul_le_mul_right (count k) (show 1 ≤ 2*k by omega)
    rw [Nat.one_mul] at h
    unfold a
    omega
  have cap : energy k < (a:Int) * (count k:Int)^2 := by
    apply Int.lt_of_le_of_lt g
    rw [shape]
    have h : 8*k*k < count k := by
      have pp := Nat.mul_pos hk hk
      unfold count
      grind
    have h' : 8*(k:Int)*k < count k := by exact_mod_cast h
    have pos' : 0 < (a:Int)*(count k:Int) := Int.mul_pos (by omega) (by omega)
    have := Int.mul_lt_mul_of_pos_left h' pos'
    push_cast
    grind
  unfold energy at cap
  rw [shape] at cap ⊢
  have rk := Nat.lt_of_lt_of_le hr (Nat.le_of_dvd hk hd)
  obtain ⟨u,v,lu,hu,lv,hv,ru,rv,ne⟩ := split_of_energy (x:=fun i => i*k) small cap
    (fun i _ => Nat.dvd_mul_left k i) rk
  have reach := Nat.mul_le_mul_right k pos
  rw [Nat.one_mul] at reach
  refine ⟨u,v,by omega,hu,by omega,hv,?_,?_,ne⟩
  · rw [← Nat.mod_mod_of_dvd _ hd,ru,Nat.mod_eq_of_lt hr]
  · rw [← Nat.mod_mod_of_dvd _ hd,rv,Nat.mod_eq_of_lt hr]

/-- A successful scale k forces both colours in each class modulo
every divisor of k, between half the horizon and twice the horizon. -/
theorem split {k d : Nat} (hk : 0 < k) (g : Good k) (hd : d ∣ k)
    {r : Nat} (hr : r < d) :
    ∃ u v : Nat, k ≤ u ∧ u < 2*horizon k ∧ k ≤ v ∧ v < 2*horizon k ∧
      u%d = r ∧ v%d = r ∧ center u ≠ center v := by
  apply split_budget hk _ hd hr
  apply Int.le_trans g
  have small : (3:Int) ≤ 4*k := by omega
  exact Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_right small (by omega)) (by omega)

/-- For splitting alone it suffices to hit arbitrarily large multiples
of each modulus, even when there are arbitrarily large gaps. -/
def Multiples : Prop := ∀ d, 0 < d → ∀ L, ∃ k ≥ L, 0 < k ∧ Good k ∧ d ∣ k

theorem multiples (h : Estimate) : Multiples := by
  obtain ⟨K,good⟩ := h
  intro d hd L
  have e := Nat.mul_le_mul_right (K+L+1) hd
  rw [Nat.one_mul] at e
  exact ⟨d*(K+L+1),by omega,by omega,good _ (by omega),Nat.dvd_mul_right _ _⟩

theorem aperiodic (h : Multiples) : Problem1 := by
  rintro ⟨T,p,hp,per⟩
  obtain ⟨k,late,hk,g,div⟩ := h p hp T
  obtain ⟨u,v,lu,_,lv,_,ru,rv,ne⟩ := split hk g div hp
  have stable (t : Nat) (ht : T ≤ t) (j : Nat) : center (t+p*j) = center t := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, per _ (by omega), ih]
  apply ne
  rw [← stable u (by omega) (v/p), ← stable v (by omega) (u/p)]
  have := Nat.mod_add_div u p
  have := Nat.mod_add_div v p
  congr 1
  omega

theorem time (h : Multiples) {M : Machine} {T : Nat → Nat} (ok : Computes M center T)
    {n : Nat} (hn : 0 < n) : n.log2 + 2 ≤ T n := by
  let d := n.log2 + 1
  obtain ⟨k,late,hk,g,div⟩ := h (2^d) (Nat.two_pow_pos _) (2^(d-1))
  have flips : ∀ r < 2^d, Rays.Flip (2*horizon k) d r := by
    intro r hr
    obtain ⟨u,v,lu,hu,lv,hv,ru,rv,ne⟩ := split hk g div hr
    exact ⟨u,v,by omega,hu,by omega,hv,ru,rv,ne⟩
  exact Rays.steps flips ok (Nat.le_refl d) (Nat.log2_self_le (Nat.ne_of_gt hn))

/-- One open estimate suffices for two prizes, with a conditional time
bound below the target of the third. -/
theorem joint (h : Estimate) :
    Problem1 ∧ Problem2 ∧ ∀ (M : Machine) (T : Nat → Nat), Computes M center T →
      ∀ n, 0 < n → n.log2 + 2 ≤ T n :=
  ⟨aperiodic (multiples h),balance h,fun _ _ ok _ hn => time (multiples h) ok hn⟩

end Thirty.Quartic

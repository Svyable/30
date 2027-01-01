/-
SPDX-License-Identifier: Apache-2.0
Independent Rule 30 application by Sven Hardy Benson (AI-assisted).
Motivated by Keith Adler's Two Rings Suffice and its relative-drift viewpoint:
https://keithadler.github.io/lean-gct/Two-Rings-Suffice.pdf
Native Rule 30 evolution is the pinned Rule30PrizeKit realization API;
the finite collision lemma is Thirty.Returns.collision, not copied here.
No claim about the single-seed prize or nonprimitive drift is made.
-/

module

public import Thirty.Returns
public import Ruliology.CellularAutomata.Rule30Realization
import Init.Data.Nat.Gcd
import Init.Data.Nat.Div.Lemmas

@[expose] public section

namespace Thirty.PrimitiveDrift

open Ruliology.CellularAutomata Rule30Jen Rule30Realization

/-- A ring row represented on the integers: positions with the same residue
are the same physical site. -/
def RingRow (x : Int → Bool) (n : Nat) : Prop :=
  ∀ p q : Int, p % (n : Int) = q % (n : Int) → x p = x q

/-- An alternating column starting with the supplied color. -/
def alt (b : Bool) (t : Nat) : Bool :=
  if t % 2 = 0 then b else !b

/-- The native evolution commutes with spatial shifts. -/
theorem evol_shift (x : Int → Bool) (d : Int) : ∀ t p,
    evol (fun q => x (q + d)) t p = evol x t (p + d)
  | 0, _ => rfl
  | t+1, p => by
    rw [evol, evol_shift x d t (p-1), evol_shift x d t p, evol_shift x d t (p+1),
      show p-1+d = (p+d)-1 by omega, show p+1+d = (p+d)+1 by omega]
    rfl

/-- The native evolution has the time-composition law. -/
theorem evol_restart (x : Int → Bool) (s : Nat) : ∀ t p,
    evol (evol x s) t p = evol x (s + t) p
  | 0, _ => rfl
  | t+1, p => by
    rw [evol, evol_restart x s t (p-1), evol_restart x s t p, evol_restart x s t (p+1),
      ← Nat.add_assoc]
    rfl

/-- One relative return propagates to every nonnegative multiple of its
time and drift, without assuming the drift is primitive. -/
theorem relative_samples {x : Int → Bool} {L d : Nat}
    (h : ∀ p : Int, evol x L p = x (p + (d : Int))) :
    ∀ j : Nat, ∀ p : Int, evol x (j * L) p = x (p + (j * d : Nat))
  | 0, _ => by simp [evol]
  | j+1, p => by
    rw [Nat.succ_mul (j) L, ← evol_restart x (j * L) L p]
    have hj : evol x (j * L) = fun p => x (p + (j * d : Nat)) :=
      funext (relative_samples h j)
    rw [hj, evol_shift, h, Nat.succ_mul j d, Int.natCast_add]
    congr 1
    omega

/-- If a drift is coprime to the ring length, two ordered distinct
indices below n cannot produce the same residue. -/
theorem primitive_residue_separated {n d i j : Nat} (_hn : 0 < n)
    (hg : Nat.gcd n d = 1) (hij : i < j) (hj : j < n) :
    (i * d) % n ≠ (j * d) % n := by
  intro h
  obtain ⟨a, b, hab⟩ := Nat.mod_eq_mod_iff.mp h
  have he : (j-i)*d = (a-b)*n := by
    rw [Nat.sub_mul, Nat.sub_mul]
    omega
  have hd : n ∣ (j-i)*d := ⟨a-b, by rw [he, Nat.mul_comm]⟩
  have hsmall := (Nat.dvd_mul_gcd_iff_dvd_mul (k := n) (n := j-i) (m := d)).mpr hd
  rw [hg, Nat.mul_one] at hsmall
  have hle := Nat.le_of_dvd (by omega : 0 < j-i) hsmall
  omega

/-- Primitive drift visits every residue within n samples. The existing
finite collision theorem establishes surjectivity without any enumeration
of rows or a separate finite-group carrier. -/
theorem primitive_residue_cover {n d : Nat} (hn : 0 < n)
    (hg : Nat.gcd n d = 1) (i : Nat) (hi : i < n) :
    ∃ j < n, (j*d)%n = i := by
  apply Classical.byContradiction
  intro hmiss
  let f (j : Nat) := if j < n then (j*d)%n else i
  have hsmall : ∀ j ≤ n, f j < n := by
    intro j _
    by_cases hj : j < n
    · simp only [f, ite_eq_left hj]
      exact Nat.mod_lt _ hn
    · simp only [f, ite_eq_right hj]
      exact hi
  obtain ⟨a, b, hab, hb, he⟩ := Thirty.Returns.collision f hsmall
  have ha : a < n := by omega
  by_cases hb' : b < n
  · simp only [f, ite_eq_left ha, ite_eq_left hb'] at he
    exact primitive_residue_separated hn hg hab hb' he
  · simp only [f, ite_eq_left ha, ite_eq_right hb'] at he
    exact hmiss ⟨a, ha, he⟩

/-- Every integer coordinate has a representative among the primitive
drift samples. This is the exact residue equality, not just matching colors. -/
theorem primitive_integer_cover {n d : Nat} (hn : 0 < n)
    (hg : Nat.gcd n d = 1) (p : Int) :
    ∃ j < n, p % (n : Int) = ((j*d : Nat) : Int) % (n : Int) := by
  have h0 := Int.emod_nonneg p (by omega : (n : Int) ≠ 0)
  have hlt := Int.emod_lt_of_pos p (by omega : 0 < (n : Int))
  let i := (p % (n : Int)).toNat
  have hi : i < n := by dsimp [i]; omega
  obtain ⟨j, hj, he⟩ := primitive_residue_cover hn hg i hi
  refine ⟨j, hj, ?_⟩
  rw [Int.ofNat_mod_ofNat, he]
  dsimp [i]
  omega

/-- Under an alternating prefix, the color of every sampled point in the
drift subgroup is fixed by the parity of its sample time. This includes
nonprimitive drift and is the exact limited-scope statement for it. -/
theorem sampled_colors {x : Int → Bool} {n L d : Nat}
    (hrel : ∀ p : Int, evol x L p = x (p + (d : Int)))
    (hprefix : ∀ t ≤ n*L+2, evol x t 0 = alt (x 0) t) :
    ∀ j ≤ n, x (j*d : Nat) = alt (x 0) (j*L) := by
  intro j hj
  have ht := Nat.mul_le_mul_right L hj
  have he := hprefix (j*L) (by omega)
  rw [relative_samples hrel j 0, Int.zero_add] at he
  exact he

/-- A finite alternating prefix through nL+2 is incompatible with any
positive-time relative recurrence of primitive drift on an n-site ring.
No assumption on the spatial period being minimal is required. -/
theorem primitive_drift_excludes_prefix {x : Int → Bool} {n L d : Nat}
    (hn : 0 < n) (_hL : 0 < L) (hg : Nat.gcd n d = 1) (hrow : RingRow x n)
    (hrel : ∀ p : Int, evol x L p = x (p + (d : Int))) :
    ¬ ∀ t ≤ n*L+2, evol x t 0 = alt (x 0) t := by
  intro hprefix
  have hs := sampled_colors (n := n) hrel hprefix
  by_cases hL0 : L%2=0
  · have hc : ∀ p : Int, x p = x 0 := by
      intro p
      obtain ⟨j,hj,he⟩ := primitive_integer_cover hn hg p
      have hm : (j*L)%2=0 := by
        rw [Nat.mul_mod, hL0, Nat.mul_zero, Nat.zero_mod]
      rw [hrow p _ he, hs j (by omega), alt, ite_eq_left hm]
    have hz1 : ∀ p : Int, evol x 1 p = false := by
      intro p
      change rule (x (p-1)) (x p) (x (p+1)) = false
      rw [hc (p-1), hc p, hc (p+1)]
      cases x 0 <;> rfl
    have hz2 : evol x 2 0 = false := by
      change rule (evol x 1 (-1)) (evol x 1 0) (evol x 1 1) = false
      rw [hz1 (-1), hz1 0, hz1 1]
      rfl
    have ht1 := hprefix 1 (by omega)
    have ht2 := hprefix 2 (by omega)
    rw [hz1] at ht1
    rw [hz2] at ht2
    cases e : x 0 <;> simp [alt,e] at ht1 ht2
  · have hL1 : L%2=1 := by omega
    have hret : x (n*d : Nat) = x 0 := by
      apply hrow
      rw [Int.ofNat_mod_ofNat, Nat.mul_mod_right]
      simp
    have hn0 : n%2=0 := by
      have h := hs n (by omega)
      rw [hret, alt, Nat.mul_mod, hL1, Nat.mul_one, Nat.mod_mod] at h
      apply Classical.byContradiction
      intro hn1
      cases e : x 0 <;> simp [hn1,e] at h
    have hd1 : d%2=1 := by
      apply Classical.byContradiction
      intro hd
      have hn2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn0
      have hd2 : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
      have hh := Nat.dvd_gcd hn2 hd2
      rw [hg] at hh
      exact (by decide : ¬ (2:Nat) ∣ 1) hh
    have hn2I : (2 : Int) ∣ (n : Int) := by
      obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero hn0
      exact ⟨(q : Int), by omega⟩
    have hc : ∀ p : Int, x p = if p%2=0 then x 0 else !(x 0) := by
      intro p
      obtain ⟨j,hj,he⟩ := primitive_integer_cover hn hg p
      have he2 := congrArg (fun z : Int => z%2) he
      rw [Int.emod_emod_of_dvd _ hn2I, Int.emod_emod_of_dvd _ hn2I] at he2
      have hpar : p%2 = ((j%2 : Nat) : Int) := by
        rw [he2]
        change ((j*d : Nat) : Int) % ((2 : Nat) : Int) = ((j%2 : Nat) : Int)
        rw [← Int.natCast_emod, Nat.mul_mod, hd1, Nat.mul_one, Nat.mod_mod]
      have htime : j*L%2=j%2 := by
        rw [Nat.mul_mod, hL1, Nat.mul_one, Nat.mod_mod]
      rw [hrow p _ he, hs j (by omega), alt, htime]
      by_cases hj0 : j%2=0
      · have hp0 : p%2=0 := by omega
        simp only [hj0,hp0,ite_true]
      · have hp0 : p%2≠0 := by omega
        simp only [hj0,hp0,ite_false]
    have hfirst : evol x 1 0 = x 0 := by
      change rule (x (-1)) (x 0) (x 1) = x 0
      rw [hc (-1), hc 1]
      simp only [ite_eq_right (by decide : (-1:Int)%2≠0), ite_eq_right (by decide : (1:Int)%2≠0)]
      cases x 0 <;> rfl
    have ht := hprefix 1 (by omega)
    rw [hfirst] at ht
    cases e : x 0 <;> simp [alt,e] at ht

/-- Eternal fixed-site alternation is in particular excluded by the finite
prefix theorem. This is not a theorem about general space-time periodic orbits. -/
theorem primitive_drift_excludes_eternal {x : Int → Bool} {n L d : Nat}
    (hn : 0 < n) (hL : 0 < L) (hg : Nat.gcd n d = 1) (hrow : RingRow x n)
    (hrel : ∀ p : Int, evol x L p = x (p + (d : Int))) :
    ¬ ∀ t, evol x t 0 = alt (x 0) t := by
  intro h
  exact primitive_drift_excludes_prefix hn hL hg hrow hrel (fun t _ => h t)


/-- Ring-periodicity of arbitrary native rows is preserved by time evolution. -/
theorem evol_ring {x : Int → Bool} {n : Nat} (h : RingRow x n) :
    ∀ t, RingRow (evol x t) n
  | 0 => h
  | t+1 => by
    intro p q hpq
    have hleft : (p-1) % (n:Int) = (q-1) % (n:Int) := by
      rw [Int.sub_emod p 1 n, Int.sub_emod q 1 n, hpq]
    have hright : (p+1) % (n:Int) = (q+1) % (n:Int) := by
      rw [Int.add_emod p 1 n, Int.add_emod q 1 n, hpq]
    change rule (evol x t (p-1)) (evol x t p) (evol x t (p+1)) =
      rule (evol x t (q-1)) (evol x t q) (evol x t (q+1))
    rw [evol_ring h t _ _ hleft, evol_ring h t _ _ hpq, evol_ring h t _ _ hright]

/-- Seven-site row with black positions 1,4,5, found by an independent
finite scan. This is an explicit nonprimitive-drift counterexample. -/
def sevenRow (p : Int) : Bool := decide (p%7=1 ∨ p%7=4 ∨ p%7=5)

theorem seven_row_periodic : RingRow sevenRow 7 := by
  intro p q h
  unfold sevenRow
  change p % (7 : Int) = q % (7 : Int) at h
  rw [h]

theorem seven_cycle_at_residues :
    ∀ i : Fin 7, evol sevenRow 4 (i.val : Int) = sevenRow (i.val : Int) := by
  decide +kernel

theorem seven_cycle_return (p : Int) : evol sevenRow 4 p = sevenRow p := by
  have h0 := Int.emod_nonneg p (by decide : (7:Int) ≠ 0)
  have hlt := Int.emod_lt_of_pos p (by decide : 0 < (7:Int))
  let i : Fin 7 := ⟨(p%7).toNat, by omega⟩
  have hv : (i.val : Int) = p%7 := by dsimp [i]; omega
  have he : p%7 = (i.val : Int)%7 := by rw [hv, Int.emod_emod]
  rw [evol_ring seven_row_periodic 4 p _ he, seven_cycle_at_residues i,
    ← seven_row_periodic p _ he]

theorem seven_cycle_center_prefix :
    ∀ t : Fin 4, evol sevenRow t.val 0 = alt (sevenRow 0) t.val := by
  decide +kernel

/-- A genuine seven-site orbit with relative return L=4, d=0 has an
eternally alternating center. Primitivity must not be dropped. -/
theorem seven_cycle_alternates :
    ∀ t : Nat, evol sevenRow t 0 = alt (sevenRow 0) t := by
  intro t
  have hrel : ∀ p : Int, evol sevenRow 4 p = sevenRow (p + (0 : Int)) := by
    intro p
    simpa only [Int.add_zero] using seven_cycle_return p
  have hr (j : Nat) : evol sevenRow (j*4) = sevenRow := by
    funext p
    simpa only [Nat.mul_zero, Int.natCast_zero, Int.add_zero] using
      (relative_samples (L := 4) (d := 0) hrel j p)
  have htime : t = (t/4)*4+t%4 := by omega
  have hpar : (t%4)%2=t%2 := by omega
  calc
    evol sevenRow t 0 = evol sevenRow ((t/4)*4+t%4) 0 := congrArg (fun z => evol sevenRow z 0) htime
    _ = evol (evol sevenRow ((t/4)*4)) (t%4) 0 := (evol_restart sevenRow _ _ _).symm
    _ = alt (sevenRow 0) (t%4) := by
      rw [hr]
      exact seven_cycle_center_prefix ⟨t%4, Nat.mod_lt _ (by decide)⟩
    _ = alt (sevenRow 0) t := by simp only [alt, hpar]

end Thirty.PrimitiveDrift

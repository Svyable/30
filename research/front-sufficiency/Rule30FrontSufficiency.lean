module

public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30RecordFrontCube

/-!
# Limits of finite right-front evidence for the singleton center

The PrizeKit realization theorem constructs a genuine whole-line Rule 30
configuration agreeing with the singleton on an arbitrarily deep initial
right half-line, yet whose fixed center is eventually white. Locality
preserves every selected finite-depth front ray forever, not just a finite
observation window. Left-permutivity also gives the converse for a complete
finite front prefix at any one observation time.

The altered configuration is not the singleton and need not have finite
left support. This is a falsifier of an inference that discards that
premise, not a refutation or resolution of any Rule 30 prize.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FrontSufficiency
open Rule30Jen Rule30Realization Rule30LightCone
open Rule30RightRecordMaskOrder Rule30RecordFrontCube

/-- One observed diagonal value recovers the leftmost initial input when
every initially eastern cell is fixed. -/
theorem one_ray_forces_leftmost {x x' : Int → Bool} (t d : Nat)
    (hag : ∀ q : Int, -(d : Int) < q → x' q = x q)
    (hcell : evol x' t ((t : Int) - d) = evol x t ((t : Int) - d)) :
    x' (-(d : Int)) = x (-(d : Int)) := by
  by_cases hn : x' (-(d : Int)) = x (-(d : Int))
  · exact hn
  · have hf : x' (-(d : Int)) = !x (-(d : Int)) := by
      cases hx : x (-(d : Int)) <;> cases hx' : x' (-(d : Int)) <;> simp_all
    have h := evol_flip_leftmost (x := x) (x' := x') t ((t : Int) - d)
      (fun q hq _ => hag q (by omega))
      (by
        rw [show (t : Int) - d - (t : Int) = -(d : Int) by omega]
        exact hf)
    rw [hcell] at h
    exact False.elim (bool_eq_not_false _ h)

/-- Given the initial strictly-right half-line, a complete finite prefix of
the moving front at one arbitrary tick is exactly equivalent to the
corresponding finite extension of the initial half-line. -/
theorem front_prefix_iff {x x' : Int → Bool} (t D : Nat)
    (right : ∀ p : Int, 0 < p → x' p = x p) :
    (∀ d : Nat, d ≤ D → evol x' t ((t : Int) - d) = evol x t ((t : Int) - d)) ↔
      (∀ p : Int, -(D : Int) ≤ p → x' p = x p) := by
  constructor
  · intro hfront
    induction D with
    | zero =>
      have h0 := one_ray_forces_leftmost t 0
        (fun q hq => right q (by omega)) (hfront 0 (by omega))
      intro q hq
      by_cases he : q = 0
      · subst q
        simpa using h0
      · exact right q (by omega)
    | succ D ih =>
      have hp := ih (fun d hd => hfront d (by omega))
      have hb := one_ray_forces_leftmost t (D + 1)
        (fun q hq => hp q (by omega)) (hfront (D + 1) (by omega))
      intro q hq
      by_cases he : q = -((D + 1 : Nat) : Int)
      · rw [he]
        exact hb
      · exact hp q (by omega)
  · intro hin d hd
    exact evol_window (fun q hq _ => hin q (by omega))

/-- For every finite moving-front depth, a genuine whole-line evolution
has the singleton's initial right half-line, its entire front prefix at
all ticks, and its center through D, but is white at the center afterwards. -/
theorem finite_front_not_center_certificate (D : Nat) :
    ∃ x : Int → Bool,
      (∀ p : Int, -(D : Int) ≤ p → x p = seed p) ∧
      (∀ t d : Nat, d ≤ D → evol x t ((t : Int) - d) = cell t ((t : Int) - d)) ∧
      (∀ t : Nat, t ≤ D → evol x t 0 = cell t 0) ∧
      (∀ t : Nat, D < t → evol x t 0 = false) := by
  obtain ⟨x, hseed, hcenter, hwhite⟩ := seed_perturbation D
  refine ⟨x, hseed, ?_, hcenter, hwhite⟩
  intro t d hd
  rw [← evol_seed]
  exact (front_prefix_iff t D (fun p hp => hseed p (by omega))).mpr hseed d hd

/-- In particular, every finite consecutive record-ray cube used by the
singleton theorem persists, for all starts and odd strides, in one altered
whole-line evolution with eventually white fixed center. The witness may
depend on a and m; no single witness for all depths is claimed. -/
theorem record_cube_not_center_certificate (a m : Nat) :
    ∃ x : Int → Bool,
      (∀ t : Nat, 2 ^ (a + m) < t → evol x t 0 = false) ∧
      (∀ q t : Nat, q % 2 = 1 → ∀ target : Nat → Bool,
        ∃ j < 2 ^ m, ∀ i < m,
          evol x (t + (q * 2 ^ a) * j)
            (((t + (q * 2 ^ a) * j : Nat) : Int) - recordIndex (a + i)) = target i) := by
  obtain ⟨x, _, hfront, _, hwhite⟩ := finite_front_not_center_certificate (2 ^ (a + m))
  refine ⟨x, hwhite, ?_⟩
  intro q t hq target
  obtain ⟨j, hj, hc⟩ := ray_cube a q t m hq target
  refine ⟨j, hj, ?_⟩
  intro i hi
  have hb := recordIndex_bound (a + i)
  have hp : 2 ^ (a + i + 1) ≤ 2 ^ (a + m) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [hfront _ _ (Nat.le_trans hb hp)]
  exact hc i hi

end Ruliology.CellularAutomata.Rule30FrontSufficiency

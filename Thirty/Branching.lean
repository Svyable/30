module

public import Thirty.Returns
public import Ruliology.CellularAutomata.Rule30MaskedJen

/-!
# A branching test for the single seed

At times T+i*p take any bounded state q(i), for instance the eastern
strip at the beginning of the block. Label the edge by the p OR-mask bits.
All the edges used below are observed within a specified finite interval.
-/

@[expose] public section
namespace Thirty.Branching

open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30MaskedJen
open Thirty.Returns

def mask (T p i : Nat) : Fin p → Bool := fun k => orCol 0 (T + i*p + k.val)

def edges (T p : Nat) (q : Nat → Nat) (H x y : Nat) (w : Fin p → Bool) : Prop :=
  ∃ i, i < H ∧ q i = x ∧ q (i+1) = y ∧ mask T p i = w

/-- Number of whole blocks read. -/
def horizon (T p M : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * (horizon T p M n + M) + (T / p + 1)

variable {T p M : Nat}

private theorem grows {i j : Nat} (h : i ≤ j) :
    horizon T p M i ≤ horizon T p M j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [horizon]; have : 0 ≤ T/p := Nat.zero_le _; omega

/-- A return spanning one doubling step contradicts simultaneous periodicity
of the centre and all mask blocks in its interior. -/
private theorem breakMask (hp : 0 < p) {a b d : Nat} (hd : 0 < d)
    (endb : 2 * (T + (a+d)*p) ≤ T + b*p)
    (hc : ∀ t, T ≤ t → t+p ≤ T+b*p → center (t+p) = center t)
    (hm : ∀ i, a ≤ i → i+d < b → mask T p i = mask T p (i+d)) : False := by
  have mult : ∀ k t, T ≤ t → t + k*p ≤ T + b*p →
      center (t+k*p) = center t := by
    intro k
    induction k with
    | zero => intros; simp
    | succ k ih =>
      intro t ht he
      rw [Nat.succ_mul, ← Nat.add_assoc] at he ⊢
      rw [hc _ (by omega) he, ih t ht (by omega)]
  have dp := Nat.mul_pos hd hp
  rw [Nat.add_mul] at endb
  apply window_jen (t₁ := T + a*p) (t₂ := T + (a+d)*p) (by rw [Nat.add_mul]; omega)
  · intro s hs
    rw [Nat.add_mul] at hs ⊢
    rw [show T+(a*p+d*p)+s = T+a*p+s+d*p by omega]
    exact (mult d _ (by omega) (by omega)).symm
  · intro s hs
    rw [Nat.add_mul] at hs ⊢
    have div : s/p*p + s%p = s := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
    have fit : a+s/p+d < b := by
      apply Nat.lt_of_mul_lt_mul_right (a := p)
      rw [Nat.add_mul, Nat.add_mul]
      omega
    have bit := congrFun (hm (a+s/p) (Nat.le_add_right _ _) fit) ⟨s%p, Nat.mod_lt s hp⟩
    simp only [mask, Nat.add_mul] at bit
    rwa [show T+a*p+s = T+(a*p+s/p*p)+s%p by omega,
         show T+(a*p+d*p)+s = T+(a*p+s/p*p+d*p)+s%p by omega]

/-- Every graph accepting the observed block path must branch by this
deadline if the centre keeps its proposed period through the endpoint. -/
theorem force (hp : 0 < p) (q : Nat → Nat) (small : ∀ i, q i < M)
    (hc : ∀ t, T ≤ t → t+p ≤ T + horizon T p M M * p → center (t+p) = center t) :
    Branch (edges T p q (horizon T p M M)) M := by
  apply Classical.byContradiction
  intro rigid
  let H := horizon T p M
  obtain ⟨i, j, hij, hj, eq⟩ := collision (fun n => q (H n)) (fun _ _ => small _)
  let a := H i
  let b := H j
  have big : 2 * (a + M) + (T/p+1) ≤ b := by
    have h := grows (T := T) (p := p) (M := M) hij
    rwa [horizon] at h
  have nonneg : 0 ≤ T/p := Nat.zero_le _
  have fin : b ≤ H M := grows hj
  have target : ∀ s t c, edges T p q (H M) s t c → t < M := by
    rintro s t c ⟨k, _, _, rfl, _⟩
    exact small _
  have step : ∀ n, a ≤ n → n < b →
      edges T p q (H M) (q n) (q (n+1)) (mask T p n) :=
    fun n _ hn => ⟨n, by omega, rfl, rfl, rfl⟩
  obtain ⟨d, hd, dm, hm⟩ := rigidity q (mask T p) (a := a) (b := b)
    (by omega) eq.symm small target step rigid
  apply breakMask hp hd (a := a) (b := b) _ _ hm
  · have scale := Nat.mul_le_mul_right p big
    have cost : T < (T/p+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    have dm' := Nat.mul_le_mul_right p dm
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul] at scale
    rw [Nat.add_mul]
    omega
  · intro t ht he
    have last : b*p ≤ horizon T p M M * p := Nat.mul_le_mul_right p fin
    exact hc t ht (by omega)

/-- The loops generate an injective language of legal walks using only
transitions seen before the finite deadline. -/
theorem binary (hp : 0 < p) (q : Nat → Nat) (small : ∀ i, q i < M)
    (hc : ∀ t, T ≤ t → t+p ≤ T + horizon T p M M * p → center (t+p) = center t) :
    ∃ (x d : Nat) (code : List Bool → List (Fin p → Bool)), 0 < d ∧ d ≤ 2*M ∧
      (∀ bs, Path (edges T p q (horizon T p M M)) x x (code bs) ∧
        (code bs).length = bs.length * d) ∧
      (∀ bs cs, code bs = code cs → bs = cs) :=
  (force hp q small hc).binary

/-- A sufficient target for Prize 1. The time A may depend on T and p. -/
theorem exclude
    (cert : ∀ T p : Nat, 0 < p →
      ∃ (A M : Nat) (q : Nat → Nat), T ≤ A ∧ (∀ i, q i < M) ∧
        ¬ Branch (edges A p q (horizon A p M M)) M) : Problem1 := by
  rintro ⟨T,p,hp,hc⟩
  obtain ⟨A,M,q,ha,small,bad⟩ := cert T p hp
  exact bad (force hp q small (fun t ht _ => hc t (by omega)))

end Thirty.Branching

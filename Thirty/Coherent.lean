module
public import Thirty.Dispatch

/-!
# A coherent family of hard inputs, one in every bit-length shell

The hypothesis is the dyadic part of Problem 1 only. By choosing a
child that supports arbitrarily deep disagreements, the residues at
*all* depths can be made consistent. The converse uses the exact
fixed-budget theorem in Dispatch. This does not give a superlogarithmic
lower bound or exclude any new periods unconditionally.
-/

@[expose] public section
namespace Thirty.Coherent
open Ruliology.CellularAutomata Rule30Problem3 Rule30Prize

/-- No power of two is a period after any transient. -/
def NoDyadic : Prop :=
  ∀ k T : Nat, ∃ n, T ≤ n ∧ center (n+2^k) ≠ center n

/-- At each depth k the same residue is hard for every correct
machine. All k-digit prefixes belong to one infinite bit string. -/
def HardPath (r : Nat → Nat) : Prop :=
  ∀ k, r k < 2^k ∧ r (k+1) % 2^k = r k ∧
    ∀ n, 2^(k-1) ≤ n → n % 2^k = r k →
      ∀ (M : Machine) (T : Nat → Nat), Computes M center T → k+1 ≤ T n

private def pair (k r d : Nat) : Prop :=
  ∃ m n, 2^d ≤ m ∧ 2^d ≤ n ∧ m % 2^d = n % 2^d ∧
    m % 2^k = r ∧ center m ≠ center n

private def live (k r : Nat) : Prop := ∀ d, pair k r d

private theorem lower {k r a b : Nat} (h : a ≤ b) (h' : pair k r b) : pair k r a := by
  obtain ⟨m,n,hm,hn,e,em,ne⟩ := h'
  have le := Nat.pow_le_pow_right (show 0 < 2 by decide) h
  refine ⟨m,n,Nat.le_trans le hm,Nat.le_trans le hn,?_,em,ne⟩
  have dd := Nat.pow_dvd_pow 2 h
  rw [← Nat.mod_mod_of_dvd m dd, e, Nat.mod_mod_of_dvd n dd]

private theorem child {k r : Nat} (h : live k r) :
    live (k+1) r ∨ live (k+1) (r+2^k) := by
  by_cases f : live (k+1) r
  · exact Or.inl f
  right
  unfold live at f
  obtain ⟨a,ha⟩ := Classical.not_forall.mp f
  intro b
  obtain ⟨m,n,hm,hn,e,em,ne⟩ := h (a+b)
  have split : m % 2^(k+1) = r ∨ m % 2^(k+1) = r+2^k := by
    rw [Nat.pow_succ, Nat.mod_mul, em]
    rcases Nat.mod_two_eq_zero_or_one (m / 2^k) with u | u <;> simp [u]
  rcases split with u | u
  · exact False.elim (ha (lower (b := a+b) (by omega) ⟨m,n,hm,hn,e,u,ne⟩))
  · exact lower (b := a+b) (by omega) ⟨m,n,hm,hn,e,u,ne⟩

private noncomputable def path : Nat → Nat
  | 0 => 0
  | k+1 => by
    classical
    exact if live (k+1) (path k) then path k else path k + 2^k

private theorem path_ok (p : NoDyadic) (k : Nat) : path k < 2^k ∧ live k (path k) := by
  induction k with
  | zero =>
    refine ⟨by rw [path]; decide, fun d => ?_⟩
    obtain ⟨n,hn,ne⟩ := p d (2^d)
    exact ⟨n+2^d,n,by omega,hn,Nat.add_mod_right _ _,by rw [path, Nat.pow_zero, Nat.mod_one],ne⟩
  | succ k ih =>
    rw [path, Nat.pow_succ]
    split
    · next h => exact ⟨by omega,h⟩
    · next h => exact ⟨by omega,(child ih.2).resolve_left h⟩

private theorem path_hard (p : NoDyadic) : HardPath path := by
  intro k
  obtain ⟨lt,h⟩ := path_ok p k
  refine ⟨lt,?_,?_⟩
  · rw [path]
    split
    · exact Nat.mod_eq_of_lt lt
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt lt]
  intro n hn en M T ok
  obtain ⟨a,b,ha,hb,e,ea,ne⟩ := h k
  have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k-1 ≤ k by omega)
  by_cases fast : T n ≤ k
  · exact False.elim (ne ((Rays.same_answer ok (Nat.le_trans le ha) hn
        (ea.trans en.symm) fast).trans
      (Rays.same_answer ok (Nat.le_trans le hb) hn
        (e.symm.trans (ea.trans en.symm)) fast).symm))
  · omega

/-- One input of *each exact length* k+1 requires at least k+1
steps simultaneously on all correct machines. -/
theorem shell {r : Nat → Nat} (h : HardPath r) (k : Nat) :
    2^k ≤ 2^k + r k ∧ 2^k + r k < 2^(k+1) ∧
      ∀ (M : Machine) (T : Nat → Nat), Computes M center T → k+1 ≤ T (2^k + r k) := by
  obtain ⟨lt,_,hard⟩ := h k
  have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k-1 ≤ k by omega)
  refine ⟨by omega,by rw [Nat.pow_succ]; omega,hard _ (by omega) ?_⟩
  rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt lt]

private theorem bounded (h : ¬ NoDyadic) :
    ∃ (k : Nat) (M : Machine), Computes M center (fun _ => k+1) := by
  unfold NoDyadic at h
  obtain ⟨j,hj⟩ := Classical.not_forall.mp h
  obtain ⟨T,ht⟩ := Classical.not_forall.mp hj
  have per (n : Nat) (hn : T ≤ n) : center (n+2^j) = center n :=
    Classical.byContradiction fun ne => ht ⟨n,hn,ne⟩
  let k := j+T
  have big : T ≤ 2^k := by
    have : k ≤ 2^k := Nat.le_of_lt (Nat.lt_two_pow_self)
    omega
  refine ⟨k,(Dispatch.constant_iff k).2 ?_⟩
  intro n hn
  obtain ⟨d,hd⟩ := Nat.pow_dvd_pow 2 (show j ≤ k+1 by omega)
  rw [hd]
  clear hd
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.mul_succ, ← Nat.add_assoc, per _ (by omega), ih]

/-- The path, including its quantification over all correct machines,
exists exactly when all eventual dyadic periods are excluded. -/
theorem path_iff : NoDyadic ↔ ∃ r, HardPath r := by
  refine ⟨fun p => ⟨path,path_hard p⟩, ?_⟩
  rintro ⟨r,hr⟩
  apply Classical.byContradiction
  intro h
  obtain ⟨k,M,ok⟩ := bounded h
  have bad := (shell hr (k+1)).2.2 M _ ok
  omega

theorem of_problem1 (h : Problem1) : ∃ r, HardPath r := by
  apply path_iff.mp
  intro k T
  exact Classical.byContradiction fun bad =>
    h ⟨T,2^k,Nat.two_pow_pos k,fun n hn => Classical.byContradiction fun ne => bad ⟨n,hn,ne⟩⟩

/-- Conversely, independent witnesses in every shell suffice. Their
existence already forces a coherent choice by the preceding theorem. -/
theorem shell_iff : NoDyadic ↔ ∀ k : Nat, ∃ n : Nat, 2^k ≤ n ∧ n < 2^(k+1) ∧
    ∀ (M : Machine) (T : Nat → Nat), Computes M center T → k+1 ≤ T n := by
  constructor
  · intro p k
    obtain ⟨r,hr⟩ := path_iff.mp p
    exact ⟨_,shell hr k⟩
  intro w
  apply Classical.byContradiction
  intro h
  obtain ⟨k,M,ok⟩ := bounded h
  obtain ⟨n,_,_,hard⟩ := w (k+1)
  have bad := hard M _ ok
  omega

/-- When the next bit of the path is one, the representative
itself is hard one step beyond its final digit. -/
theorem past_end {r : Nat → Nat} (h : HardPath r) {k : Nat} (one : 2^k ≤ r (k+1)) :
    ∀ (M : Machine) (T : Nat → Nat), Computes M center T → k+2 ≤ T (r (k+1)) :=
  (h (k+1)).2.2 _ one (Nat.mod_eq_of_lt (h (k+1)).1)

end Thirty.Coherent

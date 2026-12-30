module
public import Ruliology.CellularAutomata.Rule30Problem3
public import Thirty.Cone

/-!
The kit's Rule30Problem3Bounds.time_gt_of_mod_two_pow_ne supplies the
residue-pair principle. We give a short direct proof to keep the import
closure small. The certificate sweeps whole families of residues in parallel.
-/

@[expose] public section
namespace Thirty.Rays
open Ruliology.CellularAutomata Rule30Problem3 Rule30Prize

private theorem locality (M : Machine) (m n k : Nat)
    (same : ∀ j : Int, j < k → (M.init m).tape j = (M.init n).tape j) :
    ∀ t, t ≤ k → (M.run m t = M.run n t) ∨
      ∃ u v : Cfg M, M.run m t = .inr u ∧ M.run n t = .inr v ∧
        u.state = v.state ∧ u.head = v.head ∧ u.head ≤ t ∧
        ∀ j : Int, j < k → u.tape j = v.tape j := by
  intro t
  induction t with
  | zero => exact fun _ => .inr ⟨M.init m, M.init n, rfl, rfl, rfl, rfl, by simp [Machine.init], same⟩
  | succ t ih =>
    intro ht
    rw [Machine.run, Machine.run]
    rcases ih (by omega) with e | ⟨u,v,hu,hv,hs,hh,lt,tape⟩
    · rw [e]; exact .inl rfl
    rw [hu,hv]
    change u.step = v.step ∨ _
    have read := tape u.head (by omega)
    simp only [Cfg.step, hs, ← hh, read]
    cases e : M.δ v.state (v.tape u.head) with
    | inl b => exact .inl rfl
    | inr out =>
      obtain ⟨q,a,d⟩ := out
      refine .inr ⟨_,_,rfl,rfl,rfl,rfl,?_,?_⟩
      · cases d <;> simp [Move.apply] <;> omega
      · intro j hj
        simp only [tape j hj]

private theorem same_answer {M : Machine} {T : Nat → Nat} (ok : Computes M center T)
    {m n k : Nat} (hm : 2^(k-1) ≤ m) (hn : 2^(k-1) ≤ n)
    (h : m % 2^k = n % 2^k) (fast : T n ≤ k) : center m = center n := by
  have same : ∀ j : Int, j < k → (M.init m).tape j = (M.init n).tape j := by
    intro j hj
    by_cases pos : 0 ≤ j
    · have lt : j.toNat < k := by omega
      have bd := Nat.pow_le_pow_right (show 0 < 2 by decide) (show j.toNat ≤ k-1 by omega)
      have e := congrArg (fun r : Nat => r.testBit j.toNat) h
      simp only [Nat.testBit_mod_two_pow, decide_eq_true lt, Bool.true_and] at e
      simp [Machine.init, pos, Nat.le_trans bd hm, Nat.le_trans bd hn, e]
    · simp [Machine.init, pos]
  have u : M.run m (T n) = .inl (center n) := by
    rcases locality M m n k same (T n) fast with eq | ⟨_,_,_,bad,_⟩
    · exact eq.trans (ok n)
    rw [ok n] at bad
    contradiction
  have v := Machine.run_add (ok m) (T n)
  rw [Nat.add_comm, Machine.run_add u] at v
  exact (Sum.inl.inj v).symm

/-- At bit j, flag any disagreement between the newest block and
its predecessors, at stride d. -/
def flags (s d : Nat) : Nat → Nat
  | 0 => 0
  | b+1 => flags s d b ||| (s ^^^ (s >>> ((b+1)*d)))

theorem flagged {s d j b : Nat} (h : (flags s d b).testBit j = true) :
    ∃ i ≤ b, s.testBit j ≠ s.testBit (i*d+j) := by
  induction b with
  | zero => simp [flags] at h
  | succ b ih =>
    rw [flags, Nat.testBit_or, Bool.or_eq_true_iff] at h
    rcases h with h|h
    · obtain ⟨i,hi,ne⟩ := ih h
      exact ⟨i,by omega,ne⟩
    · rw [Nat.testBit_xor, Nat.testBit_shiftRight] at h
      refine ⟨b+1,by omega,fun e => ?_⟩
      rw [e] at h
      simp at h

/-- A finite data property. The two witnesses must contain at least k digits. -/
def Flip (N k r : Nat) : Prop :=
  ∃ m u : Nat, 2^(k-1) ≤ m ∧ m < N ∧ 2^(k-1) ≤ u ∧ u < N ∧
    m % 2^k = r ∧ u % 2^k = r ∧ center m ≠ center u

theorem pair_of_flag {s N a x} (h : Prefix s N N a x)
    {r k b : Nat} (rem : r < 2^k)
    (enough : (b+2)*2^k ≤ N) (whole : 2^k ∣ N)
    (detected : (flags s (2^k) b).testBit (2^k-1-r) = true) :
    Flip N k r := by
  obtain ⟨i,hi,bad⟩ := flagged detected
  have pd := Nat.two_pow_pos k
  have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k-1 ≤ k by omega)
  have im := Nat.mul_le_mul_right (2^k) hi
  rw [Nat.add_mul, Nat.two_mul] at enough
  have bit (u : Nat) (hu : u ≤ i) : ∃ m, 2^(k-1) ≤ m ∧ m < N ∧ m % 2^k = r ∧
      s.testBit (u*2^k+(2^k-1-r)) = center m := by
    have lu := Nat.mul_le_mul_right (2^k) hu
    let m := N-2^k-u*2^k+r
    have hd : 2^k ∣ N-2^k-u*2^k :=
      Nat.dvd_sub (Nat.dvd_sub whole (Nat.dvd_refl _)) (Nat.dvd_mul_left _ _)
    refine ⟨m,by dsimp [m]; omega,by dsimp [m]; omega,?_,?_⟩
    · dsimp [m]
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt rem]
    · rw [show u*2^k+(2^k-1-r) = N-1-m by dsimp [m]; omega,
          h.2 m (by dsimp [m]; omega)]
  obtain ⟨m,hm,hm',pm,bm⟩ := bit 0 (by omega)
  obtain ⟨u,hu,hu',pu,bu⟩ := bit i (by omega)
  refine ⟨m,u,hm,hm',hu,hu',pm,pu,?_⟩
  simp only [Nat.zero_mul, Nat.zero_add] at bm
  rwa [bm,bu] at bad

/-- A family of opposite answers at depth k also rules out halting on
any shorter input before reaching the first blank. -/
theorem steps {N k d : Nat} (flips : ∀ r < 2^k, Flip N k r)
    {M : Machine} {T : Nat → Nat} (ok : Computes M center T)
    {n : Nat} (hd : d ≤ k) (hn : 2^(d-1) ≤ n) : d+1 ≤ T n := by
  obtain ⟨u,v,hu,_,hv,_,pu,pv,ne⟩ := flips (n % 2^k) (Nat.mod_lt _ (Nat.two_pow_pos _))
  have low (m : Nat) (eq : m % 2^k = n % 2^k) : m % 2^d = n % 2^d := by
    have h := Nat.pow_dvd_pow 2 hd
    rw [← Nat.mod_mod_of_dvd m h, eq, Nat.mod_mod_of_dvd _ h]
  have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show d-1 ≤ k-1 by omega)
  by_cases fast : T n ≤ d
  · exact False.elim (ne ((same_answer ok (Nat.le_trans le hu) hn (low _ pu) fast).trans
      (same_answer ok (Nat.le_trans le hv) hn (low _ pv) fast).symm))
  · omega

end Thirty.Rays

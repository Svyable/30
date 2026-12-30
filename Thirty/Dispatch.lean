module
public import Thirty.Rays

/-!
# Exact limits of low-bit obstructions on the one-tape machine

For every fixed inspection depth K a *single* machine can take every
early halt available to any correct machine by step K. On unresolved
inputs it rewinds its unchanged tape and runs a supplied correct machine.
The finite table may use classical choice to encode the answers for
entire residue classes. There is no uniform method here to find the table.

The underlying scan uses the level and low-remainder encoding from the
PrizeKit's Rule30Problem3Bounds.dyadicMachine. Testing each completed digit
before moving right saves the final blank check on long enough inputs.
-/

@[expose] public section
namespace Thirty.Dispatch
open Ruliology.CellularAutomata Rule30Problem3 Rule30Prize
noncomputable section

/-- After t+1 reads, a blank reveals the whole input. Otherwise, the
possible inputs are precisely those with at least t+1 digits and the
same remainder modulo 2^(t+1). -/
def Known (n t : Nat) : Prop :=
  n < 2^t ∨ ∀ m, 2^t ≤ m → m % 2^(t+1) = n % 2^(t+1) → center m = center n

theorem necessary {M : Machine} {T : Nat → Nat} (ok : Computes M center T)
    {n t : Nat} (fast : M.run n (t+1) = .inl (center n)) : Known n t := by
  by_cases hn : n < 2^t
  · exact Or.inl hn
  have h : Computes M center (fun i => if i = n then t+1 else T i) := by
    intro i
    by_cases e : i = n
    · simpa [e] using fast
    · simpa [e] using ok i
  exact Or.inr fun _ hm hr => Rays.same_answer h hm (Nat.le_of_not_lt hn) hr (by simp)

private def fixed (t r : Nat) : Prop :=
  ∀ m, 2^t ≤ m → m % 2^(t+1) = r → center m = center (2^(t+1)+r)

private def base (K : Nat) := K * 2^K

private def tag (M : Machine) (K : Nat) (s : Fin (M.q+1)) :
    Fin (base K + K + M.q + 1) :=
  ⟨base K + K + s.val, by omega⟩

private def slot (M : Machine) (K i : Nat) : Fin (base K + K + M.q + 1) :=
  ⟨min i (base K + K + M.q), by omega⟩

/-- Scan states come first. The K rewind states follow. The final
block is a translated copy of the fallback machine M. -/
private def machine (M : Machine) (K : Nat) : Machine := by
  classical
  exact {
    q := base K + K + M.q
    s := M.s
    δ := fun p a =>
      if p.val < base K then
        let t := p.val / 2^K
        let r := p.val % 2^K
        let u := r + if a.val == 2 then 2^t else 0
        if a.val = 0 then .inl (center r)
        else if fixed t u then .inl (center (2^(t+1)+u))
        else .inr (slot M K (if t+1 < K then (t+1)*2^K+u else base K), a, .right)
      else if p.val < base K + K then .inr (slot M K (p.val+1), a, .left)
      else
        let s : Fin (M.q+1) := ⟨p.val - (base K + K), by omega⟩
        match M.δ s a with
        | .inl b => .inl b
        | .inr (q,b,d) => .inr (tag M K q,b,d)
  }

private def saved (M : Machine) (K n t : Nat) : Cfg (machine M K) :=
  ⟨slot M K (if t < K then t*2^K+n%2^t else base K), (t : Int), (M.init n).tape⟩

private theorem slot_val (M : Machine) (K i : Nat) (h : i ≤ base K + K + M.q) :
    (slot M K i).val = i := Nat.min_eq_left h

private theorem same_tape {α : Type} (tape : Int → α) (j : Int) :
    (fun i => if i = j then tape j else tape i) = tape := by
  funext i
  split
  · next h => rw [h]
  · rfl

private theorem out (n t : Nat) :
    n % 2^(t+1) = n % 2^t + (if n.testBit t then 2^t else 0) := by
  rw [Nat.pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (n / 2^t) with h | h <;> simp [h] <;> omega

private theorem read (M : Machine) (n t : Nat) :
    (((M.init n).tape t).val = 0 ↔ n < 2^t) ∧
    (((M.init n).tape t).val == 2) = n.testBit t := by
  simp only [Machine.init, Int.natCast_nonneg, true_and, Int.toNat_natCast]
  by_cases h : 2^t ≤ n
  · by_cases e : n.testBit t <;> simp [h, e] <;> omega
  · have e : n.testBit t = false := by rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (show n < 2^t by omega)]; rfl
    simp [h, e, show n < 2^t by omega]

private theorem scan_step (M : Machine) {K n t : Nat} (ht : t < K) :
    ((saved M K n t).step = .inl (center n) ∧ Known n t) ∨
    ((saved M K n t).step = .inr (saved M K n (t+1)) ∧ ¬ Known n t) := by
  classical
  have hr := Nat.lt_of_lt_of_le (Nat.mod_lt n (Nat.two_pow_pos t))
    (Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_lt ht))
  have hb : t*2^K+n%2^t < base K := by
    have hm := Nat.mul_le_mul_right (2^K) ht
    rw [Nat.succ_mul] at hm
    unfold base
    omega
  have hd : (t*2^K+n%2^t) / 2^K = t := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos K),
      Nat.div_eq_of_lt hr, Nat.zero_add]
  have hm : (t*2^K+n%2^t) % 2^K = n%2^t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have hf : 2^t ≤ n → (Known n t ↔ fixed t (n%2^(t+1))) := by
    intro hn
    rw [Known, or_iff_right (Nat.not_lt_of_le hn)]
    have hg : 2^t ≤ 2^(t+1)+n%2^(t+1) := by rw [Nat.pow_succ]; omega
    have he : (2^(t+1)+n%2^(t+1))%2^(t+1) = n%2^(t+1) := by
      rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_mod]
    exact ⟨fun f m h e => (f m h e).trans (f _ hg he).symm,
      fun f m h e => (f m h e).trans (f n hn rfl).symm⟩
  simp only [Cfg.step, saved, ite_eq_left ht, machine, slot_val M K _ (show
    t*2^K+n%2^t ≤ base K + K + M.q by omega), ite_eq_left hb, hd, hm,
    (read M n t).1, (read M n t).2, ← out]
  by_cases hn : n < 2^t
  · left
    rw [ite_eq_left hn, Nat.mod_eq_of_lt hn]
    exact ⟨rfl, Or.inl hn⟩
  have h := Nat.le_of_not_lt hn
  rw [hf h]
  by_cases e : fixed t (n%2^(t+1))
  · left
    simp only [ite_eq_right hn, ite_eq_left e]
    exact ⟨congrArg Sum.inl (e n h rfl).symm, e⟩
  · right
    simp only [ite_eq_right hn, ite_eq_right e, same_tape, Move.apply, Int.natCast_add, Int.natCast_one]
    exact ⟨trivial, e⟩

private theorem scanned (M : Machine) (K n t : Nat) (ht : t ≤ K) :
    (machine M K).run n t = .inl (center n) ∨
    (machine M K).run n t = .inr (saved M K n t) := by
  induction t with
  | zero =>
    right
    simp only [Machine.run, Machine.init, saved, slot, Nat.zero_mul, Nat.pow_zero,
      Nat.mod_one, Nat.zero_add, base]
    by_cases h : 0 < K
    · simp [h]; rfl
    · simp [show K = 0 by omega]; rfl
  | succ t ih =>
    rw [Machine.run]
    rcases ih (by omega) with e|e
    · exact Or.inl (by rw [e])
    rw [e]
    rcases scan_step M (n := n) (show t < K by omega) with h|h
    · exact Or.inl h.1
    · exact Or.inr h.1

private theorem resolves (M : Machine) {K n t : Nat} (ht : t < K) (h : Known n t) :
    (machine M K).run n (t+1) = .inl (center n) := by
  rw [Machine.run]
  rcases scanned M K n t (by omega) with e|e
  · rw [e]
  rw [e]
  rcases scan_step M (n := n) ht with h'|h'
  · exact h'.1
  · exact False.elim (h'.2 h)

private def embedded (M : Machine) (K : Nat) (c : Cfg M) : Cfg (machine M K) :=
  ⟨tag M K c.state, c.head, c.tape⟩

private def liftRun (M : Machine) (K : Nat) (v : Bool ⊕ Cfg M) : Bool ⊕ Cfg (machine M K) :=
  match v with
  | .inl b => .inl b
  | .inr c => .inr (embedded M K c)

private theorem embedded_step (M : Machine) (K : Nat) (c : Cfg M) :
    (embedded M K c).step = liftRun M K c.step := by
  have e : (⟨base K + K + c.state.val - (base K + K), by omega⟩ :
    Fin (M.q+1)) = c.state := Fin.ext (by simp)
  simp only [Cfg.step, embedded, machine, tag,
    ite_eq_right (show ¬base K + K + c.state.val < base K by omega),
    ite_eq_right (show ¬base K + K + c.state.val < base K + K by omega), e]
  cases M.δ c.state (c.tape c.head) with
  | inl b => rfl
  | inr q => obtain ⟨q,a,d⟩ := q; rfl

private theorem simulate (M : Machine) (K n s : Nat)
    (h : (machine M K).run n s = .inr (embedded M K (M.init n))) (t : Nat) :
    (machine M K).run n (s+t) = liftRun M K (M.run n t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [← Nat.add_assoc, Machine.run, ih, Machine.run]
    cases M.run n t with
    | inl b => rfl
    | inr c => exact embedded_step M K c

private def back (M : Machine) (K n j : Nat) : Cfg (machine M K) :=
  ⟨slot M K (base K+j), (K : Int) - j, (M.init n).tape⟩

private theorem rewind (M : Machine) (K n : Nat)
    (h : (machine M K).run n K = .inr (saved M K n K)) (j : Nat) (hj : j ≤ K) :
    (machine M K).run n (K+j) = .inr (back M K n j) := by
  induction j with
  | zero =>
    simpa [saved, back] using h
  | succ j ih =>
    rw [← Nat.add_assoc, Machine.run, ih (by omega)]
    change (back M K n j).step = _
    simp only [Cfg.step, back, machine, slot_val M K _ (show base K + j ≤ base K + K + M.q by omega),
      ite_eq_right (show ¬base K+j < base K by omega), ite_eq_left (show base K+j < base K+K by omega),
      Move.apply, Int.natCast_add, Int.natCast_one, ← Nat.add_assoc, Int.sub_sub]
    congr 2
    exact same_tape (M.init n).tape ((K : Int) - j)

private theorem correct {M : Machine} {T : Nat → Nat} (ok : Computes M center T) (K : Nat) :
    Computes (machine M K) center (fun n => K+K+T n) := by
  intro n
  dsimp only
  rcases scanned M K n K (Nat.le_refl _) with e|e
  · rw [Nat.add_assoc]
    exact Machine.run_add e _
  have h := rewind M K n e K (Nat.le_refl _)
  have f : back M K n K = embedded M K (M.init n) := by
    simp only [back, embedded, Machine.init, Int.sub_self, tag, slot, Nat.add_zero]
    simp only [Nat.min_eq_left (show base K + K ≤ base K + K + M.q by omega)]
  rw [f] at h
  rw [simulate M K n _ h, ok]
  rfl

/-- A simultaneous optimum through any fixed depth K. No correct
machine can output earlier at any of those inputs and times.
On a miss, the fallback overhead is only 2K. -/
theorem sharp {M : Machine} {T : Nat → Nat} (ok : Computes M center T) (K : Nat) :
    ∃ A : Machine, A.q = K*2^K + K + M.q ∧ A.s = M.s ∧
      Computes A center (fun n => 2*K+T n) ∧
      ∀ n t, t < K → (A.run n (t+1) = .inl (center n) ↔ Known n t) := by
  refine ⟨machine M K, rfl, rfl, ?_, fun _ _ ht => ⟨necessary (correct ok K), resolves M ht⟩⟩
  rw [Nat.two_mul]
  exact correct ok K

/-- Even globally correct machines have a logarithmic ceiling on
any pointwise bound that is independent of the machine. Here a
single machine suffices for the entire finite range n < 2^K. -/
theorem ceiling {M : Machine} {T : Nat → Nat} (ok : Computes M center T) (K : Nat) :
    ∃ A : Machine, Computes A center (fun n => 2*(K+1)+T n) ∧
      ∀ n, n < 2^K → A.run n (n.log2+2) = .inl (center n) := by
  obtain ⟨A,_,_,ha,h⟩ := sharp ok (K+1)
  refine ⟨A,ha,?_⟩
  intro n hn
  by_cases z : n = 0
  · subst n
    exact Machine.run_add ((h 0 0 (by omega)).2 (Or.inl (by decide))) 1
  have lt := Nat.log2_lt z |>.2 hn
  exact (h n (n.log2+1) (by omega)).2 (Or.inl (Nat.lt_log2_self))

/-- Exact fixed-budget characterization with the *first* numerals
having k+1 bits as the onset. Both the period and onset are fixed. -/
theorem constant_iff (k : Nat) :
    (∃ A : Machine, Computes A center (fun _ => k+1)) ↔
      ∀ n, 2^k ≤ n → center (n+2^(k+1)) = center n := by
  constructor
  · rintro ⟨A,ha⟩ n hn
    exact Rays.same_answer ha (Nat.le_trans hn (Nat.le_add_right _ _)) hn
      (Nat.add_mod_right n (2^(k+1))) (Nat.le_refl _)
  intro per
  refine ⟨machine lowBit (k+1), fun n => resolves lowBit (Nat.lt_succ_self k) ?_⟩
  by_cases hn : n < 2^k
  · exact Or.inl hn
  have add (m : Nat) (hm : 2^k ≤ m) (j : Nat) :
      center (m + 2^(k+1)*j) = center m := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, per _ (by omega), ih]
  refine Or.inr fun m hm he => ?_
  have eq : m + 2^(k+1)*(n / 2^(k+1)) = n + 2^(k+1)*(m / 2^(k+1)) := by
    have hm' := Nat.div_add_mod m (2^(k+1))
    have hn' := Nat.div_add_mod n (2^(k+1))
    omega
  exact (add m hm _).symm.trans ((congrArg center eq).trans (add n (by omega) _))

end
end Thirty.Dispatch

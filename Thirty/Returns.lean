module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Short noncommuting returns

On a closed segment of an M-state labelled graph, every observed edge
belongs to a return of length at most M. If all such short returns commute
at each vertex, rotation transports one periodic word along the segment.
-/

@[expose] public section
namespace Thirty.Returns

theorem collision {M : Nat} (q : Nat → Nat) (small : ∀ i ≤ M, q i < M) :
    ∃ i j, i < j ∧ j ≤ M ∧ q i = q j := by
  induction M generalizing q with
  | zero => have := small 0 (by omega); omega
  | succ M ih =>
    by_cases h : ∃ i ≤ M, q i = q (M+1)
    · obtain ⟨i, hi, he⟩ := h
      exact ⟨i, M+1, by omega, by omega, he⟩
    have miss : ∀ i ≤ M, q i ≠ q (M+1) := fun i hi he => h ⟨i, hi, he⟩
    have hlast := small (M+1) (by omega)
    let g := fun i => if q i < q (M+1) then q i else q i - 1
    have hb : ∀ i ≤ M, g i < M := by
      intro i hi
      have := small i (by omega)
      have := miss i hi
      unfold g
      split <;> omega
    obtain ⟨i,j,hij,hj,he⟩ := ih g hb
    refine ⟨i,j,hij,by omega,?_⟩
    have := miss i (by omega)
    have := miss j hj
    unfold g at he
    split at he <;> split at he <;> omega

variable {α : Type} {E : Nat → Nat → α → Prop} {M x y z : Nat} {u v : List α}

inductive Path (E : Nat → Nat → α → Prop) : Nat → Nat → List α → Prop
  | nil (x : Nat) : Path E x x []
  | cons {x y z : Nat} {a : α} {w : List α} : E x y a → Path E y z w → Path E x z (a :: w)

theorem Path.join (hu : Path E x y u) (hv : Path E y z v) :
    Path E x z (u ++ v) := by
  induction hu with
  | nil => exact hv
  | cons e _ ih => exact .cons e (ih hv)

private theorem cut (hu : Path E x y u) (hx : x < M)
    (hb : ∀ s t a, E s t a → t < M) (n : Nat) (hn : n ≤ u.length) :
    ∃ t < M, ∃ l r, Path E x t l ∧ Path E t y r ∧ l.length = n ∧
      r.length + n = u.length := by
  induction hu generalizing n with
  | nil =>
    simp only [List.length_nil] at hn
    exact ⟨_, hx, [], [], .nil _, .nil _, by simp; omega, by simp; omega⟩
  | cons e p ih =>
    cases n with
    | zero => exact ⟨_, hx, [], _, .nil _, .cons e p, rfl, rfl⟩
    | succ n =>
      obtain ⟨t, ht, l, r, hl, hr, el, er⟩ := ih (hb _ _ _ e) n (by simpa using hn)
      exact ⟨t, ht, _ :: l, r, .cons e hl, hr, by simp [el], by simp [← Nat.add_assoc, er]⟩

/-- Loop erasure for labelled paths. -/
theorem Path.shorten {u : List α} (hu : Path E x y u) (hx : x < M)
    (hb : ∀ s t a, E s t a → t < M) :
    ∃ w, Path E x y w ∧ w.length < M := by
  by_cases short : u.length < M
  · exact ⟨u, hu, short⟩
  let available := fun i t => t < M ∧ ∃ l r, Path E x t l ∧ Path E t y r ∧
    l.length = i ∧ r.length + i = u.length
  have all : ∀ i, ∃ t, i ≤ M → available i t := by
    intro i
    by_cases hi : i ≤ M
    · obtain ⟨t, h⟩ := cut hu hx hb i (by omega)
      exact ⟨t, fun _ => h⟩
    exact ⟨x, fun h => (hi h).elim⟩
  let f := fun i => Classical.choose (all i)
  have hf : ∀ i, i ≤ M → available i (f i) := fun i => Classical.choose_spec (all i)
  obtain ⟨i,j,hij,hj,eq⟩ := collision f (fun i hi => (hf i hi).1)
  obtain ⟨_, l, _, hl, _, el, _⟩ := hf i (by omega)
  obtain ⟨_, _, r, _, hr, _, er⟩ := hf j hj
  rw [eq] at hl
  exact Path.shorten (hl.join hr) hx hb
termination_by u.length
decreasing_by rw [List.length_append]; omega

private def emit (w : List α) (f : Nat → α) : Nat → α :=
  fun i => if h : i < w.length then w[i] else f (i - w.length)

private theorem emit_cons (a : α) (w : List α) (f : Nat → α) :
    emit (a :: w) f 0 = a ∧ ∀ i, emit (a :: w) f (i+1) = emit w f i := by
  simp [emit]

private theorem emit_join (w v : List α) (f : Nat → α) :
    emit (w ++ v) f = emit w (emit v f) := by
  induction w with
  | nil => funext i; simp [emit]
  | cons a w ih =>
    funext i
    rw [List.cons_append]
    cases i with
    | zero => rw [(emit_cons ..).1, (emit_cons ..).1]
    | succ i => rw [(emit_cons ..).2, (emit_cons ..).2, ih]

private theorem fixed_unique {f g : Nat → α} (h : 0 < u.length)
    (hf : emit u f = f) (hg : emit u g = g) (i : Nat) : f i = g i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    conv => lhs; rw [← hf]
    conv => rhs; rw [← hg]
    unfold emit
    split
    · rfl
    · exact ih _ (by omega)

private theorem fixed_exists (h : 0 < u.length) : ∃ f, emit u f = f := by
  let f := fun i : Nat => u[i % u.length]'(Nat.mod_lt i h)
  refine ⟨f, ?_⟩
  funext i
  unfold emit f
  split
  · rename_i hi
    simp [Nat.mod_eq_of_lt hi]
  · rename_i hi
    have he : (i - u.length) % u.length = i % u.length := by
      conv => rhs; rw [← Nat.sub_add_cancel (show u.length ≤ i by omega), Nat.add_mod_right]
    simp [he]

private theorem fixed_of_commute {f : Nat → α} (h : 0 < u.length)
    (hf : emit u f = f) (hc : u ++ v = v ++ u) : emit v f = f := by
  have hv : emit u (emit v f) = emit v f := by rw [← emit_join, hc, emit_join, hf]
  exact funext (fixed_unique h hv hf)

/-- Two short loops at one state whose concatenations can be distinguished. -/
def Branch (E : Nat → Nat → α → Prop) (M : Nat) : Prop :=
  ∃ x u v, Path E x x u ∧ Path E x x v ∧ u.length ≤ M ∧ v.length ≤ M ∧ u ++ v ≠ v ++ u

private theorem actual (q : Nat → Nat) (o : Nat → α) {a b : Nat}
    (step : ∀ i, a ≤ i → i < b → E (q i) (q (i+1)) (o i)) :
    ∀ n, a ≤ n → ∀ k, n + k ≤ b → ∃ v, Path E (q n) (q (n+k)) v := by
  intro n hn k
  induction k generalizing n with
  | zero => exact fun _ => ⟨[], .nil _⟩
  | succ k ih =>
    intro hk
    obtain ⟨w,hw⟩ := ih (n+1) (by omega) (by omega)
    rw [show n + (k+1) = n + 1 + k by omega]
    exact ⟨_, .cons (step n hn (by omega)) hw⟩

private def Align (E : Nat → Nat → α → Prop) (M x : Nat) (f : Nat → α) : Prop :=
  ∀ w, Path E x x w → w.length ≤ M → emit w f = f

private theorem align_of_fixed (rigid : ¬ Branch E M)
    (p : Path E x x u) (h : 0 < u.length) (le : u.length ≤ M)
    {f : Nat → α} (hf : emit u f = f) : Align E M x f := by
  intro w hw lw
  exact fixed_of_commute h hf (Classical.byContradiction fun bad =>
    rigid ⟨x, u, w, p, hw, le, lw, bad⟩)

/-- Rigidity of a closed observed segment. The period is in graph steps. -/
theorem rigidity (q : Nat → Nat) (o : Nat → α) {a b : Nat} (lt : a < b)
    (closed : q b = q a) (small : ∀ i, q i < M)
    (hb : ∀ s t c, E s t c → t < M)
    (step : ∀ i, a ≤ i → i < b → E (q i) (q (i+1)) (o i))
    (rigid : ¬ Branch E M) :
    ∃ d, 0 < d ∧ d ≤ M ∧ ∀ i, a ≤ i → i + d < b → o i = o (i+d) := by
  have back : ∀ i, a ≤ i → i < b →
      ∃ w, Path E (q (i+1)) (q i) w ∧ w.length < M := by
    intro i ha hi
    obtain ⟨r, hr⟩ := actual q o step (i+1) (by omega) (b-(i+1)) (by omega)
    obtain ⟨l, hl⟩ := actual q o step a (by omega) (i-a) (by omega)
    rw [show i+1+(b-(i+1)) = b by omega, closed] at hr
    rw [show a+(i-a) = i by omega] at hl
    exact (hr.join hl).shorten (small _) hb
  obtain ⟨w, hw, lw⟩ := back a (by omega) lt
  let u := o a :: w
  have p : Path E (q a) (q a) u := .cons (step a (by omega) lt) hw
  have pos : 0 < u.length := Nat.succ_pos _
  have le : u.length ≤ M := lw
  obtain ⟨f, hf⟩ := fixed_exists pos
  have sync : ∀ i, a ≤ i → i ≤ b → Align E M (q i) (fun j => f (i-a+j)) := by
    intro i ha
    induction ha with
    | refl =>
      intro _
      simpa using align_of_fixed rigid p pos le hf
    | @step i hi ih =>
      intro endi
      obtain ⟨v, hv, lv⟩ := back i hi endi
      have e := step i hi endi
      let g := fun j => f (i-a+j)
      have h : emit (o i :: v) g = g := ih (by omega) _ (.cons e hv) lv
      have shift : emit v g = fun j => f (i+1-a+j) := by
        funext j
        rw [← (emit_cons (o i) v g).2 j, h]
        unfold g
        rw [Nat.add_comm i 1, Nat.add_sub_assoc hi, Nat.add_comm 1 (i-a),
          Nat.add_assoc, Nat.add_comm 1 j]
      rw [← shift]
      apply align_of_fixed rigid (hv.join (.cons e (.nil _))) (by simp) (by simp; omega)
      rw [emit_join, show emit [o i] (emit v g) = g by
        simpa only [emit_join] using (show emit ([o i] ++ v) g = g from h)]
  have showBit : ∀ i, a ≤ i → i < b → o i = f (i-a) := by
    intro i hi endi
    obtain ⟨v, hv, lv⟩ := back i hi endi
    have h := sync i hi (by omega) _ (.cons (step i hi endi) hv) lv
    exact ((emit_cons ..).1.symm.trans (congrFun h 0))
  refine ⟨u.length, pos, le, ?_⟩
  intro i hi endi
  rw [showBit i hi (by omega), showBit (i+u.length) (by omega) endi]
  have h := congrFun hf (i+u.length-a)
  simp only [emit, dite_eq_right (show ¬ i+u.length-a < u.length by omega),
    show i+u.length-a-u.length = i-a by omega] at h
  exact h

/-- Concatenate either ordering at every decision. -/
def encode (u v : List α) : List Bool → List α
  | [] => []
  | b :: bs => (if b then u ++ v else v ++ u) ++ encode u v bs

private theorem separate (bad : u ++ v ≠ v ++ u) (bs cs : List Bool)
    (h : encode u v bs = encode u v cs) : bs = cs := by
  have pos : 0 < u.length + v.length := by
    cases u <;> cases v <;> simp_all <;> omega
  induction bs generalizing cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      have := congrArg List.length h
      cases c <;> simp only [encode, List.length_append, List.length_nil, Bool.false_eq_true, ↓reduceIte] at this <;> omega
  | cons b bs ih =>
    cases cs with
    | nil =>
      have := congrArg List.length h
      cases b <;> simp only [encode, List.length_append, List.length_nil, Bool.false_eq_true, ↓reduceIte] at this <;> omega
    | cons c cs =>
      let w := if b then u ++ v else v ++ u
      let z := if c then u ++ v else v ++ u
      have eq : w.length = z.length := by cases b <;> cases c <;> simp [w,z,Nat.add_comm]
      change w ++ encode u v bs = z ++ encode u v cs at h
      have hw : w = z := by
        have ht := congrArg (List.take w.length) h
        rw [List.take_left, eq, List.take_left] at ht
        exact ht
      have bc : b = c := by cases b <;> cases c <;> simp_all [w,z,Ne.symm bad]
      rw [hw, List.append_cancel_left_eq] at h
      rw [bc, ih cs h]

/-- Every binary string has a distinct path label at a cost of at most
2M edges per bit. This asserts realizability in E. -/
theorem Branch.binary (h : Branch E M) :
    ∃ (x d : Nat) (code : List Bool → List α), 0 < d ∧ d ≤ 2*M ∧
      (∀ bs, Path E x x (code bs) ∧ (code bs).length = bs.length * d) ∧
      (∀ bs cs, code bs = code cs → bs = cs) := by
  obtain ⟨s, l, r, hl, hr, bl, br, bad⟩ := h
  have pos : 0 < l.length + r.length := by
    cases l <;> cases r <;> simp_all <;> omega
  refine ⟨s, l.length + r.length, encode l r, pos, by omega, ?_, separate bad⟩
  intro bs
  induction bs with
  | nil => exact ⟨.nil _, by simp [encode]⟩
  | cons b bs ih =>
    constructor
    · cases b
      · exact (hr.join hl).join ih.1
      · exact (hl.join hr).join ih.1
    · cases b <;> simp only [encode, Bool.false_eq_true, ↓reduceIte, List.length_append,
        List.length_cons, ih.2, Nat.succ_mul] <;> omega

end Thirty.Returns

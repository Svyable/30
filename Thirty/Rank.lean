module

public import Ruliology.CellularAutomata.Rule30FiniteStrips

/-!
# Two cuts of a repeating word

At the start of eleven white ticks, a nonzero eastern strip of width six
reaches a small set H. We check the low response starting **after** those ticks
and the all-zero return response starting **before** them. Thus the same gap
does both jobs. The two checks compose in opposite orders across a join.

The strip semantics and masked Jen theorem come from the Rule 30 Prize Kit.
Every result below allows an arbitrary transient and a free eastern boundary.
-/

@[expose] public section

namespace Thirty.Rank

open Ruliology.CellularAutomata
open Rule30Realization (evol seed)
open Rule30StripCertificates (image applyWord)
open Rule30FiniteStrips
open Rule30FiniteMaskedJen (orCol orCol_not_eventuallyPeriodic)

abbrev Word := List Bool

def Reads (x : Int → Bool) (j : Int) (t : Nat) (w : Word) : Prop :=
  ∀ i, i < w.length → evol x (t+i) j = w.getD i false

def Hit (x : Int → Bool) (j : Int) (t S : Nat) : Prop :=
  S.testBit (encRow x t j 6) = true

variable {x : Int → Bool} {j : Int} {t A B C D E F : Nat} {u v : Word}

private theorem reads_append :
    Reads x j t (u ++ v) ↔ Reads x j t u ∧ Reads x j (t+u.length) v := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hh := h i (by simp only [List.length_append]; omega)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append, hi] using hh
    · intro i hi
      have hh := h (u.length+i) (by simp only [List.length_append]; omega)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append,
        Nat.add_assoc, show ¬u.length+i<u.length by omega] using hh
  · rintro ⟨h,k⟩ i hi
    by_cases lt : i < u.length
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_append, lt] using h i lt
    · have hh := k (i-u.length) (by simp only [List.length_append] at hi; omega)
      rw [show t+u.length+(i-u.length)=t+i by omega] at hh
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append, lt] using hh

private theorem hit_word (hr : Reads x j t u) (h : Hit x j t A) :
    Hit x j (t+u.length) (applyWord 6 u A) := by
  obtain ⟨r,he,hm⟩ := enc_applyWord u t _ A (enc_encRow 6 t j) h hr
  have eq : r = encRow x (t+u.length) j 6 := by
    have he' := enc_encRow (x:=x) 6 (t+u.length) j
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 6
    · rw [he.2 i hi, he'.2 i hi]
    · have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 6 ≤ i by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le he.1 le),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le he'.1 le)]
  rw [eq] at hm
  exact hm

private theorem hit_sub (h : A ||| B = B) (ha : Hit x j t A) : Hit x j t B := by
  unfold Hit at *
  have hh := congrArg (fun s : Nat => s.testBit (encRow x t j 6)) h
  simp only [Nat.testBit_or, ha, Bool.true_or] at hh
  exact hh.symm

/-- A and B bound the possible initial and final strips. D and F track
exceptional paths. Avoiding F at the end forces both avoidance of D at
the start and a single masked output word. -/
def Relay (A D B F : Nat) (u : Word) : Prop :=
  ∃ g : Nat → Bool, ∀ (x : Int → Bool) (j : Int) (t : Nat), Reads x j t u →
    Hit x j t A → Hit x j (t+u.length) B ∧
      (¬Hit x j (t+u.length) F →
        ¬Hit x j t D ∧ ∀ i, i < u.length → orCol x j (t+i) = g i)

theorem Relay.append (hu : Relay A D B E u) (hv : Relay B E C F v) :
    Relay A D C F (u ++ v) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  refine ⟨fun i => if i < u.length then a i else b (i-u.length), ?_⟩
  intro x j t h ht
  obtain ⟨l,r⟩ := reads_append.mp h
  obtain ⟨hmid,hl⟩ := ha x j t l ht
  obtain ⟨hend,hr⟩ := hb x j _ r hmid
  rw [List.length_append, ← Nat.add_assoc]
  refine ⟨hend,fun hf => ?_⟩
  obtain ⟨hm,hr'⟩ := hr hf
  obtain ⟨hs,hl'⟩ := hl hm
  refine ⟨hs, fun i hi => ?_⟩
  by_cases lt : i < u.length
  · simpa [lt] using hl' i lt
  · simpa [lt, show t+u.length+(i-u.length)=t+i by omega] using
      hr' (i-u.length) (by omega)

def full : Nat := 0xffffffffffffffff
def nonzero : Nat := 0xfffffffffffffffe
def hub : Nat := 0x2028202820202028
def gap : Word := List.replicate 11 false

/-- Strips at which the visible response differs from the proposed bit. -/
def wrong (a b : Bool) : Nat :=
  if a then (if b then 0 else full)
  else if b then 0x5555555555555555 else 0xaaaaaaaaaaaaaaaa

private theorem wrong_ok : ∀ (a b : Bool) (n : Fin 64),
    (wrong a b).testBit n.val = false → (a || n.val.testBit 0) = b := by
  decide +kernel

private theorem tick (A D : Nat) (a b : Bool) :
    Relay A D (image 6 a A) (image 6 a (D ||| (A &&& wrong a b))) [a] := by
  refine ⟨fun _ => b, ?_⟩
  intro x j t hw ha
  refine ⟨hit_word hw ha, ?_⟩
  intro e
  have ne : ¬Hit x j t (D ||| (A &&& wrong a b)) := fun h => e (hit_word hw h)
  unfold Hit at ha ne
  rw [Nat.testBit_or, Nat.testBit_and, ha, Bool.true_and] at ne
  have nd : ¬Hit x j t D := by
    intro h
    exact ne (Bool.or_eq_true_iff.mpr (Or.inl h))
  refine ⟨nd, ?_⟩
  intro i hi
  have iz : i = 0 := by simpa using hi
  subst i
  have he := enc_encRow (x:=x) 6 t j
  have hn : (wrong a b).testBit (encRow x t j 6) = false := by
    cases hh : (wrong a b).testBit (encRow x t j 6) with
    | false => rfl
    | true => exact (ne (Bool.or_eq_true_iff.mpr (Or.inr hh))).elim
  have eq : evol x t j = a := by simpa using hw 0 (by simp)
  have east : (encRow x t j 6).testBit 0 = evol x t (j+1) := by
    simpa using he.2 0 (by decide)
  unfold orCol
  rw [Nat.add_zero, eq, ← east]
  exact wrong_ok a b ⟨_,he.1⟩ hn

/-- A proposed response is packed in time order with the first bit low.
Track all paths and all paths that have already broken the prescription. -/
def check (B F : Nat) : Word → Nat → Nat → Nat → Bool
  | [], _, A, D => ((A ||| B) == B) && ((D ||| F) == F)
  | a :: w, r, A, D => check B F w (r >>> 1) (image 6 a A)
      (image 6 a (D ||| (A &&& wrong a (r.testBit 0))))

theorem check_sound {r : Nat} (h : check B F u r A D = true) : Relay A D B F u := by
  induction u generalizing r A D with
  | nil =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨fun _ => false, fun _ _ _ _ ha => ⟨hit_sub h.1 ha, fun nf =>
      ⟨fun hd => nf (hit_sub h.2 hd), fun i hi => (Nat.not_lt_zero _ hi).elim⟩⟩⟩
  | cons a u ih =>
    rw [check] at h
    exact (tick A D a (r.testBit 0)).append (ih h)

abbrev High := Relay full nonzero full nonzero
abbrev Low := Relay hub 0 hub 0

/-- The same eleven whites are charged to opposite sides of the two tests. -/
def Cover (u : Word) : Prop := High (gap ++ u) ∧ Low (u ++ gap)

theorem Cover.join (hu : Cover u) (hv : Cover v) : Cover (u ++ gap ++ v) := by
  constructor
  · simpa only [List.append_assoc] using hu.1.append hv.1
  · simpa only [List.append_assoc] using hu.2.append hv.2

set_option maxHeartbeats 6000000 in
private theorem capture : applyWord 6 gap nonzero ||| hub = hub := by decide +kernel

private theorem full_hit (x : Int → Bool) (j : Int) (t : Nat) : Hit x j t full := by
  change (2^(2^6)-1 : Nat).testBit (encRow x t j 6) = true
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (enc_encRow 6 t j).1

private theorem white_high : High [false] :=
  check_sound (r:=0) (by decide +kernel)
private theorem white_low : Low [false] :=
  check_sound (r:=1) (by decide +kernel)

/-- The preceding gap may be enlarged independently at every join. -/
theorem Cover.pad (hu : Cover u) (k : Nat) : Cover (List.replicate k false ++ u) := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    let v := List.replicate k false ++ u
    change Cover (false :: v)
    exact ⟨white_high.append ih.1, white_low.append ih.2⟩

private theorem periodic_blocks {f g : Nat → Bool} {T P : Nat} (hp : 0 < P)
    (h : ∀ n i, i < P → f (T+n*P+i) = g i) : Rule30Jen.EventuallyPeriodic f := by
  refine ⟨T,P,hp,?_⟩
  intro t ht
  let q := (t-T)/P
  let i := (t-T)%P
  have lt : i < P := Nat.mod_lt _ hp
  have eq : T+q*P+i = t := by
    have e := Nat.div_add_mod (t-T) P
    rw [Nat.mul_comm] at e
    dsimp [q,i]
    omega
  have eq' : T+(q+1)*P+i = t+P := by rw [Nat.succ_mul]; omega
  have e := (h (q+1) i lt).trans (h q i lt).symm
  rw [eq,eq'] at e
  exact e

/-- Two possible rankings of the same trajectory. A nonzero strip at
a gap puts all later shifted cuts in the hub. If no such strip ever
appears, the unshifted cuts all avoid the exceptional set. -/
theorem Cover.masked (hu : Cover u) (hw : EventuallyWord x j (gap ++ u)) :
    Rule30Jen.EventuallyPeriodic (orCol x j) := by
  obtain ⟨T,h⟩ := hw
  let P := (gap ++ u).length
  have hp : 0 < P := by simp [P,gap]; omega
  have size : (u ++ gap).length = P := by simp [P,Nat.add_comm]
  have read : ∀ n, Reads x j (T+n*P) (gap ++ u) := by
    intro n i hi
    rw [h _ (by omega), show T+n*P+i-T = i+n*P by omega]
    dsimp only [P]
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]
  by_cases pos : ∃ n, Hit x j (T+n*P) nonzero
  · obtain ⟨n,hn⟩ := pos
    let S := T+n*P+gap.length
    have enter : Hit x j S hub :=
      hit_sub capture (hit_word (reads_append.mp (read n)).1 hn)
    have shifted (k : Nat) : Reads x j (S+k*P) (u ++ gap) := by
      apply reads_append.mpr
      have e : S+k*P = T+(n+k)*P+gap.length := by
        dsimp only [S]
        rw [Nat.add_mul]
        omega
      have e' : S+k*P+u.length = T+(n+k+1)*P := by
        rw [e,Nat.succ_mul]
        have : P = gap.length + u.length := List.length_append
        omega
      rw [e',e]
      exact ⟨(reads_append.mp (read (n+k))).2,
        (reads_append.mp (read (n+k+1))).1⟩
    obtain ⟨g,hg⟩ := hu.2
    have stay : ∀ k, Hit x j (S+k*P) hub := by
      intro k
      induction k with
      | zero => simpa using enter
      | succ k ih =>
        have e := (hg x j _ (shifted k) ih).1
        rwa [size, Nat.add_assoc, ← Nat.succ_mul] at e
    apply periodic_blocks (T:=S) (g:=g) hp
    intro k i hi
    have ez : ¬Hit x j (S+k*P+(u++gap).length) 0 := by simp [Hit]
    exact ((hg x j _ (shifted k) (stay k)).2 ez).2 i (by rwa [size])
  · obtain ⟨g,hg⟩ := hu.1
    apply periodic_blocks (T:=T) (g:=g) hp
    intro k i hi
    have ez : ¬Hit x j (T+k*P+(gap++u).length) nonzero := by
      intro hit
      apply pos
      refine ⟨k+1,?_⟩
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact hit
    exact ((hg x j _ (read k) (full_hit x j _)).2 ez).2 i hi

/-- The conclusion holds for every column of a row with a leftmost black cell. -/
theorem Cover.exclude (hu : Cover u) {lo : Int} (hl : x lo = true)
    (hz : ∀ p, p < lo → x p = false) (i : Int) :
    ¬EventuallyWord x i (gap ++ u) := by
  intro hw
  have hp := (eventuallyWord_periodic_and_seed_iff x i (gap ++ u)).1
    (by simp [gap]) hw
  exact orCol_not_eventuallyPeriodic hl hz i hp (hu.masked hw)

/-- Specialization to the center column of the single black seed. -/
theorem Cover.center (hu : Cover u) :
    ¬Rule30StripCertificates.EventuallyWord (gap ++ u) := by
  intro hw
  exact hu.exclude (x:=seed) (lo:=0) (by decide)
    (fun p hp => by simp [seed, show p ≠ 0 by omega]) 0
    ((eventuallyWord_periodic_and_seed_iff seed 0 _).2.mpr hw)

def verifies (u : Word) (a b : Nat) : Bool :=
  check full nonzero (gap ++ u) a full nonzero &&
  check hub 0 (u ++ gap) b hub 0

theorem verifies_sound {a b : Nat} (h : verifies u a b = true) : Cover u := by
  obtain ⟨hh,hl⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨check_sound hh,check_sound hl⟩

/-! ## A concrete unbounded family -/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

theorem cover_1 : Cover [true] :=
  verifies_sound (a:=3584) (b:=4089) (by decide +kernel)

theorem cover_11 : Cover [true,true] :=
  verifies_sound (a:=6144) (b:=8191) (by decide +kernel)

theorem cover_1011 : Cover [true,false,true,true] :=
  verifies_sound (a:=26624) (b:=32749) (by decide +kernel)

theorem cover_1101 : Cover [true,true,false,true] :=
  verifies_sound (a:=22528) (b:=32751) (by decide +kernel)

theorem cover_1111 : Cover [true,true,true,true] :=
  verifies_sound (a:=30720) (b:=32767) (by decide +kernel)

theorem cover_101001 : Cover [true,false,true,false,false,true] :=
  verifies_sound (a:=124928) (b:=130997) (by decide +kernel)

theorem cover_1001111 : Cover [true,false,false,true,true,true,true] :=
  verifies_sound (a:=249344) (b:=262137) (by decide +kernel)

theorem cover_1101111 : Cover [true,true,false,true,true,true,true] :=
  verifies_sound (a:=251904) (b:=262015) (by decide +kernel)

theorem cover_10111111 : Cover [true,false,true,true,true,true,true,true] :=
  verifies_sound (a:=518144) (b:=524029) (by decide +kernel)

theorem cover_101111111 : Cover [true,false,true,true,true,true,true,true,true] :=
  verifies_sound (a:=1046528) (b:=1048061) (by decide +kernel)

theorem cover_1010011111 : Cover [true,false,true,false,false,true,true,true,true,true] :=
  verifies_sound (a:=2045952) (b:=2096117) (by decide +kernel)

theorem cover_10000001111 : Cover [true,false,false,false,false,false,false,true,true,true,true] :=
  verifies_sound (a:=3935744) (b:=4194297) (by decide +kernel)

theorem cover_100000000001 : Cover [true,false,false,false,false,false,false,false,false,false,false,true] :=
  verifies_sound (a:=7343616) (b:=8376313) (by decide +kernel)

def motifs : List Word :=
  [[true],
   [true,true],
   [true,false,true,true],
   [true,true,false,true],
   [true,true,true,true],
   [true,false,true,false,false,true],
   [true,false,false,true,true,true,true],
   [true,true,false,true,true,true,true],
   [true,false,true,true,true,true,true,true],
   [true,false,true,true,true,true,true,true,true],
   [true,false,true,false,false,true,true,true,true,true],
   [true,false,false,false,false,false,false,true,true,true,true],
   [true,false,false,false,false,false,false,false,false,false,false,true]]

theorem cover_motif (h : u ∈ motifs) : Cover u := by
  simp only [motifs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cover_1
  · exact cover_11
  · exact cover_1011
  · exact cover_1101
  · exact cover_1111
  · exact cover_101001
  · exact cover_1001111
  · exact cover_1101111
  · exact cover_10111111
  · exact cover_101111111
  · exact cover_1010011111
  · exact cover_10000001111
  · exact cover_100000000001

/-- Each pair specifies extra whites and a motif. -/
def arrangement : List (Nat × Word) → Word
  | [] => []
  | (k,w) :: rest => gap ++ (List.replicate k false ++ w) ++ arrangement rest

theorem arrangement_cover {l : List (Nat × Word)} (hl : l ≠ [])
    (ok : ∀ z ∈ l, Cover z.2) :
    ∃ w, arrangement l = gap ++ w ∧ Cover w := by
  induction l with
  | nil => contradiction
  | cons z zs ih =>
    rcases z with ⟨k,w⟩
    have h : Cover (List.replicate k false ++ w) :=
      (ok (k,w) (by simp)).pad k
    by_cases e : zs = []
    · subst zs
      exact ⟨_, by simp [arrangement], h⟩
    obtain ⟨v,hv,cv⟩ := ih e (fun a ha => ok a (by simp [ha]))
    exact ⟨_, by simp [arrangement,hv,List.append_assoc], h.join cv⟩

/-- Arbitrary finite nonempty mixtures with independently chosen white
gaps of length at least eleven. No restriction on the onset time. -/
theorem no_arrangement {l : List (Nat × Word)} (hl : l ≠ [])
    (ok : ∀ z ∈ l, z.2 ∈ motifs) {lo : Int} (hlo : x lo = true)
    (hz : ∀ p, p < lo → x p = false) (i : Int) :
    ¬EventuallyWord x i (arrangement l) := by
  obtain ⟨_,e,h⟩ := arrangement_cover hl (fun z hz => cover_motif (ok z hz))
  rw [e]
  exact h.exclude hlo hz i

theorem no_arrangement_center {l : List (Nat × Word)} (hl : l ≠ [])
    (ok : ∀ z ∈ l, z.2 ∈ motifs) :
    ¬Rule30StripCertificates.EventuallyWord (arrangement l) := by
  obtain ⟨_,e,h⟩ := arrangement_cover hl (fun z hz => cover_motif (ok z hz))
  rw [e]
  exact h.center

end Thirty.Rank

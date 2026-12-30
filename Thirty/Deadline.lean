module
public import Thirty.Residue

/-!
# State cost of halting by the first blank

A machine computing the single-seed centre bit which meets two finite
deadlines has at least 4096 control states, even with an unrestricted
finite alphabet, arbitrary writes and two-way movement. The deadlines
allow 16 steps on 15-bit inputs and 19 steps on certain extensions.

This gives a state lower bound for fast finite lookup. It does not
settle the asymptotic running-time question for one fixed machine.
-/

@[expose] public section
namespace Thirty.Deadline
open Ruliology.CellularAutomata Rule30Problem3 Rule30Prize Checkpoints

private theorem motion {M : Machine} {n t s : Nat} {u : Cfg M}
    (hu : M.run n t = .inr u) (hs : s ≤ t) :
    ∃ v : Cfg M, M.run n s = .inr v ∧
      u.head - (t-s : Nat) ≤ v.head ∧ v.head ≤ u.head + (t-s : Nat) := by
  induction t generalizing u with
  | zero => exact ⟨u,by rwa [show s = 0 by omega],by omega,by omega⟩
  | succ t ih =>
    by_cases e : s = t+1
    · subst s; exact ⟨u,hu,by omega,by omega⟩
    rw [Machine.run] at hu
    cases ht : M.run n t with
    | inl b => simp [ht] at hu
    | inr w =>
      have step : w.step = .inr u := by simpa [ht] using hu
      obtain ⟨v,hv,lo,hi⟩ := ih ht (by omega)
      refine ⟨v,hv,?_⟩
      unfold Cfg.step at step
      cases he : M.δ w.state (w.tape w.head) with
      | inl b => simp [he] at step
      | inr next =>
        obtain ⟨q,a,d⟩ := next
        simp only [he, Sum.inr.injEq] at step
        subst u
        cases d <;> simp only [Move.apply] <;> omega

private theorem head_le {M : Machine} {n t : Nat} {u : Cfg M}
    (hu : M.run n t = .inr u) : u.head ≤ t := by
  obtain ⟨v,hv,lo,_⟩ := motion hu (Nat.zero_le t)
  simp [Machine.run] at hv
  subst v
  simp [Machine.init] at lo
  omega

private theorem untouched {M : Machine} {n t : Nat} {u : Cfg M}
    (hu : M.run n t = .inr u) (j : Int) (hj : t ≤ j) : u.tape j = (M.init n).tape j := by
  induction t generalizing u with
  | zero => simp [Machine.run] at hu; subst u; rfl
  | succ t ih =>
    rw [Machine.run] at hu
    cases ht : M.run n t with
    | inl b => simp [ht] at hu
    | inr w =>
      have step : w.step = .inr u := by simpa [ht] using hu
      have lo := head_le ht
      unfold Cfg.step at step
      cases he : M.δ w.state (w.tape w.head) with
      | inl b => simp [he] at step
      | inr next =>
        obtain ⟨q,a,d⟩ := next
        simp only [he, Sum.inr.injEq] at step
        subst u
        simp only [ite_eq_right (show j ≠ w.head by omega)]
        exact ih ht (by omega)

private def agree (M : Machine) (n m : Nat) (P : Int → Prop) (t : Nat) : Prop :=
  (∃ b, M.run n t = .inl b ∧ M.run m t = .inl b) ∨
    ∃ u v : Cfg M, M.run n t = .inr u ∧ M.run m t = .inr v ∧
      u.state = v.state ∧ u.head = v.head ∧ ∀ j, P j → u.tape j = v.tape j

private theorem sync {M : Machine} {n m t s : Nat} {P : Int → Prop}
    (h : agree M n m P s) (hs : s ≤ t)
    (stay : ∀ r, s ≤ r → r < t → ∀ u : Cfg M, M.run n r = .inr u → P u.head) :
    agree M n m P t := by
  induction hs with
  | refl => exact h
  | step le ih =>
    rename_i r
    have prev := ih (fun i lo hi => stay i lo (by omega))
    unfold agree
    rw [Machine.run, Machine.run]
    rcases prev with ⟨b,hu,hv⟩|⟨u,v,hu,hv,eq,hh,tape⟩
    · exact .inl ⟨b,by simp [hu],by simp [hv]⟩
    have read := tape _ (stay r le (by omega) _ hu)
    simp only [hu,hv,Cfg.step, eq, ← hh,read]
    cases e : M.δ v.state (v.tape u.head) with
    | inl b => exact .inl ⟨b,rfl,rfl⟩
    | inr next =>
      obtain ⟨q,a,d⟩ := next
      exact .inr ⟨_,_,rfl,rfl,rfl,rfl,fun j hj => by simp only [tape _ hj]⟩

private theorem common {M : Machine} {n m k : Nat} (hn : 2^(k-1) ≤ n) (hm : 2^(k-1) ≤ m)
    (modEq : n % 2^k = m % 2^k) : agree M n m (fun j => j < k) 0 := by
  refine .inr ⟨_,_,rfl,rfl,rfl,rfl,fun j hj => ?_⟩
  by_cases pos : 0 ≤ j
  · have lt : j.toNat < k := by omega
    have bd := Nat.pow_le_pow_right (show 0 < 2 by decide) (show j.toNat ≤ k-1 by omega)
    have e := congrArg (fun r : Nat => r.testBit j.toNat) modEq
    simp only [Nat.testBit_mod_two_pow, decide_eq_true lt, Bool.true_and] at e
    simp [Machine.init, pos, Nat.le_trans bd hn, Nat.le_trans bd hm, e]
  · simp [Machine.init,pos]

private theorem transfer {M : Machine} {n m k : Nat}
    (hn : 2^(k-1) ≤ n) (hm : 2^(k-1) ≤ m) (modEq : n % 2^k = m % 2^k)
    {u : Cfg M} (hu : M.run n k = .inr u) :
    ∃ v : Cfg M, M.run m k = .inr v ∧ u.state = v.state ∧ u.head = v.head := by
  have h := sync (M := M) (common hn hm modEq) (Nat.zero_le k)
    (fun i _ hi _ hi' => by have := head_le hi'; omega)
  rcases h with ⟨_,he,_⟩ | ⟨w,v,hw,hv,hs,hh,_⟩
  · rw [hu] at he; contradiction
  · rw [hu,Sum.inr.injEq] at hw
    subst w
    exact ⟨v,hv,hs,hh⟩

def Short (M : Machine) (r : Nat) : Prop :=
  ∀ n, n%4096 = r → 16384 ≤ n → n < 32768 → M.run n 16 = .inl (center n)

def Long (M : Machine) (r : Nat) : Prop :=
  ∀ n, n%4096 = r → 16384 ≤ n % 32768 → n < 262144 → M.run n 19 = .inl (center n)

/-- On a 15-digit input the blank must be inspected. -/
private theorem arrive {M : Machine} {T : Nat → Nat} (ok : Computes M center T)
    {n : Nat} (short : Short M (n%4096)) (lo : 16384 ≤ n) (hi : n < 32768) :
    ∃ u : Cfg M, M.run n 15 = .inr u ∧ u.head = 15 := by
  apply Classical.byContradiction
  intro fail
  have stay (r : Nat) (_ : 0 ≤ r) (hr : r < 16) (u : Cfg M) (hu : M.run n r = .inr u) :
      u.head < (15 : Nat) := by
    have := head_le hu
    by_cases e : r = 15
    · subst r
      have ne : u.head ≠ 15 := fun eq => fail ⟨u,hu,eq⟩
      omega
    · omega
  have same (m : Nat) (hm : 16384 ≤ m) (res : m % 32768 = n) : center n = center m := by
    have h := sync (M:=M) (common (k:=15) (n:=n) (m:=m) lo hm
      ((Nat.mod_eq_of_lt hi).trans res.symm)) (Nat.zero_le 16) stay
    rcases h with ⟨b,u,v⟩|⟨_,_,u,_⟩
    · rw [short n rfl lo hi, Sum.inl.injEq] at u
      exact u.trans (run_halted_unique v (ok m))
    · rw [short n rfl lo hi] at u; contradiction
  obtain ⟨a,b,la,_,lb,_,ra,rb,ne⟩ := (Rays.exact_coverage 588646).mpr (by decide) n hi
  exact ne ((same a la ra).symm.trans (same b lb rb))

private def stamp (M : Machine) (r : Nat) : Fin (M.q+1) :=
  match M.run (16384+r) 12 with
  | .inl _ => ⟨0,by omega⟩
  | .inr v => v.state

private theorem cut {M : Machine} {T : Nat → Nat} (ok : Computes M center T)
    {n : Nat} (short : Short M (n%4096)) (lo : 16384 ≤ n%32768) :
    (∃ u : Cfg M, M.run n 12 = .inr u ∧ u.head = 12 ∧ u.state = stamp M (n%4096)) ∧
    ∀ r, 12 ≤ r → r < 19 → ∀ u : Cfg M, M.run n r = .inr u → 12 ≤ u.head := by
  obtain ⟨u,hu,h⟩ := arrive ok (n:=n%32768) (by rwa [show n%32768%4096 = n%4096 by omega]) lo (Nat.mod_lt _ (by decide))
  obtain ⟨v,hv,_,hh⟩ := transfer (n:=n%32768) (m:=n) (k:=15) lo
    (by change 16384 ≤ n; omega) (Nat.mod_mod n 32768) hu
  have pos : v.head = 15 := hh.symm.trans h
  constructor
  · obtain ⟨w,hw,l,_⟩ := motion hv (show 12 ≤ 15 by decide)
    obtain ⟨z,hz,eq,_⟩ := transfer (n:=n) (m:=16384+n%4096) (k:=12)
      (by change 2048 ≤ n; omega) (by change 2048 ≤ 16384+n%4096; omega)
      (by change n%4096 = (16384+n%4096)%4096; omega) hw
    have := head_le hw
    exact ⟨w,hw,by omega,by rw [stamp,hz]; exact eq⟩
  intro r a b w hw
  by_cases e : r ≤ 15
  · obtain ⟨z,hz,l,_⟩ := motion hv e
    rw [hw,Sum.inr.injEq] at hz
    subst z; omega
  · obtain ⟨z,hz,_,l⟩ := motion hw (show 15 ≤ r by omega)
    rw [hv,Sum.inr.injEq] at hz
    subst z; omega

private theorem tail_eq (M : Machine) {n m : Nat} (eq : n / 4096 = m / 4096)
    (j : Int) (hj : 12 ≤ j) : (M.init n).tape j = (M.init m).tape j := by
  let i := j.toNat-12
  have e : j.toNat = i+12 := by unfold i; omega
  have test : n.testBit j.toNat = m.testBit j.toNat := by
    rw [e, Nat.testBit_add, Nat.testBit_add, show 2^12 = 4096 by decide, eq]
  have large : 2^j.toNat ≤ n ↔ 2^j.toNat ≤ m := by
    rw [e,Nat.pow_add, ← Nat.le_div_iff_mul_le (Nat.two_pow_pos _),
      ← Nat.le_div_iff_mul_le (Nat.two_pow_pos _),show 2^12 = 4096 by decide,eq]
  simp only [Machine.init, test, large]

/-- Equal states at the cut force identical answers for common tails. -/
private theorem same {M : Machine} {T : Nat → Nat} (ok : Computes M center T)
    {n m : Nat} (sn : Short M (n%4096)) (sm : Short M (m%4096)) (ln : Long M (n%4096))
    (hn : 16384 ≤ n%32768) (limit : n < 262144) (hm : 16384 ≤ m%32768)
    (eq : n/4096 = m/4096) (st : stamp M (n%4096) = stamp M (m%4096)) :
    center n = center m := by
  obtain ⟨⟨u,hu,uh,us⟩,stay⟩ := cut ok sn hn
  obtain ⟨⟨v,hv,vh,vs⟩,_⟩ := cut ok sm hm
  have h : agree M n m (fun j => 12 ≤ j) 12 := by
    refine .inr ⟨u,v,hu,hv,us.trans (st.trans vs.symm), uh.trans vh.symm, fun j hj => ?_⟩
    rw [untouched hu j hj,untouched hv j hj,tail_eq M eq j hj]
  have e := sync h (show 12 ≤ 19 by decide) stay
  rcases e with ⟨b,x,y⟩|⟨_,_,x,_⟩
  · rw [ln n rfl hn limit, Sum.inl.injEq] at x
    exact x.trans (run_halted_unique y (ok m))
  · rw [ln n rfl hn limit] at x; contradiction

-- At every offset d, XOR the trace with its shift. OR together the
-- selected 4096-bit rows to detect disagreements for each residue.

def join (d a : Nat) := a ||| (a >>> d)
def stripe (a : Nat) := join 4096 (join 8192 (join 32768 (join 65536 (join 131072 a))))

def valid (d : Nat) : Prop :=
  stripe ((traceBits >>> 327680) ^^^ (traceBits >>> (327680+d))) % ((1 <<< (4096-d))) = (1 <<< (4096-d))-1

instance (d : Nat) : Decidable (valid d) := by unfold valid; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem checked : ∀ j : Fin 64, ∀ i : Fin 64, valid (j.val*64+i.val+1) := by decide +kernel

private theorem hop {d a j : Nat} (h : (join d a).testBit j = true) :
    ∃ i ≤ 1, a.testBit (j+d*i) = true := by
  rw [join,Nat.testBit_or, Bool.or_eq_true_iff,Nat.testBit_shiftRight] at h
  rcases h with e|e
  · exact ⟨0,by decide,by simpa using e⟩
  · exact ⟨1,by decide,by simpa [Nat.add_comm] using e⟩

/-- Use the 32 suffixes with numeric value t < 64 and t mod 8 ≥ 4.
Their concatenations all contain a one in position 14. -/
theorem separates {r s : Nat} (lt : r < s) (bound : s < 4096) :
    ∃ n m, 16384 ≤ n%32768 ∧ n < 262144 ∧ 16384 ≤ m%32768 ∧
      n/4096 = m/4096 ∧ n%4096 = r ∧ m%4096 = s ∧ center n ≠ center m := by
  let d := s-r
  let j := 4095-s
  have ltj : j < 4096-d := by unfold j d; omega
  have test : valid d := by
    have h := checked ⟨(d-1)/64,by unfold d; omega⟩ ⟨(d-1)%64,by omega⟩
    dsimp only at h
    rwa [show (d-1)/64*64 + (d-1)%64 + 1 = d by unfold d; omega] at h
  unfold valid at test
  rw [Nat.one_shiftLeft] at test
  have hit := congrArg (fun x : Nat => x.testBit j) test
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
    decide_eq_true ltj,Bool.true_and] at hit
  unfold stripe at hit
  obtain ⟨a,ha,h1⟩ := hop hit
  obtain ⟨b,hb,h2⟩ := hop h1
  obtain ⟨c,hc,h3⟩ := hop h2
  obtain ⟨e,he,h4⟩ := hop h3
  obtain ⟨f,hf,h5⟩ := hop h4
  let t := 63-(a+2*b+8*c+16*e+32*f)
  let n := 4096*t+r
  let m := 4096*t+s
  have top : t < 64 := by unfold t; omega
  have digit : 4 ≤ t%8 := by unfold t; omega
  have hn : n < 262144 := by unfold n; omega
  have hm : m < 262144 := by unfold m; omega
  refine ⟨n,m,by unfold n; omega,hn,by unfold m; omega,by unfold n m; omega,
    by unfold n; omega,by unfold m; omega,?_⟩
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    show 327680 + (j+4096*a+8192*b+32768*c+65536*e+131072*f) = 589824-1-m by
      unfold m t j; omega,
    show 327680 + d + (j+4096*a+8192*b+32768*c+65536*e+131072*f) = 589824-1-n by
      unfold n t j d; omega, swept.2 m (by omega), swept.2 n (by omega)] at h5
  intro eq
  rw [eq,Bool.xor_self] at h5
  contradiction

def Timely (M : Machine) (r : Nat) := Short M r ∧ Long M r

/-- Even partial success costs a separate state per successful class. -/
theorem capacity {M : Machine} {T : Nat → Nat} (ok : Computes M center T)
    (L : List Nat) (inc : L.Pairwise (· < ·))
    (good : ∀ r ∈ L, r < 4096 ∧ Timely M r) : L.length ≤ M.q + 1 := by
  let g := fun a => (stamp M a).val
  have distinct : (L.map g).Nodup := by
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.pairwise_cons] at inc
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih inc.2 (fun b hb => good _ (by simp [hb]))⟩
      intro mem
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp mem
      obtain ⟨bound,sb,_⟩ := good b (by simp [hb])
      obtain ⟨_,sa,la⟩ := good a (by simp)
      obtain ⟨n,m,hn,limit,hm,tail,u,v,ne⟩ := separates (inc.1 b hb) bound
      exact ne (same ok (by rwa [u]) (by rwa [v]) (by rwa [u]) hn limit hm tail
        (by rw [u,v]; exact Fin.ext eq.symm))
  have le := distinct.length_le_of_subset (l₂:=List.range (M.q+1)) (by
    intro _ h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (stamp M a).isLt)
  simpa using le

/-- The alphabet size and behaviour outside the tested inputs are unrestricted. -/
theorem states {M : Machine} {T : Nat → Nat} (ok : Computes M center T)
    (onTime : ∀ r < 4096, Timely M r) : 4096 ≤ M.q + 1 := by
  simpa using capacity ok (List.range 4096) List.pairwise_lt_range
    (fun r h => ⟨List.mem_range.mp h, onTime r (List.mem_range.mp h)⟩)

private theorem split_length (p : Nat → Bool) (L : List Nat) :
    (L.filter p).length + (L.filter (fun r => !p r)).length = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => cases e : p a <;> simp [e] <;> omega

/-- At least 4096 minus the state count many distinct low-12-bit classes
contain a late input. Each such input has 15 to 18 digits. -/
theorem misses {M : Machine} {T : Nat → Nat} (ok : Computes M center T) :
    ∃ L : List Nat, L.Nodup ∧ 4096 ≤ M.q + 1 + L.length ∧
      ∀ r ∈ L, ∃ n, 16384 ≤ n ∧ n < 262144 ∧ n%4096 = r ∧ n.log2+2 < T n := by
  classical
  let p := fun r => decide (Timely M r)
  have le := capacity ok ((List.range 4096).filter p)
    (List.pairwise_lt_range.filter p) (fun r h => by
      obtain ⟨u,v⟩ := List.mem_filter.mp h
      exact ⟨List.mem_range.mp u, of_decide_eq_true v⟩)
  have total := split_length p (List.range 4096)
  rw [List.length_range] at total
  refine ⟨(List.range 4096).filter (fun r => !p r),
    List.nodup_range.sublist List.filter_sublist,by omega,?_⟩
  intro r hr
  have late : ¬ Timely M r := by
    have h := (List.mem_filter.mp hr).2
    simpa [p] using h
  apply Classical.byContradiction
  intro fail
  have fast {n k : Nat} (res : n%4096 = r) (lo : 16384 ≤ n) (hi : n < 262144)
      (bits : n < 2^k) : M.run n (k+1) = .inl (center n) := by
    have h : T n ≤ n.log2+2 := Nat.le_of_not_gt fun x => fail ⟨n,lo,hi,res,x⟩
    have lt := (Nat.log2_lt (by omega : n ≠ 0)).mpr bits
    have out := Machine.run_add (ok n) (k+1-T n)
    rwa [Nat.add_sub_cancel' (by omega)] at out
  exact late ⟨fun _ res lo hi => fast (k:=15) res lo (by omega) hi,
    fun n res lo hi => fast (k:=18) res (by omega) hi hi⟩

theorem obstruction {M : Machine} {T : Nat → Nat} (ok : Computes M center T)
    (small : M.q+1 < 4096) : ∃ n, 16384 ≤ n ∧ n < 262144 ∧ n.log2+2 < T n := by
  obtain ⟨L,_,bound,late⟩ := misses ok
  cases L with
  | nil => simp at bound; omega
  | cons a L =>
    obtain ⟨n,lo,hi,_,h⟩ := late a (by simp)
    exact ⟨n,lo,hi,h⟩

end Thirty.Deadline

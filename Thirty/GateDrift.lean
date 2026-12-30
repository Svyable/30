module

public import Thirty.Kicks
public import Ruliology.CellularAutomata.Rule30Certificates.GateCover
import all Ruliology.CellularAutomata.Rule30Certificates.GateCover

/-!
# A forbidden bounded discrepancy inside an alternating centre

Assume that the single-seed centre eventually alternates. Sample site +1 at
white centre ticks. On a tail, the number of black samples in n observations
lies to a fixed side of 7n/29 with a logarithmically growing gap. Convergence
of their proportion to 7/29 is still possible.

The eastern input is Gareth Herbert and collaborators' 662-state cover in
the PrizeKit (R30-20261224-c2b913). We assign its states a rank, a potential
and a phase. Inside a fixed rank the potential pays for one direction of
the discrepancy. Equality forces a 29-step cycle. The moving left edge,
via quantitative masked Jen, forces a loss in each doubling interval.

The target here is the period-two case of Problem 1. The dichotomy does not
prove or refute eventual alternation.
-/

@[expose] public section

namespace Thirty.GateDrift

open Ruliology.CellularAutomata Rule30Jen Rule30GateCover
open Rule30Certificates.GateCover (states nodes)
open Rule30QuantitativeMaskedJen (universal_doubling_window_defect)

/-- Each little-endian 24-bit entry consists of three bytes, in order
of increasing significance. The low byte is the rank (odd for the low
branch), the next is the potential and the last is the phase in a cycle. -/
private def data : Table :=
  .fork 0 (.leaf 0x1d2c00572c00980402530400572c001d2c009804007b0400410408800100572c00742c00742c003a2c00742c00b504135801016f0400742c00002c00b504005e04005e04076401024c0100742c00912c00912c00572c001d2c00000200d204123c01001704001d2c001d2c005e04007b04007b0406480101300100572c003a2c003a2c00742c003a2c001d021b50011638010098041120011c3304003a2c003a2c007b04009804009804052c0100880100742c00572c00572c00912c00572c003a021a3401151c0100b5041078011b4f0400572c00572c00980400b5040041040410011c6c01001d2c00002e003a2c00742c0c970419180114000100d2040f5c011a6b0400742c00742c004104005e04036801003a2c00003000572c00912c0bb304187001117f04007b04198704001d2c001d2c007b04003a5600572c000032003a2c0acf04175401109b04009804182f04003a2c003a2c00240400575600742c00003400572c0977040fb70400b504174b0400572c00007800410400005600912c00002a000036003a2c0893040e5f0416670400742c001d7a005e04000052001d56003a2c00003800572c07af040d7b0415830400572c003a7a007b04000054003a5600572c00003a009804149f0400742c00007a00980400231b00575600002c00003c00b504134704001d2c001d7a00081b007456001d2c00003e00d204126304003a56003a7a00001b001d56003e1b003a2c00004000800400575600577a00591b003a56003a2c00572c000042009d0400745600007a00575600005800742c00004400ba04009156001d7a00745600005a001d2c000046006304000068003a7a00915600005c003a2c00004800800400006a00577a00005e00572c00004a00000600006c00007a00006000742c00004c001d0600006e001d7a00006200912c003e6700004e003a06000070003a7a00006400236700005000007200577a000867001d5000007400747a001d7c000067000082000076003a7c00596700008400008000577c00007c00008600007e00008800008a00008e00008c000090)
    (.fork 1 (.leaf 0x572c00742c00742c00572c003a2c00742c001d2c00912c001d2c00742c00572c00912c003a2c00001c00742c00742c003a2c001d2c00742c003a2c00572c00001e00002600912c00912c00002c003a2c00912c00572c00572c00742c00002000002800742c00742c001d2c00742c003a2c00742c00742c00912c00002200572c00912c00912c003a2c00912c00572c00912c001d2c003a2c00742c005e0400572c00572c00742c003a2c003a2c00572c000704001d2c009804007b0400742c00742c00912c00572c00002c00002c00572c00240400002c003a2c00b504002404001d2c00572c00742c00002c001d2c001d2c00742c004104001d2c001d2c00572c00d204004104003a2c00742c00912c001d2c003a2c003a2c001d2c00000800000400742c003a2c00742c009804005e0400002c001d2c003a2c00742c00572c00572c003a2c00000a001d0400912c00002c00912c00b504007b04001d2c003a2c00572c00912c00742c00742c00572c00000c003a0400742c001d2c003a2c007b0400d204009804003a2c00572c00572c00742c001d2c001d2c00742c00000e00570400912c003a2c00572c009804007b0400410400572c00742c00742c00912c003a2c003a2c00912c00001000740400572c00742c00b504009804002404005e0400742c00912c001d2c003a2c00572c00572c003a2c000012001d0400742c00912c005e0400b5040041040007040e4001001d2c003a2c003a2c00572c00742c00742c00572c000014003a04001d2c00742c007b04005e04005e040024040d2401003a2c00572c00572c00572c00742c00912c00742c000016065704003a2c00912c009804007b040041040c080100572c00742c00742c00742c00912c003a2c00912c000018009d0405730400002c003a2c00b504009804005e040b600100742c00912c00912c001d2c00572c003a2c00ba04048f04001d2c00572c00d204004104007b040a4401001d2c00742c003a2c003a2c00742c00572c00d704033704003a2c00002c007b04005e04002404092801003a2c00912c00572c00572c)
      (.leaf 0x3a2c00572c00742c00912c00572c00742c00742c00912c00572c00742c00742c00912c00572c00002c00742c001d2c00742c00002c00912c001d2c00742c00572c00912c00742c00742c00742c00912c001d2c00912c003a2c00742c000024003a2c00572c00572c00912c001d24001d2c00742c00742c00002c00742c00742c003a2c00912c00742c001d2c00912c00912c00002c00742c00912c00002c00742c003a2c001d2c00912c00742c001d2c00912c00572c003a2c00002c00742c00912c003a2c00572c00742c00572c001d2c00912c00742c00572c00742c00912c00742c00002c003a2c00912c003a2c00742c00742c003a2c001d2c001d2c00572c00572c00572c001d2c00912c00572c003a2c003a2c00002c00742c00572c003a2c00572c00572c00572c001d2c00742c00742c00572c00742c00742c00742c00002c00912c001d2c00742c001d2c001d2c001d2c001d2c00572c003a2c001d2c003a2c003a2c003a2c003a2c00742c00572c003a2c00572c00572c00572c00742c00742c00002c00742c00742c00742c00572c00912c00912c001d2c001d2c001d2c001d2c00742c00742c003a2c00572c003a2c003a2c003a2c001d2c00912c))

private noncomputable def rank (i : Nat) := Nat.land (entry data 24 i) 255
private noncomputable def pot (i : Nat) := Nat.land (Nat.shiftRight (entry data 24 i) 8) 255
private noncomputable def phase (i : Nat) := Nat.shiftRight (entry data 24 i) 16

/-- In each branch the template is read from least significant bit up. -/
private def pattern (r k : Nat) : Bool :=
  (if r % 2 = 1 then 17369353 else 17318473 : Nat).testBit k

private def cost (r : Nat) (b : Bool) : Nat :=
  if r % 2 = 1 then 116 * b.toNat else 28

private def pay (r : Nat) (b : Bool) : Nat :=
  if r % 2 = 1 then 28 else 116 * b.toNat

private noncomputable def edgeOK (i j : Nat) (b : Bool) : Bool :=
  decide (rank j ≤ rank i) &&
  (decide (rank j < rank i) ||
    (decide (pot j + cost (rank i) b ≤ pot i + pay (rank i) b) &&
     (decide (pot j + cost (rank i) b < pot i + pay (rank i) b) ||
       (decide (phase j = (phase i + 1) % 29) && (b == pattern (rank i) (phase i))))))

private noncomputable def check (i : Nat) : Bool :=
  decide (pot i ≤ 215) && decide (phase i < 29) &&
  (white states i == 0 || edgeOK i (white states i - 1) false) &&
  (black states i == 0 || edgeOK i (black states i - 1) true)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem verified : (List.range 662).all check = true := by decide +kernel

private theorem checked (i : Nat) (hi : i < 662) : check i = true :=
  List.all_eq_true.mp verified i (List.mem_range.mpr hi)

private theorem bounds {i : Nat} (hi : i < 662) :
    pot i ≤ 215 ∧ phase i < 29 := by
  have h := checked i hi
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1

private noncomputable def step (i : Nat) (b : Bool) :=
  bif b then black states i else white states i

private theorem transport {i : Nat} {r : Nat → Bool}
    (hi : i < 662) (h : sat nodes 27 (root states i) r) :
    step i (r 0) - 1 < 662 ∧
    sat nodes 27 (root states (step i (r 0) - 1)) (round r) ∧
    edgeOK i (step i (r 0) - 1) (r 0) = true := by
  have g := right_of_good (Rule30Certificates.GateCover.sound i hi)
  have s : sat nodes 27 (rootAt states (step i (r 0))) (round r) := g.goes r h
  have live : step i (r 0) ≠ 0 := by
    intro z
    rw [z] at s
    exact absurd s (by simp [sat,rootAt,look])
  have cap : step i (r 0) ≤ 662 := by
    cases e : r 0
    · exact g.white_le
    · exact g.black_le
  refine ⟨by omega, ?_, ?_⟩
  · cases e : step i (r 0) with
    | zero => contradiction
    | succ j => rw [e] at s; exact s
  · have c := checked i hi
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at c
    cases e : r 0 <;> rw [e] at live
    · exact c.1.2.resolve_left live
    · exact c.2.resolve_left live

/-- White, black, white, black, ... at the centre from S. -/
def Stripe (S : Nat) : Prop :=
  ∀ k, cell (S+2*k) 0 = false ∧ cell (S+2*k+1) 0 = true

/-- An eastern sample at a white centre tick. -/
def sample (S k : Nat) : Bool := cell (S+2*k) 1

private def east (t i : Nat) : Bool := cell t ((i:Int)+1)

private theorem tick (t : Nat) : east (t+1) = Rule30DrivenRightCode.step (cell t 0) (east t) := by
  funext i
  unfold east
  rw [cell]
  cases i with
  | zero => rfl
  | succ i =>
    simp only [Rule30DrivenRightCode.step,show ((i+1:Nat):Int)+1-1=(i:Int)+1 by omega]
    rfl

private theorem path {S : Nat} (h : Stripe S) :
    ∃ x : Nat → Nat, ∀ k, x k < 662 ∧ edgeOK (x k) (x (k+1)) (sample S k) = true := by
  let x : Nat → Nat := Nat.rec 0 (fun k i => step i (sample S k) - 1)
  have live (k : Nat) : x k < 662 ∧ sat nodes 27 (root states (x k)) (east (S+2*k)) := by
    induction k with
    | zero =>
      change 0 < 662 ∧ sat nodes 27 (root states 0) _
      rw [Rule30Certificates.GateCover.start]
      exact ⟨by decide,sat_one ..⟩
    | succ k ih =>
      have p := transport ih.1 ih.2
      rw [show S+2*(k+1) = S+2*k+1+1 by omega,tick,tick,(h k).1,(h k).2]
      exact ⟨p.1,p.2.1⟩
  exact ⟨x,fun k => ⟨(live k).1, (transport (live k).1 (live k).2).2.2⟩⟩

/-- Number of black samples among the first n pairs at S. -/
def K (S : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => K S n + (sample S n).toNat

private noncomputable def meter (S r : Nat) (x : Nat → Nat) (k : Nat) : Int :=
  (if r % 2 = 1 then 28*(k:Int) - 116*K S k else 116*(K S k:Int) - 28*k) - pot (x k)

private theorem metered {S r : Nat} {x : Nat → Nat}
    (flow : ∀ k, x k < 662 ∧ rank (x k) = r ∧
      edgeOK (x k) (x (k+1)) (sample S k) = true) (k : Nat) :
    meter S r x k ≤ meter S r x (k+1) ∧
      (meter S r x k = meter S r x (k+1) →
        phase (x (k+1)) = (phase (x k)+1)%29 ∧
        sample S k = pattern r (phase (x k))) := by
  have e := (flow k).2.2
  simp only [edgeOK,(flow k).2.1,(flow (k+1)).2.1,Nat.lt_irrefl,decide_false,
    Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  have m := e.2.1
  refine ⟨?_,fun eq => e.2.2.resolve_left ?_⟩
  · unfold meter
    simp only [cost,pay,K] at m ⊢
    split at m <;> rename_i h <;> simp only [h,ite_true,ite_false] <;> omega
  · intro lt
    simp only [meter,cost,pay,K] at lt eq
    split at lt <;> rename_i h <;> simp only [h,ite_true,ite_false] at eq <;> omega

private theorem period {S : Nat} (h : Stripe S) (t : Nat) (ht : S ≤ t) :
    cell (t+2) 0 = cell t 0 := by
  obtain ⟨k,rfl|rfl⟩ : ∃ k, t = S+2*k ∨ t = S+2*k+1 := ⟨(t-S)/2,by omega⟩
  · rw [show S+2*k+2 = S+2*(k+1) by omega,(h (k+1)).1,(h k).1]
  · rw [show S+2*k+1+2 = S+2*(k+1)+1 by omega,(h (k+1)).2,(h k).2]

private theorem defect {S : Nat} (h : Stripe S) (k : Nat) :
    ∃ j, k ≤ j ∧ 2*j < 4*k + S + 58 ∧ sample S j ≠ sample S (j+29) := by
  obtain ⟨i,lo,hi,d⟩ := universal_doubling_window_defect S 2 29 (2*k)
    (by decide) (by decide) (period h)
  obtain ⟨j,rfl|rfl⟩ : ∃ j, i = 2*j ∨ i = 2*j+1 := ⟨i/2,by omega⟩
  · refine ⟨j,by omega,by omega,?_⟩
    simpa only [Rule30MaskedJen.orCol,show 2*j+29*2 = 2*(j+29) by omega,(h j).1,
      (h (j+29)).1,Bool.false_or,sample,Int.zero_add] using d
  · simp only [Rule30MaskedJen.orCol,show 2*j+1+29*2 = 2*(j+29)+1 by omega,
      ← Nat.add_assoc,(h j).2,(h (j+29)).2,Bool.true_or,ne_eq,not_true_eq_false] at d

private theorem segment {S r : Nat} {x : Nat → Nat}
    (flow : ∀ k, x k < 662 ∧ rank (x k) = r ∧
      edgeOK (x k) (x (k+1)) (sample S k) = true) (h : Stripe S) (k : Nat) :
    meter S r x k < meter S r x (2*k + (S/2+59)) := by
  obtain ⟨j,lo,hi,miss⟩ := defect h k
  have mono (a b : Nat) (lt : a ≤ b) : meter S r x a ≤ meter S r x b := by
    induction b with
    | zero => rw [show a = 0 by omega]; exact Int.le_refl _
    | succ b ih =>
      by_cases p : a = b+1
      · rw [p]; exact Int.le_refl _
      exact Int.le_trans (ih (by omega)) (metered flow b).1
  apply Int.lt_of_not_ge
  intro flat
  have exactStep (i : Nat) (fit : i ≤ 29) :
      phase (x (j+i+1)) = (phase (x (j+i))+1)%29 ∧
      sample S (j+i) = pattern r (phase (x (j+i))) := by
    apply (metered flow (j+i)).2
    exact Int.le_antisymm (metered flow (j+i)).1
      (Int.le_trans (mono _ _ (by omega)) (Int.le_trans flat (mono _ _ (by omega))))
  have spin (i : Nat) (fit : i ≤ 29) : phase (x (j+i)) = (phase (x j)+i)%29 := by
    induction i with
    | zero => exact (Nat.mod_eq_of_lt (bounds (flow j).1).2).symm
    | succ i ih =>
      rw [← Nat.add_assoc j i 1,(exactStep i (by omega)).1,ih (by omega)]
      omega
  have back : phase (x (j+29)) = phase (x j) := by
    rw [spin 29 (by decide)]
    have := (bounds (flow j).1).2
    omega
  apply miss
  rw [(exactStep 29 (by decide)).2,back]
  exact (exactStep 0 (by decide)).2

private theorem logarithm (f : Nat → Int) (B : Nat)
    (mono : ∀ n, f n ≤ f (n+1)) (strict : ∀ n, f n < f (2*n+B)) (n : Nat) :
    f 0 + (1+n/B).log2 ≤ f n := by
  have grow (k : Nat) (m : Nat) (fit : B*2^k ≤ m+B) : f 0 + (k:Int) ≤ f m := by
    have le (a b : Nat) (h : a ≤ b) : f a ≤ f b := by
      induction b with
      | zero => rw [show a = 0 by omega]; exact Int.le_refl _
      | succ b ih =>
        by_cases eq : a = b+1
        · rw [eq]; exact Int.le_refl _
        exact Int.le_trans (ih (by omega)) (mono b)
    induction k generalizing m with
    | zero => simpa using le 0 m (Nat.zero_le _)
    | succ k ih =>
      rw [Nat.pow_succ, ← Nat.mul_assoc] at fit
      have p : B ≤ B*2^k := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      have a := ih (B*2^k-B) (by omega)
      have b := strict (B*2^k-B)
      have c := le (2*(B*2^k-B)+B) m (by omega)
      omega
  apply grow
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.log2_self_le (by rw [Nat.add_comm]; exact Nat.succ_ne_zero _ : 1+n/B ≠ 0)))
  rw [Nat.mul_add,Nat.mul_one]
  have := Nat.mul_div_le n B
  omega

private def costSum (S r n : Nat) := if r % 2 = 1 then 116*K S n else 28*n
private def paySum (S r n : Nat) := if r % 2 = 1 then 28*n else 116*K S n

private theorem drift {S r : Nat} {x : Nat → Nat}
    (flow : ∀ k, x k < 662 ∧ rank (x k) = r ∧
      edgeOK (x k) (x (k+1)) (sample S k) = true) (h : Stripe S) (n : Nat) :
    costSum S r n + (1+n/(S/2+59)).log2 ≤ paySum S r n + 215 := by
  have g := logarithm (meter S r x) (S/2+59)
    (fun k => (metered flow k).1) (segment flow h) n
  have p := (bounds (flow 0).1).1
  simp only [meter,K] at g
  unfold costSum paySum
  split at g <;> rename_i side <;> simp only [side,ite_true,ite_false] <;> omega

private theorem shift {S : Nat} (h : Stripe S) (i : Nat) : Stripe (S+2*i) := by
  intro k
  rw [show S+2*i+2*k=S+2*(i+k) by omega]
  exact h (i+k)

private theorem from_white {T : Nat} (h : Stripe T) :
    ∃ S ≥ T, Stripe S ∧ ∃ r, ∀ j n,
      costSum (S+2*j) r n + (1+n/(S/2+j+59)).log2 ≤ paySum (S+2*j) r n + 215 := by
  obtain ⟨x,live⟩ := path h
  have falling (i : Nat) (_ : 0 ≤ i) : rank (x (i+1)) ≤ rank (x i) := by
    have a := (live i).2
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp a).1
  obtain ⟨m,_,flat⟩ := Rule30StripCertificates.antitone_eventually_const
    (fun i => rank (x i)) 0 falling
  refine ⟨T+2*m,by omega,shift h m,rank (x m),?_⟩
  intro j n
  let S := T+2*m+2*j
  rw [show (T+2*m)/2+j+59 = S/2+59 by unfold S; omega]
  apply drift (x := fun i => x (m+j+i)) (h:=shift (shift h m) j)
  intro k
  have a : sample S k = sample T (m+j+k) := by
    unfold sample
    rw [show S+2*k = T+2*(m+j+k) by unfold S; omega]
  rw [show T+2*m+2*j=S from rfl, a,← Nat.add_assoc (m+j) k 1]
  exact ⟨(live _).1,flat _ (by omega),(live _).2⟩

private theorem normalize {T : Nat}
    (hp : ∀ t, T ≤ t → Rule30Prize.center (t+2) = Rule30Prize.center t) :
    ∃ A ≥ T, Stripe A := by
  have per (t k : Nat) (ht : T ≤ t) : cell (t+2*k) 0 = cell t 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show t+2*(k+1) = t+2*k+2 by omega]
      exact (hp _ (by omega)).trans ih
  have diff : cell T 0 ≠ cell (T+1) 0 := by
    intro e
    apply Rule30Prize.center_not_eventually_constant
    refine ⟨T,cell T 0,fun t ht => ?_⟩
    obtain ⟨k,rfl|rfl⟩ : ∃ k, t = T+2*k ∨ t = T+1+2*k := ⟨(t-T)/2,by omega⟩
    · exact per _ _ (by omega)
    · exact (per _ _ (by omega)).trans e.symm
  cases h : cell T 0 with
  | false =>
    refine ⟨T,by omega,fun k => ?_⟩
    rw [per _ _ (by omega),show T+2*k+1=T+1+2*k by omega,per _ _ (by omega)]
    exact ⟨h,by cases he : cell (T+1) 0 <;> simp_all⟩
  | true =>
    refine ⟨T+1,by omega,fun k => ?_⟩
    rw [per _ _ (by omega),show T+1+2*k+1=T+2*(k+1) by omega,per _ _ (by omega)]
    exact ⟨by cases he : cell (T+1) 0 <;> simp_all,h⟩

/-- If the centre eventually has period two, a single side of 7/29 works for
every sufficiently late white start and every window length. Each window
has its own explicit additive gap, diverging for a fixed start. -/
theorem dichotomy {T : Nat}
    (hp : ∀ t, T ≤ t → Rule30Prize.center (t+2) = Rule30Prize.center t) :
    ∃ S ≥ T, Stripe S ∧
      ((∀ j n, 116*K (S+2*j) n + (1+n/(S/2+j+59)).log2 ≤ 28*n + 215) ∨
       (∀ j n, 28*n + (1+n/(S/2+j+59)).log2 ≤ 116*K (S+2*j) n + 215)) := by
  obtain ⟨A,late,alt⟩ := normalize hp
  obtain ⟨S,after,stripe,r,h⟩ := from_white alt
  refine ⟨S,by omega,stripe,?_⟩
  by_cases low : r%2 = 1
  · left; simpa only [costSum,paySum,low,ite_true] using h
  · right; simpa only [costSum,paySum,low,ite_false] using h

/-- Arbitrarily late windows at white starts with more than 53/29 excess black
samples and other such windows with more than 53/29 deficit exclude period two. -/
theorem exclude_crossings
    (above : ∀ A, ∃ S ≥ A, cell S 0 = false ∧ ∃ n, 7*n+54 ≤ 29*K S n)
    (below : ∀ A, ∃ S ≥ A, cell S 0 = false ∧ ∃ n, 29*K S n+54 ≤ 7*n) :
    ¬ ∃ T, ∀ t, T ≤ t → Rule30Prize.center (t+2) = Rule30Prize.center t := by
  rintro ⟨T,hp⟩
  obtain ⟨S,_,h,side⟩ := dichotomy hp
  have white (t : Nat) (late : S ≤ t) (w : cell t 0 = false) : ∃ j, t=S+2*j := by
    obtain ⟨j,e|e⟩ : ∃ j, t=S+2*j ∨ t=S+2*j+1 := ⟨(t-S)/2,by omega⟩
    · exact ⟨j,e⟩
    · rw [e,(h j).2] at w
      contradiction
  rcases side with low | high
  · obtain ⟨t,late,w,n,excess⟩ := above S
    obtain ⟨j,rfl⟩ := white t late w
    have := low j n
    omega
  · obtain ⟨t,late,w,n,deficit⟩ := below S
    obtain ⟨j,rfl⟩ := white t late w
    have := high j n
    omega

end Thirty.GateDrift

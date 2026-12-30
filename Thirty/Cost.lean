module
public import Thirty.Residue
public import Thirty.Balance

/-!
# Block counts of inputs on which computation needs extra steps

A partial last block of observations can certify extra residue classes.
We pack the classes into a bit vector, count them once, and rotate the
count to an arbitrary interval of inputs. The bounds are for the one-tape
model of the official kit.
-/

@[expose] public section
namespace Thirty.Cost
open Ruliology.CellularAutomata Rule30Problem3 Rule30SourceEnergy
open Checkpoints Rays

def mask (s d b cut : Nat) : Nat :=
  flags s d b ||| ((flags s d (b+1)) % 2^cut)

theorem slow {M : Machine} {T : Nat → Nat} (ok : Computes M Rule30Prize.center T)
    {s N a x : Nat} (h : Prefix s N N a x) {k b cut j n : Nat}
    (extra : 2^(k-1) + (b+1)*2^k + cut ≤ N)
    (hj : j < 2^k) (hn : 2^(k-1) ≤ n) (res : (n + j + 1) % 2^k = N % 2^k)
    (hit : (mask s (2^k) b cut).testBit j = true) : k < T n := by
  obtain ⟨i,size,bad⟩ : ∃ i, 2^(k-1) + i*2^k + j < N ∧ s.testBit j ≠ s.testBit (i*2^k + j) := by
    rw [mask,Nat.testBit_or,Bool.or_eq_true_iff,Nat.testBit_mod_two_pow,
      Bool.and_eq_true,decide_eq_true_eq] at hit
    rcases hit with hit|⟨lt,hit⟩
    · obtain ⟨i,hi,ne⟩ := flagged hit
      have bd := Nat.mul_le_mul_right (2^k) hi
      rw [Nat.succ_mul] at extra
      exact ⟨i,by omega,ne⟩
    · obtain ⟨i,hi,ne⟩ := flagged hit
      have bd := Nat.mul_le_mul_right (2^k) hi
      exact ⟨i,by omega,ne⟩
  apply Nat.lt_of_not_ge
  intro fast
  have eq (l : Nat) (hl : l ≤ i) : s.testBit (l*2^k+j) = Rule30Prize.center n := by
    have bd : l*2^k ≤ i*2^k := Nat.mul_le_mul_right (2^k) hl
    let u := N-1-(l*2^k+j)
    have val : u+(j+1)+l*2^k=N := by
      have e : l*2^k+j+1 ≤ N :=
        Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add_right
          (Nat.le_trans bd (Nat.le_add_left _ _)) j)) size
      unfold u
      rw [Nat.sub_sub, Nat.add_assoc, show j+1+l*2^k = 1+(l*2^k+j) by omega,
        Nat.sub_add_cancel (by rw [Nat.add_comm 1]; exact e)]
    have modEq : u % 2^k = n % 2^k := by
      have e : (u+(j+1)) % 2^k = (n+(j+1)) % 2^k := by
        rw [← Nat.add_assoc n, res, ← val,
          Nat.add_mul_mod_self_right]
      have ee := congrArg (fun z => (z+(2^k-(j+1))) % 2^k) e
      simp only [Nat.mod_add_mod,Nat.add_assoc,Nat.add_sub_of_le (show j+1 ≤ 2^k by omega),
        Nat.add_mod_right] at ee
      exact ee
    rw [show l*2^k+j = N-1-u by omega,
        h.2 _ (by omega)]
    exact same_answer ok (by omega) hn modEq fast
  have left := eq 0 (by omega)
  rw [Nat.zero_mul,Nat.zero_add] at left
  exact bad (left.trans (eq i (by omega)).symm)

def bit (s i : Nat) : Int := if s.testBit i then 1 else 0

theorem rotate (s d a : Nat) :
    rsum d (fun i => bit s ((a+i)%d)) = rsum d (bit s) := by
  let f := fun i => bit s (i%d)
  have e : rsum a f + rsum d (fun i => f (a+i)) =
      rsum d (bit s) + rsum a f := by
    rw [← rsum_split, Nat.add_comm, rsum_split]
    congr 1
    · exact rsum_congr _ (fun i hi => by simp [f,Nat.mod_eq_of_lt hi])
    · exact rsum_congr _ (fun i _ => by simp [f])
  change rsum d (fun i => f (a+i)) = _
  omega

def hard (T : Nat → Nat) (B d k : Nat) : Int :=
  rsum d (fun i => if k < T (B+i) then 1 else 0)

theorem block {M : Machine} {T : Nat → Nat} (ok : Computes M Rule30Prize.center T)
    {s N a x : Nat} (h : Prefix s N N a x) {k b cut B : Nat}
    (extra : 2^(k-1) + (b+1)*2^k + cut ≤ N) (start : 2^(k-1) ≤ B) :
    rsum (2^k) (bit (mask s (2^k) b cut)) ≤ hard T B (2^k) k := by
  let d := 2^k
  let offset := N + (d - B%d)
  let f := fun i : Nat => if k < T (B+(i-1)) then (1:Int) else 0
  have reverse : hard T B d k = rsum d (fun i => f (d-i)) := by
    rw [rsum_reflect]
    simp [f, hard]
  rw [reverse, ← rotate _ _ offset]
  apply rsum_le_rsum
  intro i hi
  have pos : 0 < d := Nat.two_pow_pos _
  let j := (offset+i)%d
  have eq : (B+(d-i-1)+j+1)%d = N%d := by
    rw [show B+(d-i-1)+j+1 = B+(d-i)+j by omega]
    unfold j
    rw [Nat.add_mod_mod, show B+(d-i)+(offset+i) = N+(B-B%d)+d+d by
      have := Nat.mod_le B d
      dsimp [offset]
      have := Nat.mod_lt B pos
      omega, Nat.add_mod_right, Nat.add_mod_right,
      Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_sub_mod (n := d) B), Nat.add_zero,
      Nat.mod_mod]
  unfold bit
  split
  next e =>
    have gt := slow ok h extra (Nat.mod_lt _ pos)
      (show 2^(k-1) ≤ B+(d-i-1) by omega) eq e
    simp [f, gt]
  next => unfold f; split <;> omega

-- Each hexadecimal digit counts the set bits in its byte index.
def tbl : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
def wt : Nat → Nat → Nat
  | 0, s => (tbl >>> (4*(s%256))) % 16
  | k+1, s => wt k (s % 2^(8*2^k)) + wt k (s >>> (8*2^k))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem byte : ∀ i : Fin 256, (wt 0 i.val : Int) = rsum 8 (bit i.val) := by decide +kernel

theorem wt_spec (k s : Nat) : (wt k s : Int) = rsum (8*2^k) (bit s) := by
  induction k generalizing s with
  | zero =>
    have e := byte ⟨s%256, Nat.mod_lt _ (by decide)⟩
    dsimp only [wt] at e ⊢
    rw [Nat.mod_mod] at e
    rw [e]
    apply rsum_congr
    intro i hi
    unfold bit
    rw [show 256 = 2^8 by decide, Nat.testBit_mod_two_pow,
      decide_eq_true (show i < 8 from hi), Bool.true_and]
  | succ k ih =>
    rw [wt, Int.natCast_add, ih, ih, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two,
      rsum_split]
    congr 1
    · apply rsum_congr
      intro i hi
      rw [bit, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, bit]
    · apply rsum_congr
      intro i _
      rw [bit, Nat.testBit_shiftRight, bit]

/- How many inputs provably exceed each step budget, in every block
of the corresponding length. Each mask uses every eligible pair in the
checked prefix with one endpoint in its most recent complete block. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem counts {M : Machine} {T : Nat → Nat} (ok : Computes M Rule30Prize.center T) :
    (∀ B ≥ 32768, 65186 ≤ hard T B 65536 16) ∧
    (∀ B ≥ 65536, 114850 ≤ hard T B 131072 17) ∧
    (∀ B ≥ 131072, 98191 ≤ hard T B 262144 18) := by
  have applyCount {k b cut B val : Nat}
      (extra : 2^(k-1) + (b+1)*2^k + cut ≤ 589824)
      (start : 2^(k-1) ≤ B) (hk : 8*2^(k-3) = 2^k)
      (e : wt (k-3) (mask traceBits (2^k) b cut) = val) :
      (val:Int) ≤ hard T B (2^k) k := by
    rw [← e, wt_spec, hk]
    exact block ok swept extra start
  refine ⟨fun B h => ?_,fun B h => ?_,fun B h => ?_⟩
  · exact applyCount (k := 16) (b := 7) (cut := 32768) (val := 65186)
      (by decide) h (by decide) (by decide +kernel)
  · exact applyCount (k := 17) (b := 3) (cut := 0) (val := 114850)
      (by decide) h (by decide) (by decide +kernel)
  · exact applyCount (k := 18) (b := 0) (cut := 196608) (val := 98191)
      (by decide) h (by decide) (by decide +kernel)

theorem hard_double {T : Nat → Nat} {A v k d : Nat}
    (h : ∀ B ≥ A, (v:Int) ≤ hard T B d k) :
    ∀ B ≥ A, ((v+v:Nat):Int) ≤ hard T B (d+d) k := by
  intro B hB
  unfold hard
  rw [rsum_split, Int.natCast_add]
  simp only [← Nat.add_assoc]
  exact Int.add_le_add (h _ hB) (h (B+d) (by omega))

/-- A lower bound on the total time on every block, allowing every
integer starting point at least 131072. The average exceeds 18.24 steps. -/
theorem total_time {M : Machine} {T : Nat → Nat} (ok : Computes M Rule30Prize.center T)
    {B : Nat} (start : 131072 ≤ B) :
    4782939 ≤ rsum 262144 (fun i => (T (B+i) : Int)) := by
  obtain ⟨a,b,c⟩ := counts ok
  have h₁ := hard_double (hard_double (v := 65186) a) B (by omega)
  have h₂ := hard_double (v := 114850) b B (by omega)
  have h₃ := c B start
  have sum : (16:Int) * 262144 + hard T B 262144 16 + hard T B 262144 17 +
      hard T B 262144 18 ≤ rsum 262144 (fun i => (T (B+i):Int)) := by
    rw [show (16:Int) * 262144 = rsum 262144 (fun _ => 16) by
      rw [rsum_const]; decide]
    unfold hard
    rw [← rsum_add, ← rsum_add, ← rsum_add]
    apply rsum_le_rsum
    intro i _
    have := sixteen ok (n := B+i) (by omega)
    split <;> split <;> split <;> omega
  exact Int.le_trans (Int.add_le_add (Int.add_le_add (Int.add_le_add
    (Int.le_refl ((16:Int)*262144)) h₁) h₂) h₃) sum

end Thirty.Cost

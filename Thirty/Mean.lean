module
public import Thirty.Quartic

/-!
# An average over strides

Write A(K) = ∑_{0 ≤ k < K} E(k).  The sole hypothesis A(K) = o(K⁹)
allows exceptions, even infinitely many, and demands no rate of decay.
For nonperiodicity alone a zero lower limit suffices. Both estimates are
open for the single black seed. This module uses no data.
-/
@[expose] public section
namespace Thirty.Mean
open Ruliology.CellularAutomata Rule30SourceEnergy Rule30Prize Rule30Problem3
open Thirty.Balance Thirty.Quartic

def mass (K : Nat) : Int := rsum K energy
def Estimate : Prop := ∀ q : Nat, 0 < q → ∃ J, ∀ K ≥ J, (q:Int) * mass K ≤ (K:Int)^9

/-- A zero lower limit suffices for the first problem. -/
def Dips : Prop :=
  ∀ q : Nat, 0 < q → ∀ L : Nat, ∃ K ≥ L, (q:Int) * mass K ≤ (K:Int)^9

theorem dips (h : Estimate) : Dips := by
  intro q hq L
  obtain ⟨J,b⟩ := h q hq
  exact ⟨J+L,by omega,b _ (by omega)⟩

private theorem pos (k : Nat) : 0 ≤ energy k :=
  rsum_nonneg _ (fun _ _ => Int.sq_nonneg _)

/-- The sum over a spaced subsequence is at most the sum over the whole prefix. -/
private theorem thin (d K : Nat) (hd : 0 < d) (l : Nat) :
    rsum l (fun i => energy (d*(K+i))) ≤ mass (d*(K+l)) := by
  induction l with
  | zero => exact rsum_nonneg _ (fun i _ => pos i)
  | succ l ih =>
    rw [rsum_succ]
    have h : d*(K+l)+1 ≤ d*(K+(l+1)) := by
      rw [← Nat.add_assoc, Nat.mul_succ]
      omega
    have b := rsum_mono_len h pos
    rw [rsum_succ] at b
    unfold mass at *
    omega

private theorem choose {d a K : Nat} (hd : 0 < d) (hK : 0 < K)
    (cap : ((512*d*a:Nat):Int) * mass (2*(d*K)) ≤ ((2*(d*K):Nat):Int)^9) :
    ∃ k, d*K ≤ k ∧ k < 2*(d*K) ∧ d ∣ k ∧
      (a:Int)*energy k ≤ ((d*K:Nat):Int)^8 := by
  let D := d*K
  have above : (a:Int)*rsum K (fun i => energy (d*(K+i))) ≤ K*(D:Int)^8 := by
    have pick := thin d K hd K
    rw [show d*(K+K) = 2*D by unfold D; grind] at pick
    have b := Int.le_trans
      (Int.mul_le_mul_of_nonneg_left pick (show (0:Int) ≤ (512*d*a:Nat) by omega))
      cap
    apply Int.le_of_mul_le_mul_left (a:=512*(d:Int)) _ (by omega)
    unfold D at *
    simp only [Int.natCast_mul] at b ⊢
    grind
  apply Classical.byContradiction
  intro no
  have bad : rsum K (fun _ => (D:Int)^8+1) ≤
      rsum K (fun i => (a:Int)*energy (d*(K+i))) := by
    apply rsum_le_rsum
    intro i hi
    apply Int.add_one_le_of_lt
    apply Int.lt_of_not_ge
    intro ok
    have lt := Nat.mul_lt_mul_of_pos_left hi hd
    exact no ⟨d*(K+i),by rw [Nat.mul_add]; omega,by rw [Nat.mul_add]; omega,
      Nat.dvd_mul_right _ _,ok⟩
  rw [rsum_const, rsum_mul, Int.mul_add, Int.mul_one] at bad
  omega

/-- Every late interval [dK,2dK) contains a multiple of d with small energy. -/
theorem select_stride (h : Estimate) {d a : Nat} (hd : 0 < d) (ha : 0 < a) :
    ∃ J, ∀ K ≥ J, ∃ k, d*K ≤ k ∧ k < 2*(d*K) ∧ d ∣ k ∧
      (a:Int)*energy k ≤ ((d*K:Nat):Int)^8 := by
  have qpos : 0 < 512*d*a := Nat.mul_pos (Nat.mul_pos (by decide) hd) ha
  obtain ⟨J,cap⟩ := h (512*d*a) qpos
  refine ⟨J+1,fun K hK => ?_⟩
  exact choose hd (show 0 < K by omega)
    (cap _ (by have := Nat.le_mul_of_pos_left K hd; omega))

/-- Even arbitrarily rare small normalized sums let us test every modulus. -/
theorem rare_stride (h : Dips) {d : Nat} (hd : 0 < d) (T : Nat) :
    ∃ k, T ≤ k ∧ 0 < k ∧ d ∣ k ∧ (d:Int)*energy k ≤ (k:Int)^8 := by
  let q := 512*d*d
  have qp : 0 < q := Nat.mul_pos (Nat.mul_pos (by decide) hd) hd
  let b := 2*d
  have bp : 0 < b := by unfold b; omega
  obtain ⟨L,big,cap⟩ := h (512*q) (Nat.mul_pos (by decide) qp) (b*(T+1))
  let K := L/b
  have kbig : T+1 ≤ K := (Nat.le_div_iff_mul_le bp).2 (by rw [Nat.mul_comm]; exact big)
  have reach : 2*(d*K) ≤ L := by rw [← Nat.mul_assoc]; exact Nat.mul_div_le L b
  have upper : L ≤ 2*(2*(d*K)) := by
    have lo := Nat.mod_add_div L b
    have hi := Nat.mod_lt L bp
    have le : b ≤ b*K := Nat.le_mul_of_pos_right _ (show 0 < K by omega)
    rw [← Nat.mul_assoc 2 d]
    change L ≤ 2*(b*K)
    unfold K at *
    omega
  have e : (q:Int)*mass (2*(d*K)) ≤ ((2*(d*K):Nat):Int)^9 := by
    apply Int.le_of_mul_le_mul_left (a:=512) _ (by decide)
    have mono : mass (2*(d*K)) ≤ mass L := rsum_mono_len reach pos
    have bound := Int.le_trans (Int.mul_le_mul_of_nonneg_left mono
      (show (0:Int) ≤ (512*q:Nat) by omega)) cap
    have p := Nat.pow_le_pow_left upper 9
    have top : (L:Int)^9 ≤ 512*((2*(d*K):Nat):Int)^9 := by
      rw [Nat.mul_pow 2 (2*(d*K))] at p
      have t : ((L^9:Nat):Int) ≤ ((2^9*(2*(d*K))^9:Nat):Int) := by omega
      rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_pow, Int.natCast_pow] at t
      exact t
    have z := Int.le_trans bound top
    rw [Int.natCast_mul] at z
    rw [← Int.mul_assoc]
    exact z
  obtain ⟨k,lk,_,div,ok⟩ := choose (a:=d) hd (show 0 < K by omega) e
  have := Nat.le_mul_of_pos_left K hd
  exact ⟨k,by omega,by omega,div,Int.le_trans ok
    (by exact_mod_cast Nat.pow_le_pow_left lk 8)⟩

private theorem cancel {a m n H D V : Int} (ha : 0 < a) (hm : 0 < m)
    (edge : 4*a*H ≤ n) (win : m*(D-2*H) ≤ V ∧ V ≤ m*(D+2*H))
    (sq : (2*a*V)^2 ≤ (n*m)^2) (hn : 0 ≤ n) :
    -n ≤ a*D ∧ a*D ≤ n := by
  have nn := Int.mul_nonneg hn (Int.le_of_lt hm)
  have b : -(n*m) ≤ 2*a*V ∧ 2*a*V ≤ n*m := by
    constructor
    · apply Classical.byContradiction
      intro bad
      have := Int.mul_pos (show 0 < -(2*a*V)-n*m by omega)
        (show 0 < -(2*a*V)+n*m by omega)
      grind
    · apply Classical.byContradiction
      intro bad
      have := Int.mul_pos (show 0 < 2*a*V-n*m by omega)
        (show 0 < 2*a*V+n*m by omega)
      grind
  have := Int.mul_le_mul_of_nonneg_right edge (Int.le_of_lt hm)
  have := Int.mul_le_mul_of_nonneg_left win.1 (show 0 ≤ 2*a by omega)
  have := Int.mul_le_mul_of_nonneg_left win.2 (show 0 ≤ 2*a by omega)
  constructor <;> apply Int.le_of_mul_le_mul_left _ (show 0 < 2*m by omega) <;> grind

/-- Only the selected stride matters. Its horizon may overshoot the target. -/
theorem transfer {a n k : Nat} (ha : 0 < a) (hk : 0 < k)
    (lo : 4*a*(count k*k) ≤ n) (hi : n ≤ horizon k)
    (en : (2*(a:Int))^2*energy k ≤ (count k:Int)^2*n) :
    a * (2*(blackCount n:Int)-n).natAbs ≤ n := by
  let v := votes (count k) (fun i => i*k)
  have bb : Bands k (count k) (fun i => i*k) :=
    fun i _ => ⟨Nat.le_refl _,by rw [Nat.succ_mul]; exact Nat.lt_add_of_pos_right hk⟩
  have sq : (2*(a:Int)*rsum n v)^2 ≤ ((n:Int)*count k)^2 := by
    have e : rsum n (fun i => v i ^ 2) ≤ energy k :=
      rsum_mono_len hi (fun _ => Int.sq_nonneg _)
    have b := Int.le_trans (cauchy_schwarz n v)
      (Int.mul_le_mul_of_nonneg_left e (by omega))
    have := Int.mul_le_mul_of_nonneg_left b (Int.sq_nonneg (2*(a:Int)))
    have := Int.mul_le_mul_of_nonneg_left en (show 0 ≤ (n:Int) by omega)
    grind
  have t : 0 < count k := Nat.pow_pos (Nat.mul_pos (by decide) hk)
  have e : 4*(a:Int)*((count k*k:Nat):Int) ≤ n := by exact_mod_cast lo
  have b := cancel (by omega) (by omega) e (boundary bb n) sq (by omega)
  have s := sum_z n
  have out : (a:Int)*((2*(blackCount n:Int)-n).natAbs:Int) ≤ n := by
    rcases Int.natAbs_eq (2*(blackCount n:Int)-n) with l|l
    · rw [show ((2*(blackCount n:Int)-n).natAbs:Int) = -D0 n by omega, Int.mul_neg]
      omega
    · rw [show ((2*(blackCount n:Int)-n).natAbs:Int) = D0 n by omega]
      exact b.2
  exact_mod_cast out

private theorem choose_scale {J n : Nat} (posJ : 0 < J) (big : 64*J^4 ≤ n) :
    ∃ K, J ≤ K ∧ 4*K^4 ≤ n ∧ n ≤ 64*K^4 := by
  suffices g : ∀ b, J ≤ b → n ≤ 64*b^4 → ∃ K, J ≤ K ∧ 4*K^4 ≤ n ∧ n ≤ 64*K^4 by
    apply g (J+n+1) (by omega)
    have p := Nat.pow_le_pow_right (show 0 < J+n+1 by omega) (show 1 ≤ 4 by decide)
    rw [Nat.pow_one] at p
    omega
  intro b
  induction b with
  | zero => intro bj bn; omega
  | succ b ih =>
    intro bj bn
    by_cases eq : J = b+1
    · subst J; exact ⟨_,Nat.le_refl _,by omega,bn⟩
    by_cases bb : n ≤ 64*b^4
    · exact ih (by omega) bb
    have hb : 0 < b := by omega
    have p := Nat.pow_le_pow_left (show b+1 ≤ 2*b by omega) 4
    rw [Nat.mul_pow] at p
    exact ⟨_,bj,by omega,bn⟩

theorem balance (h : Estimate) : Problem2 := by
  intro a ha
  obtain ⟨J,ok⟩ := select_stride h (d:=1) (a:=(2*a)^2) (by decide)
    (Nat.pow_pos (by omega))
  refine ⟨64*(J+128*a)^4,fun n hn => ?_⟩
  obtain ⟨K,big,lo,hi⟩ := choose_scale (by omega) hn
  obtain ⟨k,lk,hk,_,cap⟩ := ok K (by omega)
  rw [Nat.one_mul] at lk hk cap
  apply transfer (k:=k) ha (by omega)
  · have p := Nat.pow_le_pow_left (Nat.le_of_lt hk) 3
    rw [Nat.mul_pow] at p
    have b := Nat.mul_le_mul (show 128*a ≤ K by omega) p
    unfold count
    grind
  · rw [quartic]
    exact Nat.le_trans hi (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left lk 4))
  · have goal : K^8 ≤ (count k)^2*n := by
      have mul := Nat.mul_le_mul (Nat.pow_le_pow_left lk 4) (show K^4 ≤ n by omega)
      have extra : K^8 ≤ k^4*n := by rw [show 8=4+4 by decide, Nat.pow_add]; exact mul
      have small : k^4 ≤ (count k)^2 := by
        unfold count
        rw [← Nat.pow_mul]
        exact Nat.pow_le_pow_left (by omega) 4
      exact Nat.le_trans extra (Nat.mul_le_mul_right n small)
    push_cast at cap
    exact Int.le_trans cap (by exact_mod_cast goal)

/-- Every fixed modulus eventually has a common observation interval on
which all its classes contain both colours. -/
theorem splits (h : Dips) (d : Nat) (hd : 0 < d) (T : Nat) :
    ∃ B, ∀ r < d, ∃ u v : Nat, T ≤ u ∧ u < B ∧ T ≤ v ∧ v < B ∧
      u%d = r ∧ v%d = r ∧ center u ≠ center v := by
  obtain ⟨k,big,hk,div,cap⟩ := rare_stride h hd T
  obtain ⟨l,eq⟩ := div
  let M := count k
  let u := 32*k^3*l
  have shape : horizon k = (u+u)*d := by
    rw [quartic]
    unfold u
    rw [eq]
    grind
  have two : u*d = 32*k^4 := by unfold u; rw [eq]; grind
  have le : k ≤ k^4 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hk (show 1 ≤ 4 by decide)
  have small {i : Nat} (hi : i < M) : i*k < (u+u)*d := by
    rw [← shape]
    unfold horizon
    apply Nat.mul_lt_mul_of_pos_right _ hk
    exact Nat.lt_of_lt_of_le hi (Nat.le_mul_of_pos_left _ (by omega))
  have budget : energy k < (u:Int)*(M:Int)^2 := by
    apply Int.lt_of_mul_lt_mul_left (a:=(d:Int)) _ (by omega)
    apply Int.lt_of_le_of_lt cap
    have v : k^8 < d*(u*M^2) := by
      have p : 0 < k^8 := Nat.pow_pos hk
      have size : d*(u*M^2) = 8192*k^8 := by
        unfold M count
        rw [show d*(u*((4*k)^2)^2) = (u*d)*((4*k)^2)^2 by grind, two]
        grind
      omega
    exact_mod_cast v
  unfold energy at budget
  rw [shape] at budget
  have align : Aligned d M (fun i => i*k) := fun i _ =>
    Nat.dvd_trans (show d ∣ k from ⟨l,eq⟩) (Nat.dvd_mul_left _ _)
  refine ⟨2*((u+u)*d),fun r hr => ?_⟩
  obtain ⟨x,y,lx,hx,ly,hy,rx,ry,ne⟩ := split_of_energy (x:=fun i => i*k) small budget align hr
  exact ⟨x,y,by omega,hx,by omega,hy,rx,ry,ne⟩

theorem aperiodic (h : Dips) : Problem1 := by
  rintro ⟨T,p,hp,hper⟩
  obtain ⟨_,all⟩ := splits h p hp T
  obtain ⟨x,y,hx,_,hy,_,rx,ry,ne⟩ := all 0 hp
  have same (t : Nat) (ht : T ≤ t) (q : Nat) : center (t+p*q) = center t := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ,← Nat.add_assoc,hper _ (by omega),ih]
  apply ne
  rw [← same x hx (y/p),← same y hy (x/p)]
  have := Nat.mod_add_div x p
  have := Nat.mod_add_div y p
  congr 1
  omega

theorem time (h : Dips) {M : Machine} {T : Nat → Nat}
    (ok : Computes M center T) {n : Nat} (hn : 0 < n) : n.log2+2 ≤ T n := by
  obtain ⟨B,all⟩ := splits h (2^(n.log2+1)) (Nat.two_pow_pos _) (2^n.log2)
  exact Rays.steps (N:=B) (k:=n.log2+1) all ok (Nat.le_refl _) (Nat.log2_self_le (Nat.ne_of_gt hn))

theorem joint (h : Estimate) :
    Problem1 ∧ Problem2 ∧ ∀ (M : Machine) (T : Nat → Nat), Computes M center T →
      ∀ n, 0 < n → n.log2 + 2 ≤ T n :=
  ⟨aperiodic (dips h),balance h,fun _ _ ok _ hn => time (dips h) ok hn⟩

end Thirty.Mean

module

public import Ruliology.CellularAutomata.Rule30Prize
public import Thirty.EqualityCheck
import all Thirty.EqualityCheck

/-!
# No long run of either equality template beside an alternating centre
-/

@[expose] public section

namespace Thirty.EqualityGraph

private theorem interior {lo hi d : Nat} (u : Nat → Nat) (y : Nat → Bool)
    (bound : ∀ t, lo ≤ t → t ≤ hi → inRange d (u t))
    (walk : ∀ t, lo ≤ t → t < hi → transition (u t) (y t) (u (t+1)) = true)
    (t : Nat) (ht : lo+(frontCost d - frontCost (d-1)) ≤ t)
    (te : t+(backCost d - backCost (d-1)) ≤ hi) : live (u t) := by
  have strict (s : Nat) (hs : lo ≤ s) (he : s < hi)
      (dead : ¬ (live (u s) ∧ live (u (s+1)))) : u s < u (s+1) := by
    have h := walk s hs he
    simpa only [transition,ite_eq_right dead,decide_eq_true_eq] using h
  have left (k : Nat) (he : lo+k ≤ hi) (dead : u (lo+k) < 70) : k ≤ u (lo+k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [← Nat.add_assoc] at dead ⊢
      have e := strict (lo+k) (by omega) (by omega) (fun h => (Nat.not_lt.mpr h.2.1) dead)
      have := ih (by omega) (by omega)
      omega
  have right (k : Nat) (he : lo+k ≤ hi) (dead : top ≤ u (hi-k)) :
      u (hi-k)+k < top+70 := by
    induction k with
    | zero => exact (bound hi (by omega) (by omega)).1
    | succ k ih =>
      have e := strict (hi-(k+1)) (by omega) (by omega) (fun h => (Nat.not_lt.mpr dead) h.1.2)
      rw [show hi-(k+1)+1=hi-k by omega] at e
      have := ih (by omega) (by omega)
      omega
  have l := left (t-lo) (by omega)
  have r := right (hi-t) (by omega)
  rw [show lo+(t-lo)=t by omega] at l
  rw [show hi-(hi-t)=t by omega] at r
  have info := bound t (by omega) (by omega)
  unfold inRange at info
  unfold live
  omega

private def Strip (row : Nat → Nat → Bool) (w lo hi : Nat) : Prop :=
  ∃ s : Nat → Nat, ∀ t, lo ≤ t → t ≤ hi →
    live (s t) ∧ depth (s t) = w+1 ∧ a (s t) = row t w ∧ b (s t) = row t (w+1) ∧
    (t < hi → step (s t) (row (t+1) (w+1)) = s (t+1))

private theorem widen {row : Nat → Nat → Bool}
    (rule : ∀ t i, row (t+1) (i+1) = bne (row t i) (row t (i+1) || row t (i+2)))
    {w lo hi : Nat} (h : Strip row w lo hi) (fit : backCost (w+1) - backCost w ≤ hi) :
    Strip row (w+1) (lo+(frontCost (w+1)-frontCost w)) (hi-(backCost (w+1)-backCost w)) := by
  obtain ⟨s,run⟩ := h
  let u (t : Nat) := ext (s t) (row t (w+2))
  let y (t : Nat) := row (t+1) (w+2)
  have bound (t : Nat) (ht : lo ≤ t) (te : t ≤ hi) : inRange (w+1) (u t) := by
    have tagAt := tag (run t ht te).1 (row t (w+2))
    rw [(run t ht te).2.1] at tagAt
    exact tagAt
  have walk (t : Nat) (ht : lo ≤ t) (te : t < hi) :
      transition (u t) (y t) (u (t+1)) = true := by
    obtain ⟨hi',_,ha,hb,next⟩ := run t ht (by omega)
    apply lift_step hi' (run (t+1) (by omega) (by omega)).1
    · rw [ha,hb,← rule]
      exact next te
    · intro hx
      unfold y
      rw [rule t (w+1),hx,hb]
      cases row t (w+1) <;> rfl
  refine ⟨u,fun t ht te => ?_⟩
  obtain ⟨hs,hw,_,hb,_⟩ := run t (by omega) (by omega)
  have hu := interior u y bound walk t ht (by simp only [Nat.add_sub_cancel]; omega)
  obtain ⟨d,l,r⟩ := inherit_label hs (row t (w+2)) hu
  refine ⟨hu,d.trans (congrArg Nat.succ hw),l.trans hb,r,fun lt => ?_⟩
  have hv := interior u y bound walk (t+1) (by simp only [Nat.add_sub_cancel]; omega) (by simp only [Nat.add_sub_cancel]; omega)
  have e := walk t (by omega) (by omega)
  simpa only [transition,ite_eq_left (And.intro hu hv),beq_iff_eq,y] using e

private def bit (high : Bool) (k : Nat) :=
  (if high then 17318473 else 17369353 : Nat).testBit k

private def white (high : Bool) (k : Nat) := start high + 3*k
private def black (high : Bool) (k : Nat) (x : Bool) := white high k + 1 + x.toNat

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem first : ∀ high : Bool, ∀ k : Fin 29, ∀ x : Bool,
    let i := white high k.val
    let j := black high k.val x
    let z := (k.val+1)%29
    (live i ∧ depth i = 1 ∧ a i = false ∧ b i = bit high k.val ∧ step i x = j) ∧
    (live j ∧ depth j = 1 ∧ a j = true ∧ b j = x ∧
      step j (bit high z) = white high z) := by
  decide +kernel

private theorem begin_strip {row : Nat → Nat → Bool} (high : Bool) (p : Nat)
    (alt : ∀ t, row t 0 = decide (t%2=1))
    (read : ∀ k, k < 329 → row (2*k) 1 = bit high ((p+k)%29)) :
    Strip row 0 0 656 := by
  let s (t : Nat) := if t%2=1 then black high ((p+t/2)%29) (row t 1)
    else white high ((p+t/2)%29)
  have sw (k : Nat) : s (2*k) = white high ((p+k)%29) := by
    simp only [s,show 2*k%2≠1 by omega,ite_false,show 2*k/2=k by omega]
  have sb (k : Nat) : s (2*k+1) = black high ((p+k)%29) (row (2*k+1) 1) := by
    simp only [s,show (2*k+1)%2=1 by omega,ite_true,show (2*k+1)/2=k by omega]
  refine ⟨s,fun t _ ht => ?_⟩
  obtain ⟨k,ev⟩ : ∃ k, t=2*k ∨ t=2*k+1 := ⟨t/2,by omega⟩
  have q := first high ⟨(p+k)%29,by omega⟩ (row (2*k+1) 1)
  dsimp only at q
  rcases ev with rfl|rfl
  · rw [sw,sb,read k (by omega),alt,show 2*k%2=0 by omega]
    exact ⟨q.1.1,q.1.2.1,q.1.2.2.1,q.1.2.2.2.1,fun _ => q.1.2.2.2.2⟩
  · rw [sb,alt,show (2*k+1)%2=1 by omega]
    refine ⟨q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1,fun _ => ?_⟩
    rw [show 2*k+1+1=2*(k+1) by omega,sw,read (k+1) (by omega),
      show (p+(k+1))%29=((p+k)%29+1)%29 by omega]
    exact q.2.2.2.2.2

private theorem costs : ∀ i : Fin 27,
    frontCost i.val ≤ frontCost (i.val+1) ∧ backCost i.val ≤ backCost (i.val+1) ∧
    backCost (i.val+1) ≤ 306 := by decide +kernel

/-- No eastern half-row can follow either template for 329 white ticks
when the centre alternates from white. Only sites through +28 are used. -/
theorem missing (row : Nat → Nat → Bool) (high : Bool) (p : Nat) (_hp : p < 29)
    (rule : ∀ t i, row (t+1) (i+1) = bne (row t i) (row t (i+1) || row t (i+2)))
    (alt : ∀ t, row t 0 = decide (t%2=1)) :
    ¬∀ k, k < 329 → row (2*k) 1 =
      (if high then 17318473 else 17369353 : Nat).testBit ((p+k)%29) := by
  intro read
  have strips (w : Nat) (hw : w ≤ 27) :
      Strip row w (frontCost w) (656-backCost w) := by
    induction w with
    | zero =>
      rw [show frontCost 0 = 0 by decide +kernel, show backCost 0 = 0 by decide +kernel]
      exact begin_strip high p alt read
    | succ w ih =>
      have cc := costs ⟨w, by omega⟩
      dsimp only at cc
      have h := widen rule (ih (by omega)) (by omega)
      rwa [show frontCost w+(frontCost (w+1)-frontCost w) = frontCost (w+1) by omega,
           show 656-backCost w-(backCost (w+1)-backCost w) = 656-backCost (w+1) by omega] at h
  obtain ⟨s,run⟩ := strips 27 (by decide)
  have h := run 349 (by decide +kernel) (by decide +kernel)
  have e := depth_lt h.1
  rw [h.2.1] at e
  omega

end Thirty.EqualityGraph

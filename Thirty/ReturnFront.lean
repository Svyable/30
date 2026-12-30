module
public import Ruliology.CellularAutomata.Rule30VariableBands

/-!
# All-width growth of the horizontal language

A recurring early word forces a late solid black interval. Count its predecessors
until they hit the first w+1 ages. The earliest possible copy of the resulting
shorter interval launches a right-moving front. Earlier visits to this front
must be far apart. A failed count confines the age of the interval to a short range.

We use the PrizeKit front argument of Galindo and collaborators and the
vocabulary, inverse interval and rank theorems of Molina and collaborators.
The language includes the centre and w sites to its west. This is a linear
bound, insufficient for Problem 1.
-/

@[expose] public section
namespace Thirty.ReturnFront
open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity
open Rule30HorizontalVocabulary FiniteCarpet Lower

variable {w c n T i y : Nat}

private def Slab (w c i t : Nat) : Prop :=
  Solid t (-(w:Int)+i) (-(c:Int))

private theorem transport (ic : i ≤ c) (past : i ≤ T)
    (s : Slab w c 0 T) {a : Nat} (same : row w a = row w (T-i)) :
    Slab w c i (a+i) := by
  intro p lo hi
  have e := TwinRepair.cone same i (i:=p) lo (by omega)
  rw [show T-i+i=T by omega] at e
  exact e.trans (s p (by omega) hi)

private theorem prior_ne (fit : c+3*n+8 ≤ w) (nc : n ≤ c) (old : n ≤ T)
    (s : Slab w c 0 T) {j k : Nat} (lt : j < k) (hi : k ≤ n) :
    row w (T-j) ≠ row w (T-k) := by
  intro eq
  have a := transport (by omega : k ≤ c) (by omega) s eq
  let p := -(c:Int)-n
  have on := a p (by dsimp [p]; omega) (by dsimp [p]; omega)
  have off := BlackSpacing.white_after s (k-j-1) p (by dsimp [p]; omega) (by dsimp [p]; omega)
  rw [show T-j+k=T+(k-j-1+1) by omega, off] at on
  contradiction

private theorem pack (fit : c+3*n+8 ≤ w) (nc : n ≤ c) (old : n ≤ T)
    (s : Slab w c 0 T) (hi : i ≤ n)
    (miss : ∀ j < i, ∀ a ≤ w, row w a ≠ row w (T-j))
    (v : Nat → Nat)
    (mono : ∀ x z, x < z → z < n-i → v x < v z)
    (fresh : ∀ x < n-i, w < v x ∧ Fresh w (v x) ∧
      ∀ j < i, row w (v x) ≠ row w (T-j)) : w+n+1 ≤ H w := by
  let age (x : Nat) := if x ≤ w then x else if x ≤ w+i then T-(x-(w+1)) else v (x-(w+i+1))
  have sep (x z : Nat) (xz : x < z) (hz : z ≤ w+n) : row w (age x) ≠ row w (age z) := by
    by_cases ez : z ≤ w
    · simp only [age,ite_eq_left ez,ite_eq_left (show x≤w by omega)]
      exact SecondRepair.fresh_edge ez _ xz
    by_cases bz : z ≤ w+i
    · simp only [age,ite_eq_right ez,ite_eq_left bz]
      by_cases ex : x ≤ w
      · rw [ite_eq_left ex]
        exact miss _ (by omega) _ ex
      rw [ite_eq_right ex,ite_eq_left (by omega : x≤w+i)]
      exact prior_ne fit nc old s (by omega) (by omega)
    obtain ⟨high,new,clear⟩ := fresh (z-(w+i+1)) (by omega)
    simp only [age,ite_eq_right ez,ite_eq_right bz]
    by_cases ex : x ≤ w
    · rw [ite_eq_left ex]
      exact new _ (by omega)
    rw [ite_eq_right ex]
    by_cases bx : x ≤ w+i
    · rw [ite_eq_left bx]
      exact (clear _ (by omega)).symm
    rw [ite_eq_right bx]
    exact new _ (mono _ _ (by omega) (by omega))
  have nd : ((List.range (w+n+1)).map (fun x => row w (age x))).Nodup := by
    apply nodup_map_of_inj _ List.nodup_range
    intro x hx z hz eq
    have := List.mem_range.mp hx
    have := List.mem_range.mp hz
    rcases Nat.lt_trichotomy x z with lt|e|gt
    · exact False.elim (sep x z lt (by omega) eq)
    · exact e
    · exact False.elim (sep z x gt (by omega) eq.symm)
  have bound := nd.length_le_of_subset (l₂:=language w) (fun a ha => by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact mem_language.mpr ⟨_,rfl⟩)
  simpa only [List.length_map,List.length_range,H] using bound

private theorem launch (fit : c+3*n+8 ≤ w) (hi : i ≤ n)
    (slab : Slab w c i y) :
    w ≤ y+i ∧ ∃ q : Int, -((y:Int)+1) ≤ q ∧ q ≤ -(w:Int)+i ∧
      Front none (y+1) q (-(c:Int)-1) := by
  have lower : w ≤ y+i := by
    have on := slab (-(w:Int)+i) (by omega) (by omega)
    apply Nat.le_of_not_gt
    intro bad
    rw [cell_eq_false_of_lt y _ (by omega)] at on
    contradiction
  let atDepth (j : Nat) := w ≤ j+i ∧ cell (y+1) (-(j:Int)) = true
  obtain ⟨a,⟨le,black⟩,first⟩ := least (P:=atDepth) ⟨y+1,by omega,cell_left_edge _⟩
  have small : a ≤ y+1 := Nat.le_of_not_gt fun h => first (y+1) h ⟨by omega,cell_left_edge _⟩
  refine ⟨lower,-(a:Int),by omega,by omega,black,?_⟩
  intro p lo up
  change cell (y+1) p = false
  by_cases inside : -(w:Int)+i < p
  · exact BlackSpacing.white_after slab 0 p (by omega) (by omega)
  apply Bool.eq_false_iff.mpr
  intro mark
  exact first (-p).toNat (by omega) ⟨by omega,by rw [show -(((-p).toNat):Int)=p by omega]; exact mark⟩

/-- A repeated front position must have a large time lag. Propagate the
copy to the starting age of the front to get a black cell in the white gap. -/
theorem escape {q r : Int} {t h z : Nat} (f : Front none t q r)
    (room : q+2*(h:Int) ≤ r) (west : -(w:Int) ≤ q+h) (east : r ≤ 0)
    (pos : 0 < h) (lt : z < t+h) (same : row w z = row w (t+h)) :
    z < t ∧ r < q+2*((t+h-z:Nat):Int) := by
  have hit (a : Nat) (ha : q+2*((h+a:Nat):Int) ≤ r) :
      cell (z+a) (q+((h+a:Nat):Int)) = true := by
    have eq := TwinRepair.cone same a (i:=q+((h+a:Nat):Int)) (by omega) (by omega)
    rw [eq, Nat.add_assoc]
    exact (propagate f (h+a) ha).1
  have before : z < t := by
    apply Nat.lt_of_not_ge
    intro tz
    have off := (propagate f (z-t) (by omega)).2 (q+h) (by omega) (by omega)
    rw [Nat.add_sub_of_le tz] at off
    exact Bool.noConfusion ((hit 0 (by omega)).symm.trans off)
  refine ⟨before,Int.lt_of_not_ge ?_⟩
  intro bad
  have on := hit (t-z) (by omega)
  rw [show z+(t-z)=t by omega] at on
  exact Bool.noConfusion (on.symm.trans (f.2 _ (by omega) (by omega)))

/-- The white gap ahead of the marker keeps the forward sample disjoint
from every counted predecessor of the late slab. -/
private theorem separate (nc : n ≤ c) (old : n ≤ T)
    (s : Slab w c 0 T) (hi : i ≤ n) {q : Int}
    (f : Front none (y+1) q (-(c:Int)-1))
    {h : Nat} (west : -(w:Int) ≤ q+h)
    (room : q+2*(h:Int)+2*i < -(c:Int)-1) :
    ∀ j < i, row w (y+1+h) ≠ row w (T-j) := by
  intro j hj eq
  have copy := transport (by omega : j ≤ c) (by omega) s eq
  let p := -(c:Int)-1-h-j
  have on := copy p (by dsimp [p]; omega) (by dsimp [p]; omega)
  have gap := (propagate f h (by omega)).2
  have off : cell (y+1+h+j) p = false := by
    have cone := Boundary.cone j (y+1+h) 0 p (fun a lo up => by
      rw [show cell (y+1+h) a = false from gap a (by dsimp [p] at *; omega)
        (by dsimp [p] at *; omega), cell_eq_false_of_lt 0 _ (by dsimp [p] at *; omega)])
    rw [cone,cell_eq_false_of_lt _ _ (by dsimp [p]; omega)]
  exact Bool.noConfusion (on.symm.trans off)

/-- When the front starts inside the window we can also count the most
recent predecessors of the first slab. Any overlap would put the front
inside the white cone of a wider slab. -/
private theorem extra (fit : c+3*n+8 ≤ w) (nc : n ≤ c) (old : n ≤ T)
    (s : Slab w c 0 T) (hi : i ≤ n) (a : Slab w c i y)
    (first : ∀ b < y, ¬ Slab w c i b) {q : Int}
    (upper : q ≤ -(w:Int)+i) (mark : cell (y+1) q = true)
    {l : Nat} (ly : l ≤ y) (lq : -(w:Int)+l < q) :
    Fresh w (y-l) ∧ ∀ j < i, row w (y-l) ≠ row w (T-j) := by
  constructor
  · intro z hz eq
    apply first (z+l) (by omega)
    intro p lo up
    have e := TwinRepair.cone eq l (i:=p) (by omega) (by omega)
    rw [Nat.sub_add_cancel ly] at e
    exact e.trans (a p lo up)
  intro j hj eq
  have copy := transport (by omega : j ≤ c) (by omega) s eq
  rcases Nat.lt_trichotomy j l with lt|e|gt
  · exact first (y-l+j) (by omega) fun p lo up => copy p (by omega) up
  · rw [show y-l+j=y by omega] at copy
    have off := BlackSpacing.white_after copy 0 q (by omega) (by omega)
    exact Bool.noConfusion (mark.symm.trans off)
  let p := -(c:Int)-n
  have on := copy p (by dsimp [p]; omega) (by dsimp [p]; omega)
  have off := BlackSpacing.white_after a (j-l-1) p (by dsimp [p]; omega) (by dsimp [p]; omega)
  rw [show y-l+j=y+(j-l-1+1) by omega, off] at on
  contradiction

private theorem late_start (fit : c+3*n+8 ≤ w) (gain : c+4*n+8 ≤ w+i) (nc : n ≤ c) (old : n ≤ T)
    (s : Slab w c 0 T) (hi : i ≤ n)
    (miss : ∀ j < i, ∀ b ≤ w, row w b ≠ row w (T-j))
    (a : Slab w c i y) (first : ∀ b < y, ¬ Slab w c i b)
    (wy : w ≤ y) (yw : y ≤ w+i) {q : Int}
    (lower : -((y:Int)+1) ≤ q) (upper : q ≤ -(w:Int)+i)
    (f : Front none (y+1) q (-(c:Int)-1)) : w+n+1 ≤ H w := by
  let m := min (y-w) (q+w).toNat
  let b := max 1 (-(w:Int)-q).toNat
  have mm : m ≤ y-w ∧ m ≤ (q+w).toNat ∧ (m=y-w ∨ m=(q+w).toNat) := by dsimp [m]; omega
  have bb : 1 ≤ b ∧ -(w:Int) ≤ q+b ∧ (b=1 ∨ (b:Int)= -(w:Int)-q) := by dsimp [b]; omega
  let v (x : Nat) := if x < m then y-m+1+x else y+1+(b+x-m)
  apply pack fit nc old s hi miss v
  · intro x z xz _
    dsimp [v]; split <;> split <;> omega
  intro x hx
  by_cases early : x < m
  · rw [show v x = y-(m-1-x) by dsimp [v]; rw [ite_eq_left early]; omega]
    exact ⟨by omega,extra fit nc old s hi a first upper f.1 (by omega) (by omega)⟩
  rw [show v x = y+1+(b+x-m) by simp [v,early]]
  refine ⟨by omega,?_,separate nc old s hi f (by omega) (by omega)⟩
  have margin : 3*q+4*((b+x-m:Nat):Int)+2*((y:Int)+1) ≤
      -(c:Int)-1 := by omega
  exact first_visit f (b+x-m) (by omega) (by simp [radius]; omega)
    (by simp [radius]; omega) (by simp [radius]; omega) (by omega)

private theorem early_start (fit : c+5*n+8 ≤ w) (nc : n ≤ c) (old : n ≤ T)
    (s : Slab w c 0 T) (hi : i ≤ n)
    (miss : ∀ j < i, ∀ b ≤ w, row w b ≠ row w (T-j))
    (wy : w ≤ y+i) (yw : y < w) {q : Int}
    (lower : -((y:Int)+1) ≤ q) (upper : q ≤ -(w:Int)+i)
    (f : Front none (y+1) q (-(c:Int)-1)) : w+n+1 ≤ H w := by
  apply pack (by omega) nc old s hi miss (fun x => y+1+(w-y+x))
  · intro x z xz _
    omega
  intro x hx
  refine ⟨by omega,?_,separate nc old s hi f (by omega) (by omega)⟩
  exact first_visit f (w-y+x) (by omega) (by simp [radius]; omega)
    (by simp [radius]; omega) (by simp [radius]; omega) (by omega)

/-- A shortfall forces an early black interval with a restricted age. -/
private theorem dated (fit : c+3*n+8 ≤ w) (nc : n ≤ c) (old : n ≤ T)
    (s : Slab w c 0 T) (small : H w < w+n+1) :
    c+5*n+8 > w ∧ ∃ y, w ≤ y+n ∧
      (y < w ∨ y < c+4*n+8) ∧ Slab w c n y := by
  let hit (j : Nat) := ∃ b ≤ w, row w b = row w (T-j)
  have any : ∃ j < n, hit j := by
    apply Classical.byContradiction
    intro none
    apply Nat.not_le_of_lt small
    apply pack fit nc old s (Nat.le_refl n)
      (fun j hj b hb eq => none ⟨j,hj,b,hb,eq⟩) id
    · intro x z _ _; omega
    · intro x _; omega
  obtain ⟨i,⟨hi,t,tw,same⟩,prev⟩ := least (P:=fun j => j<n ∧ hit j) any
  have miss : ∀ j < i, ∀ b ≤ w, row w b ≠ row w (T-j) :=
    fun j hj b hb eq => prev j hj ⟨by omega,b,hb,eq⟩
  have narrow := transport (by omega : i ≤ c) (by omega) s same
  obtain ⟨y,a,first⟩ := least (P:=Slab w c i) ⟨_,narrow⟩
  have yw : y ≤ w+i := Nat.le_trans (Nat.le_of_not_gt fun h => first _ h narrow) (by omega)
  obtain ⟨wy,q,lower,upper,f⟩ := launch fit (by omega : i ≤ n) a
  have broad : Slab w c n y := fun p lo up => a p (by omega) up
  by_cases later : w ≤ y
  · have cost : w+i < c+4*n+8 := Nat.lt_of_not_ge fun ok =>
      Nat.not_le_of_lt small (late_start fit ok nc old s (by omega) miss a first later yw lower upper f)
    exact ⟨by omega,y,by omega,Or.inr (by omega),broad⟩
  · have cost : w < c+5*n+8 := Nat.lt_of_not_ge fun ok =>
      Nat.not_le_of_lt small (early_start ok nc old s (by omega : i ≤ n) miss wy
        (by omega) lower upper f)
    exact ⟨cost,y,by omega,Or.inl (by omega),broad⟩

/-- For the single black seed, a black interval at time T ≥ n
generates at least n words in addition to the first w+1. -/
theorem of_solid (fit : c+5*n+8 ≤ w) (nc : n ≤ c) (old : n ≤ T)
    (black : ∀ p : Int, -(w:Int) ≤ p → p ≤ -(c:Int) → cell T p = true) :
    w+n+1 ≤ H w := by
  apply Nat.le_of_not_gt
  intro small
  have s : Slab w c 0 T := by simpa [Slab,Solid] using black
  have := (dated (by omega) nc old s small).1
  omega

private theorem shortage {D : Nat} (fit : 4*n+D+10 ≤ w)
    (base : w-D+1 ≤ (recurrentWords w).length) (small : H w < w+n+1) :
    6*n+D+10 > w ∧ ∃ y, w ≤ y+n ∧
      (y < w ∨ y < 5*n+D+10) ∧ Slab w (n+D+2) n y := by
  rcases vocabulary_or_black (show n+D < w by omega) with many | often
  · omega
  obtain ⟨t,old,solid⟩ := often n
  have s : Slab w (n+D+2) 0 t := fun p lo up => solid p (by omega) (by omega)
  obtain ⟨cost,y,cap,bound,a⟩ := dated (by omega) (by omega : n ≤ n+D+2) old s small
  exact ⟨by omega,y,cap,by omega,a⟩

/-- Every width, with a single additive constant independent of the width. -/
theorem all_widths : ∃ C, ∀ w : Nat, 7*w ≤ 6*H w + C := by
  obtain ⟨D,base⟩ := TemporalRank.recurrent_almost_full_linear
  refine ⟨D+10,fun w => ?_⟩
  have init := FourthRepair.four_lower w
  by_cases big : D+10 ≤ w
  · let n := (w-(D+10))/6
    have fits : 6*n+D+10 ≤ w := by dsimp [n]; omega
    have many : w+n+1 ≤ H w := by
      apply Nat.le_of_not_gt
      intro small
      have := (shortage (by omega : 4*n+D+10 ≤ w) (base w (by omega)) small).1
      omega
    dsimp [n] at many
    omega
  · omega

private def scale (D m : Nat) := 14*m+4*D+100

private def Dated (D m t : Nat) : Prop :=
  11*m+4*D+100 ≤ t ∧ t < 15*m+D+10 ∧
    Slab (scale D m) (3*m+D+2) (3*m) t

private theorem frozen {D m x y : Nat} (a : Dated D m x) (b : Dated D (m+1) y) :
    x = y := by
  obtain ⟨xl,xh,A⟩ := a
  obtain ⟨yl,yh,B⟩ := b
  have aa : Solid x (-(scale D m:Int)+(3*m:Nat)) (-((3*m+D:Nat):Int)-2) :=
    fun p lo up => A p lo (by omega)
  have bb : Solid y (-(scale D (m+1):Int)+(3*(m+1):Nat)) (-((3*(m+1)+D:Nat):Int)-2) :=
    fun p lo up => B p lo (by omega)
  exact Rule30VariableBands.lock (span:=4*m) (C:=3*(m+1)+D) aa bb
    (by omega) (by omega) (by omega) (by omega) (by dsimp [scale]; omega) (by dsimp [scale]; omega)

/-- Every sufficiently late proportional band contains a width with
at least 17/14 times its width in words, up to an additive constant. -/
theorem bands : ∃ M C : Nat, ∀ m ≥ M, ∃ w, 14*m ≤ w ∧ w ≤ 22*m ∧ 17*w ≤ 14*H w+C := by
  obtain ⟨D,base⟩ := TemporalRank.recurrent_almost_full_linear
  refine ⟨4*D+100,12*D+300,fun m large => ?_⟩
  apply Classical.byContradiction
  intro none
  have event (k : Nat) (lo : m ≤ k) (hi : 2*k ≤ 3*m) : ∃ t, Dated D k t := by
    let w := scale D k
    have eq : w = 14*k+4*D+100 := rfl
    have small : H w < w+3*k+1 :=
      Nat.lt_of_not_ge fun ge => none ⟨w,by omega,by omega,by omega⟩
    obtain ⟨_,t,low,high,a⟩ :=
      shortage (by omega : 4*(3*k)+D+10 ≤ w) (base w (by omega)) small
    exact ⟨t,by omega,by omega,a⟩
  obtain ⟨t,start⟩ := event m (by omega) (by omega)
  have chain (k : Nat) (cap : 2*k ≤ m) : Dated D (m+k) t := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      obtain ⟨u,next⟩ := event (m+k+1) (by omega) (by omega)
      have same := frozen (ih (by omega)) next
      exact same.symm ▸ next
  have stop := (chain (m/2) (by omega)).1
  have early := start.2.1
  omega

theorem cofinal : ∃ C : Nat, ∀ N : Nat, ∃ w ≥ N, 17*w ≤ 14*H w+C := by
  obtain ⟨M,C,h⟩ := bands
  refine ⟨C,fun N => ?_⟩
  obtain ⟨w,low,_,rich⟩ := h (M+N) (by omega)
  exact ⟨w,by omega,rich⟩

end Thirty.ReturnFront

module

public import Ruliology.CellularAutomata.Rule30VariableBands

/-!
# More spatial words in the single-seed orbit

Let H(w) count the words at sites 0, −1, …, −w over all times. We prove
71 w ≤ 60 H(w) at arbitrarily large widths, with a width in [540 m, 900 m]
for every sufficiently large m.

The proof uses Katip Kurtuluş's horizontal vocabulary and variable-band
arguments in the kit. The change is to count words and find black intervals
at *different* widths. When matching up to n preceding rows at width w, only
the slab from −w+n eastward needs to be black. We may find this slab using
a smaller vocabulary at width w−n. That brings its right endpoint closer
to the centre, leaving enough common black cells to identify the age of
a collision at consecutive scales.

This is a linear spatial vocabulary lower bound. The known upper bounds
assuming a periodic centre are exponential, so Problem 1 remains open.
-/

@[expose] public section

namespace Thirty.Propagation

open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity
open Rule30HorizontalVocabulary FiniteCarpet FlexibleSpacing

/-- Count the n+1 predecessors of a slab together with the early sample.
The left endpoint of the slab is only −w+n. A collision dates an equally
wide slab among the early ages. -/
theorem narrow_date {w c n k h T : Nat} (room : c+2+3*n ≤ w) (back : n ≤ c)
    (past : n ≤ T) (slab : Solid T (-(w:Int)+n) (-(c:Int)-2))
    (sample : Catalogue w k h) (small : H w < w+k+n+1) :
    ∃ t, TimeAt w c n h t := by
  obtain ⟨ages,size,early,unique⟩ := sample
  let prior (i : Nat) := row w (T-i)
  have apart {i j : Nat} (lt : i < j) (bound : j ≤ n) : prior i ≠ prior j := by
    intro same
    let p : Int := -(c:Int)-2-n
    have eq := Boundary.cone j (T-i) (T-j) p (fun a lo hi =>
      readRow (show row w (T-i) = row w (T-j) from same) a
        (by dsimp [p] at *; omega) (by dsimp [p] at *; omega))
    have off := BlackSpacing.white_after slab (j-i-1) p (by dsimp [p]; omega) (by dsimp [p]; omega)
    have on := slab p (by dsimp [p]; omega) (by dsimp [p]; omega)
    rw [show T-i+j = T+(j-i-1+1) by omega, show T-j+j = T by omega, off, on] at eq
    contradiction
  have hit : ∃ i ≤ n, ∃ t ∈ ages, row w t = prior i := by
    apply Classical.byContradiction
    intro miss
    have nd : ((List.range (n+1)).map prior).Nodup := by
      apply nodup_map_of_inj _ List.nodup_range
      intro i hi j hj eq
      have ih := List.mem_range.mp hi
      have jh := List.mem_range.mp hj
      rcases Nat.lt_trichotomy i j with lt|e|gt
      · exact False.elim (apart lt (by omega) eq)
      · exact e
      · exact False.elim (apart gt (by omega) eq.symm)
    have all : (ages.map (row w) ++ (List.range (n+1)).map prior).Nodup := by
      refine List.nodup_append.mpr ⟨unique, nd, ?_⟩
      intro v hv z hz eq
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      exact miss ⟨i,Nat.le_of_lt_succ (List.mem_range.mp hi),t,ht,eq⟩
    have cap := all.length_le_of_subset (l₂ := language w) (fun v hv => by
      rcases List.mem_append.mp hv with h | h
      · obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
        exact mem_language.mpr ⟨t,rfl⟩
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
        exact mem_language.mpr ⟨T-i,rfl⟩)
    simp only [List.length_append,List.length_map,List.length_range] at cap
    change (language w).length < _ at small
    omega
  obtain ⟨i,hi,t,ht,same⟩ := hit
  have copy : Solid (t+i) (-(w:Int)+n) (-(c:Int)-2) := by
    intro p lo up
    have eq := Boundary.cone i t (T-i) p (fun a _ _ =>
      readRow (show row w t = row w (T-i) from same) a (by omega) (by omega))
    rw [show T-i+i=T by omega] at eq
    exact eq.trans (slab p lo up)
  have edge := copy (-(w:Int)+n) (by omega) (by omega)
  refine ⟨t+i,?_,by have := early t ht; omega,copy⟩
  apply Nat.le_of_not_gt
  intro before
  rw [cell_eq_false_of_lt (t+i) _ (by omega)] at edge
  contradiction

/-- If both widths are deficient, there is a solid interval at an age
between 540m and 760m. The right cutoff is supplied by width 540m. -/
theorem two_widths {m D : Nat} (large : D+2 ≤ m)
    (base : 540*m-D+1 ≤ (recurrentWords (540*m)).length)
    (narrow : H (540*m) < 639*m) (wide : H (600*m) < 710*m) :
    ∃ t, TimeAt (600*m) (99*m+D) (60*m) (100*m) t := by
  rcases vocabulary_or_black (show 99*m+D < 540*m by omega) with rich | often
  · omega
  obtain ⟨T,old,solid⟩ := often (60*m)
  obtain ⟨ages,size,early,nd⟩ :=
    TwinRepair.twin_sample (w := 600*m) (k := 50*m) (by omega)
  apply narrow_date (k := 50*m) (T := T) (by omega) (by omega) old
  · exact fun p lo hi => solid p (by omega) hi
  · exact ⟨ages,by omega,fun t ht => by have := early t ht; omega,nd⟩
  · omega

set_option maxRecDepth 4096 in
/-- The age is forced to stay fixed between consecutive scales. -/
theorem frozen {m D x y : Nat} (large : D+1700 ≤ m)
    (a : TimeAt (600*m) (99*m+D) (60*m) (100*m) x)
    (b : TimeAt (600*(m+1)) (99*(m+1)+D) (60*(m+1)) (100*(m+1)) y) :
    x = y := by
  obtain ⟨xl,xh,A⟩ := a
  obtain ⟨yl,yh,B⟩ := b
  exact Rule30VariableBands.lock (span := 220*m+760) (C := 99*(m+1)+D) A B
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- On each sufficiently large band at least one width reaches 71/60. -/
theorem bands : ∃ M : Nat, ∀ m ≥ M, ∃ w, 540*m ≤ w ∧ w ≤ 900*m ∧ 71*w ≤ 60*H w := by
  obtain ⟨D,base⟩ := TemporalRank.recurrent_almost_full_linear
  refine ⟨D+1700, fun m large => ?_⟩
  apply Classical.byContradiction
  intro none
  have event (a : Nat) (lo : m ≤ a) (hi : 2*a ≤ 3*m) :
      ∃ t, TimeAt (600*a) (99*a+D) (60*a) (100*a) t := by
    apply two_widths (by omega) (base _ (by omega))
    · exact Nat.lt_of_not_ge fun h => none ⟨540*a,by omega,by omega,by omega⟩
    · exact Nat.lt_of_not_ge fun h => none ⟨600*a,by omega,by omega,by omega⟩
  obtain ⟨t,start⟩ := event m (by omega) (by omega)
  have chain (i : Nat) (fit : 2*i ≤ m) :
      TimeAt (600*(m+i)) (99*(m+i)+D) (60*(m+i)) (100*(m+i)) t := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      obtain ⟨v,next⟩ := event (m+i+1) (by omega) (by omega)
      have same := frozen (by omega) (ih (by omega)) next
      exact same.symm ▸ next
  have last := (chain (m/2) (by omega)).1
  have first := start.2.1
  omega

/-- Unconditional cofinal lower bound for single-seed horizontal diversity. -/
theorem cofinal_71_over_60 : ∀ M : Nat, ∃ w ≥ M, 71*w ≤ 60*H w := by
  obtain ⟨B,rich⟩ := bands
  intro M
  obtain ⟨w,lower,_,bound⟩ := rich (M+B) (by omega)
  exact ⟨w,by omega,bound⟩

end Thirty.Propagation

module
public import Thirty.EqualityData

/-!
# A local certificate for the two equality cycles

States 70 through top - 1 label adjacent columns in a finite eastern
strip. Each state records two temporal successors and two possible
extensions to the right. States below 70 and from top to top+69 are
pruning ranks. Any edge incident to a pruning rank increases the tag.
-/

@[expose] public section

namespace Thirty.EqualityGraph

private def field (i : Nat) := Nat.shiftRight (table i) (64 * (i % 128))
private def depth (i : Nat) := Nat.land (field i) 31
private def a (i : Nat) := (field i).testBit 5
private def b (i : Nat) := (field i).testBit 6
private def step (i : Nat) (y : Bool) :=
  Nat.land (Nat.shiftRight (field i) (if y then 22 else 8)) 16383
private def ext (i : Nat) (x : Bool) :=
  Nat.land (Nat.shiftRight (field i) (if x then 50 else 36)) 16383
private def live (i : Nat) : Prop := 70 ≤ i ∧ i < top
private instance (i : Nat) : Decidable (live i) := by unfold live; infer_instance

private def transition (u : Nat) (y : Bool) (v : Nat) : Bool :=
  if live u ∧ live v then step u y == v else decide (u < v)

private def inRange (d u : Nat) : Prop :=
  u < top + 70 ∧ (70 ≤ u ∨ u < frontCost d - frontCost (d-1)) ∧
  (u < top ∨ top + 70 ≤ u + (backCost d - backCost (d-1)))

private instance (d u : Nat) : Decidable (inRange d u) := by unfold inRange; infer_instance

private def test (i : Nat) (x : Bool) : Bool :=
  let u := ext i x
  let j := step i (bne (a i) (b i || x))
  decide (inRange (depth i) u) &&
  (if live u then (depth u == depth i + 1 && a u == b i && b u == x) else true) &&
  (if live j then
    ((x && !b i) || transition u false (ext j false)) &&
    ((x && b i) || transition u true (ext j true)) else true)

private def check (i : Nat) : Bool :=
  if live i then decide (depth i < 28) && test i false && test i true else true

private def chunk (d : Nat) : Bool :=
  (List.range 128).all fun i => check (128*d+i)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem good0 : chunk 0 = true := by decide +kernel
private theorem good1 : chunk 1 = true := by decide +kernel
private theorem good2 : chunk 2 = true := by decide +kernel
private theorem good3 : chunk 3 = true := by decide +kernel
private theorem good4 : chunk 4 = true := by decide +kernel
private theorem good5 : chunk 5 = true := by decide +kernel
private theorem good6 : chunk 6 = true := by decide +kernel
private theorem good7 : chunk 7 = true := by decide +kernel
private theorem good8 : chunk 8 = true := by decide +kernel
private theorem good9 : chunk 9 = true := by decide +kernel
private theorem good10 : chunk 10 = true := by decide +kernel
private theorem good11 : chunk 11 = true := by decide +kernel
private theorem good12 : chunk 12 = true := by decide +kernel
private theorem good13 : chunk 13 = true := by decide +kernel
private theorem good14 : chunk 14 = true := by decide +kernel
private theorem good15 : chunk 15 = true := by decide +kernel
private theorem good16 : chunk 16 = true := by decide +kernel
private theorem good17 : chunk 17 = true := by decide +kernel
private theorem good18 : chunk 18 = true := by decide +kernel
private theorem good19 : chunk 19 = true := by decide +kernel
private theorem good20 : chunk 20 = true := by decide +kernel
private theorem good21 : chunk 21 = true := by decide +kernel
private theorem good22 : chunk 22 = true := by decide +kernel
private theorem good23 : chunk 23 = true := by decide +kernel
private theorem good24 : chunk 24 = true := by decide +kernel
private theorem good25 : chunk 25 = true := by decide +kernel
private theorem good26 : chunk 26 = true := by decide +kernel
private theorem good27 : chunk 27 = true := by decide +kernel
private theorem good28 : chunk 28 = true := by decide +kernel
private theorem good29 : chunk 29 = true := by decide +kernel
private theorem good30 : chunk 30 = true := by decide +kernel
private theorem good31 : chunk 31 = true := by decide +kernel
private theorem good32 : chunk 32 = true := by decide +kernel
private theorem good33 : chunk 33 = true := by decide +kernel
private theorem good34 : chunk 34 = true := by decide +kernel
private theorem good35 : chunk 35 = true := by decide +kernel
private theorem good36 : chunk 36 = true := by decide +kernel
private theorem good37 : chunk 37 = true := by decide +kernel
private theorem good38 : chunk 38 = true := by decide +kernel
private theorem good39 : chunk 39 = true := by decide +kernel
private theorem good40 : chunk 40 = true := by decide +kernel
private theorem good41 : chunk 41 = true := by decide +kernel
private theorem good42 : chunk 42 = true := by decide +kernel
private theorem good43 : chunk 43 = true := by decide +kernel
private theorem good44 : chunk 44 = true := by decide +kernel
private theorem good45 : chunk 45 = true := by decide +kernel
private theorem good46 : chunk 46 = true := by decide +kernel
private theorem good47 : chunk 47 = true := by decide +kernel
private theorem good48 : chunk 48 = true := by decide +kernel
private theorem good49 : chunk 49 = true := by decide +kernel
private theorem good50 : chunk 50 = true := by decide +kernel
private theorem good51 : chunk 51 = true := by decide +kernel
private theorem good52 : chunk 52 = true := by decide +kernel
private theorem good53 : chunk 53 = true := by decide +kernel
private theorem good54 : chunk 54 = true := by decide +kernel
private theorem good55 : chunk 55 = true := by decide +kernel
private theorem good56 : chunk 56 = true := by decide +kernel
private theorem good57 : chunk 57 = true := by decide +kernel
private theorem good58 : chunk 58 = true := by decide +kernel
private theorem good59 : chunk 59 = true := by decide +kernel
private theorem good60 : chunk 60 = true := by decide +kernel
private theorem good61 : chunk 61 = true := by decide +kernel
private theorem good62 : chunk 62 = true := by decide +kernel
private theorem good63 : chunk 63 = true := by decide +kernel
private theorem good64 : chunk 64 = true := by decide +kernel
private theorem good65 : chunk 65 = true := by decide +kernel
private theorem good66 : chunk 66 = true := by decide +kernel
private theorem good67 : chunk 67 = true := by decide +kernel
private theorem good68 : chunk 68 = true := by decide +kernel
private theorem good69 : chunk 69 = true := by decide +kernel
private theorem good70 : chunk 70 = true := by decide +kernel
private theorem good71 : chunk 71 = true := by decide +kernel
private theorem good72 : chunk 72 = true := by decide +kernel
private theorem good73 : chunk 73 = true := by decide +kernel
private theorem good74 : chunk 74 = true := by decide +kernel
private theorem good75 : chunk 75 = true := by decide +kernel
private theorem good76 : chunk 76 = true := by decide +kernel
private theorem good77 : chunk 77 = true := by decide +kernel
private theorem good78 : chunk 78 = true := by decide +kernel
private theorem good79 : chunk 79 = true := by decide +kernel
private theorem good80 : chunk 80 = true := by decide +kernel
private theorem good81 : chunk 81 = true := by decide +kernel
private theorem good82 : chunk 82 = true := by decide +kernel
private theorem good83 : chunk 83 = true := by decide +kernel
private theorem good84 : chunk 84 = true := by decide +kernel
private theorem good85 : chunk 85 = true := by decide +kernel
private theorem good86 : chunk 86 = true := by decide +kernel
private theorem good87 : chunk 87 = true := by decide +kernel
private theorem good88 : chunk 88 = true := by decide +kernel
private theorem good89 : chunk 89 = true := by decide +kernel
private theorem good90 : chunk 90 = true := by decide +kernel
private theorem good91 : chunk 91 = true := by decide +kernel
private theorem good92 : chunk 92 = true := by decide +kernel
private theorem good93 : chunk 93 = true := by decide +kernel
private theorem good94 : chunk 94 = true := by decide +kernel
private theorem good95 : chunk 95 = true := by decide +kernel
private theorem good96 : chunk 96 = true := by decide +kernel
private theorem good97 : chunk 97 = true := by decide +kernel
private theorem good98 : chunk 98 = true := by decide +kernel
private theorem good99 : chunk 99 = true := by decide +kernel
private theorem good100 : chunk 100 = true := by decide +kernel
private theorem good101 : chunk 101 = true := by decide +kernel
private theorem good102 : chunk 102 = true := by decide +kernel
private theorem good103 : chunk 103 = true := by decide +kernel
private theorem good104 : chunk 104 = true := by decide +kernel
private theorem good105 : chunk 105 = true := by decide +kernel
private theorem good106 : chunk 106 = true := by decide +kernel
private theorem good107 : chunk 107 = true := by decide +kernel
private theorem good108 : chunk 108 = true := by decide +kernel
private theorem good109 : chunk 109 = true := by decide +kernel
private theorem good110 : chunk 110 = true := by decide +kernel
private theorem good111 : chunk 111 = true := by decide +kernel
private theorem good112 : chunk 112 = true := by decide +kernel
private theorem good113 : chunk 113 = true := by decide +kernel
private theorem good114 : chunk 114 = true := by decide +kernel
private theorem good115 : chunk 115 = true := by decide +kernel
private theorem good116 : chunk 116 = true := by decide +kernel
private theorem good117 : chunk 117 = true := by decide +kernel
private theorem good118 : chunk 118 = true := by decide +kernel
private theorem good119 : chunk 119 = true := by decide +kernel
private theorem good120 : chunk 120 = true := by decide +kernel
private theorem good121 : chunk 121 = true := by decide +kernel
private theorem good122 : chunk 122 = true := by decide +kernel
private theorem good123 : chunk 123 = true := by decide +kernel
private theorem good124 : chunk 124 = true := by decide +kernel
private theorem good125 : chunk 125 = true := by decide +kernel
private theorem good126 : chunk 126 = true := by decide +kernel

private theorem verified : ∀ d, d < 127 → chunk d = true
  | 0, _ => good0
  | 1, _ => good1
  | 2, _ => good2
  | 3, _ => good3
  | 4, _ => good4
  | 5, _ => good5
  | 6, _ => good6
  | 7, _ => good7
  | 8, _ => good8
  | 9, _ => good9
  | 10, _ => good10
  | 11, _ => good11
  | 12, _ => good12
  | 13, _ => good13
  | 14, _ => good14
  | 15, _ => good15
  | 16, _ => good16
  | 17, _ => good17
  | 18, _ => good18
  | 19, _ => good19
  | 20, _ => good20
  | 21, _ => good21
  | 22, _ => good22
  | 23, _ => good23
  | 24, _ => good24
  | 25, _ => good25
  | 26, _ => good26
  | 27, _ => good27
  | 28, _ => good28
  | 29, _ => good29
  | 30, _ => good30
  | 31, _ => good31
  | 32, _ => good32
  | 33, _ => good33
  | 34, _ => good34
  | 35, _ => good35
  | 36, _ => good36
  | 37, _ => good37
  | 38, _ => good38
  | 39, _ => good39
  | 40, _ => good40
  | 41, _ => good41
  | 42, _ => good42
  | 43, _ => good43
  | 44, _ => good44
  | 45, _ => good45
  | 46, _ => good46
  | 47, _ => good47
  | 48, _ => good48
  | 49, _ => good49
  | 50, _ => good50
  | 51, _ => good51
  | 52, _ => good52
  | 53, _ => good53
  | 54, _ => good54
  | 55, _ => good55
  | 56, _ => good56
  | 57, _ => good57
  | 58, _ => good58
  | 59, _ => good59
  | 60, _ => good60
  | 61, _ => good61
  | 62, _ => good62
  | 63, _ => good63
  | 64, _ => good64
  | 65, _ => good65
  | 66, _ => good66
  | 67, _ => good67
  | 68, _ => good68
  | 69, _ => good69
  | 70, _ => good70
  | 71, _ => good71
  | 72, _ => good72
  | 73, _ => good73
  | 74, _ => good74
  | 75, _ => good75
  | 76, _ => good76
  | 77, _ => good77
  | 78, _ => good78
  | 79, _ => good79
  | 80, _ => good80
  | 81, _ => good81
  | 82, _ => good82
  | 83, _ => good83
  | 84, _ => good84
  | 85, _ => good85
  | 86, _ => good86
  | 87, _ => good87
  | 88, _ => good88
  | 89, _ => good89
  | 90, _ => good90
  | 91, _ => good91
  | 92, _ => good92
  | 93, _ => good93
  | 94, _ => good94
  | 95, _ => good95
  | 96, _ => good96
  | 97, _ => good97
  | 98, _ => good98
  | 99, _ => good99
  | 100, _ => good100
  | 101, _ => good101
  | 102, _ => good102
  | 103, _ => good103
  | 104, _ => good104
  | 105, _ => good105
  | 106, _ => good106
  | 107, _ => good107
  | 108, _ => good108
  | 109, _ => good109
  | 110, _ => good110
  | 111, _ => good111
  | 112, _ => good112
  | 113, _ => good113
  | 114, _ => good114
  | 115, _ => good115
  | 116, _ => good116
  | 117, _ => good117
  | 118, _ => good118
  | 119, _ => good119
  | 120, _ => good120
  | 121, _ => good121
  | 122, _ => good122
  | 123, _ => good123
  | 124, _ => good124
  | 125, _ => good125
  | 126, _ => good126
  | _ + 127, h => by omega

private theorem checked {i : Nat} (hi : live i) : check i = true := by
  obtain ⟨_,h⟩ := hi
  unfold top at h
  have group := verified (i/128) (by omega)
  have point := List.all_eq_true.mp group (i%128) (List.mem_range.mpr (by omega))
  simpa only [show 128*(i/128)+i%128 = i by omega] using point

private theorem tests {i : Nat} (hi : live i) (x : Bool) : test i x = true := by
  have h := checked hi
  simp only [check,ite_eq_left hi,Bool.and_eq_true] at h
  cases x
  · exact h.1.2
  · exact h.2

private theorem depth_lt {i : Nat} (hi : live i) : depth i < 28 := by
  have h := checked hi
  simp only [check,ite_eq_left hi,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1

private theorem tag {i : Nat} (hi : live i) (x : Bool) : inRange (depth i) (ext i x) := by
  have h := tests hi x
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1

private theorem inherit_label {i : Nat} (hi : live i) (x : Bool) (hu : live (ext i x)) :
    depth (ext i x) = depth i + 1 ∧ a (ext i x) = b i ∧ b (ext i x) = x := by
  have h := tests hi x
  simp only [test,ite_eq_left hu,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.2.1.1,h.1.2.1.2,h.1.2.2⟩

private theorem lift_step {i j : Nat} (hi : live i) (hj : live j) (x y : Bool)
    (e : step i (bne (a i) (b i || x)) = j) (hy : x = true → y = !b i) :
    transition (ext i x) y (ext j y) = true := by
  have h := tests hi x
  simp only [test,e,ite_eq_left hj,Bool.and_eq_true] at h
  cases x with
  | false =>
    cases y
    · exact h.2.1
    · exact h.2.2
  | true =>
    rw [hy rfl]
    cases he : b i
    · simpa only [he,Bool.not_false,Bool.and_false,Bool.false_or] using h.2.2
    · simpa only [he,Bool.not_true,Bool.and_false,Bool.false_or] using h.2.1

end Thirty.EqualityGraph

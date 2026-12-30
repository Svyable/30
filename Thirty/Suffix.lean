module
public import Thirty.Cone

/-! At each offset from the end, compare the terminal bit with all proposed
lags simultaneously. A single OR folds the witnesses. The first unique
suffix gives the exact optimum, even when distinct copies overlap. -/

@[expose] public section
namespace Thirty
open Ruliology.CellularAutomata.Rule30Prize

def Fits (N T P : Nat) : Prop :=
  0 < P ∧ ∀ t, T ≤ t → t+P < N → center (t+P) = center t

def conflicts (s w : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => conflicts s w j ||| ((s >>> j) ^^^ (if s.testBit j then 2^(w+1)-1 else 0))

theorem no_conflict {s w p : Nat} (hp : p ≤ w) (d : Nat) :
    (conflicts s w d).testBit p = false ↔
      ∀ j, j < d → s.testBit j = s.testBit (j+p) := by
  induction d with
  | zero => simp [conflicts]
  | succ d ih =>
    rw [conflicts, Nat.testBit_or, Bool.or_eq_false_iff, ih, Nat.testBit_xor, Nat.testBit_shiftRight]
    have hb : (if s.testBit d then 2^(w+1)-1 else 0 : Nat).testBit p = s.testBit d := by
      cases h : s.testBit d <;> simp [Nat.testBit_two_pow_sub_one, show p < w+1 by omega]
    have xr : ∀ u v : Bool, (u ^^ v) = false ↔ u = v := by decide
    rw [hb, xr]
    constructor
    · rintro ⟨ha,hd⟩ j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hlt
      · exact hd.symm
      · exact ha j hlt
    · intro h
      exact ⟨fun j hj => h j (by omega), (h d (by omega)).symm⟩

theorem fits_iff {s N a x T P} (h : Prefix s N N a x) (hp : 0 < P) (hl : T+P ≤ N) :
    Fits N T P ↔ (conflicts s (T+P) (N-(T+P))).testBit P = false := by
  rw [no_conflict (by omega)]
  constructor
  · intro per j hj
    have eq := per.2 (N-1-(j+P)) (by omega) (by omega)
    rw [← h.2 _ (by omega), ← h.2 _ (by omega),
        show N-1-(N-1-(j+P)+P) = j by omega,
        show N-1-(N-1-(j+P)) = j+P by omega] at eq
    exact eq
  · intro hc
    refine ⟨hp, fun t ht he => ?_⟩
    rw [← h.2 _ he, ← h.2 t (by omega), hc _ (by omega),
      show N-1-(t+P)+P = N-1-t by omega]

/-- No valid transient and period can sum to w or less, even on the prefix. -/
theorem lower {s N a x w} (h : Prefix s N N a x) (hw : w ≤ N)
    (hc : slice (conflicts s w (N-w)) 1 w = 2^w-1)
    {T P} (per : Fits N T P) : w < T+P := by
  apply Classical.byContradiction
  intro bad
  have hp := per.1
  have few : Fits N (w-P) P := ⟨hp, fun t ht => per.2 t (by omega)⟩
  have miss := (fits_iff h hp (show w-P+P ≤ N by omega)).mp few
  rw [show w-P+P = w by omega] at miss
  have hb := congrArg (fun z : Nat => z.testBit (P-1)) hc
  dsimp only [slice] at hb
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      decide_eq_true (show P-1 < w by omega), Bool.true_and, show 1+(P-1)=P by omega, miss] at hb
  contradiction

end Thirty

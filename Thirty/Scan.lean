module

public import Ruliology.CellularAutomata.Rule30Prize

/-! A two-direction sweep of the intersection of the seed cone and the observation cone.
The centre is at bit a. Only the bottom 2a + 1 bits need to survive a checkpoint.
The accumulator reads newest time first, at bit zero. -/

@[expose] public section
namespace Thirty

def tick (grow : Bool) (x : Nat) : Nat :=
  if grow then (x <<< 2) ^^^ (x ||| (x <<< 1))
  else x ^^^ ((x ||| (x >>> 1)) >>> 1)

def radius (grow : Bool) (a n : Nat) : Nat := if grow then a + n else a - n

def pushBit (a x b : Nat) : Nat := (b <<< 1) ||| ((x >>> a) &&& 1)

/-- Following the kit's Rule30Window, the always-true guards force kernel evaluation.
The generator supplies candidate endpoints only. -/
def scan (grow : Bool) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, a, x, b => (x % (2 ^ (2 * a + 1)), b)
  | n+1, a, x, b =>
    if (Nat.ble 0 (tick grow x) && Nat.ble 0 (pushBit a x b)) = true then
      scan grow n (radius grow a 1) (tick grow x) (pushBit a x b)
    else (0, 0)

def slice (s shift len : Nat) := (s >>> shift) % (2 ^ len)

end Thirty

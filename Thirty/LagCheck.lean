module
public import Thirty.Radix
public import Thirty.Stitch

/-! The exact extreme values of all 589823 *positive*-lag aperiodic
autocorrelations of the first 589824 single-seed signs. -/
@[expose] public section
namespace Thirty.Spectrum
open Radix Checkpoints

set_option maxHeartbeats 0 in
theorem checked :
    flag 589823 (value 16 19 traceBits) 3112 = 0 ∧
    flag 589823 (-(value 16 19 traceBits)) 3365 = 0 ∧
    (flag 589823 (value 16 19 traceBits) 3111).testBit (22*(589823-7766)+21) = true ∧
    (flag 589823 (-(value 16 19 traceBits)) 3364).testBit (22*(589823-105545)+21) = true := by
  decide +kernel

end Thirty.Spectrum

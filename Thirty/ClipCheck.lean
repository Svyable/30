module
public import Thirty.Clip
public import Thirty.Checkpoints

@[expose] public section
namespace Thirty.Clip
open Radix Checkpoints

set_option maxHeartbeats 0 in
theorem measured : total 294912 (value 16 19 traceBits) = 121498616 := by
  decide +kernel

end Thirty.Clip

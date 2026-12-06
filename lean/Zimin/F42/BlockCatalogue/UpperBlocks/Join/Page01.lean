import Zimin.F42.BlockCatalogue.UpperBlocks.B0127_0144.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0144_0157.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0157_0170.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0170_0191.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0191_0204.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0204_0228.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0228_0240.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0240_0254.Complete

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page01
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

theorem complete : RangePair 127 254 :=
  (joinPair (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0127_0144.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0144_0157.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0157_0170.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0170_0191.complete)) (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0191_0204.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0204_0228.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0228_0240.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0240_0254.complete)))

end Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page01

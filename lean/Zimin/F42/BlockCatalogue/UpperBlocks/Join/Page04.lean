import Zimin.F42.BlockCatalogue.UpperBlocks.B0548_0568.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0568_0588.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0588_0609.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0609_0630.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0630_0649.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0649_0671.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0671_0688.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0688_0702.Complete

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page04
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

theorem complete : RangePair 548 702 :=
  (joinPair (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0548_0568.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0568_0588.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0588_0609.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0609_0630.complete)) (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0630_0649.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0649_0671.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0671_0688.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0688_0702.complete)))

end Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page04

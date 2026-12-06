import Zimin.F42.BlockCatalogue.UpperBlocks.B0391_0407.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0407_0426.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0426_0444.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0444_0465.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0465_0487.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0487_0506.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0506_0526.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0526_0548.Complete

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page03
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

theorem complete : RangePair 391 548 :=
  (joinPair (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0391_0407.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0407_0426.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0426_0444.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0444_0465.complete)) (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0465_0487.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0487_0506.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0506_0526.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0526_0548.complete)))

end Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page03

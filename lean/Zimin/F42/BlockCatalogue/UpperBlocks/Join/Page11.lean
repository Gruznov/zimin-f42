import Zimin.F42.BlockCatalogue.UpperBlocks.B1707_1725.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1725_1744.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1744_1751.Complete

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page11
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

theorem complete : RangePair 1707 1751 :=
  (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B1707_1725.complete (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B1725_1744.complete Zimin.F42.BlockCatalogue.UpperBlocks.B1744_1751.complete))

end Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page11

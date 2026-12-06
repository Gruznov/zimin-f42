import Zimin.F42.BlockCatalogue.UpperBlocks.B1536_1553.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1553_1570.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1570_1591.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1591_1611.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1611_1636.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1636_1668.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1668_1688.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1688_1707.Complete

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page10
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

theorem complete : RangePair 1536 1707 :=
  (joinPair (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B1536_1553.complete Zimin.F42.BlockCatalogue.UpperBlocks.B1553_1570.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B1570_1591.complete Zimin.F42.BlockCatalogue.UpperBlocks.B1591_1611.complete)) (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B1611_1636.complete Zimin.F42.BlockCatalogue.UpperBlocks.B1636_1668.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B1668_1688.complete Zimin.F42.BlockCatalogue.UpperBlocks.B1688_1707.complete)))

end Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page10

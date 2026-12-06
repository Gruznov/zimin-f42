import Zimin.F42.BlockCatalogue.UpperBlocks.B1363_1384.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1384_1416.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1416_1441.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1441_1461.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1461_1480.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1480_1498.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1498_1517.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1517_1536.Complete

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page09
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

theorem complete : RangePair 1363 1536 :=
  (joinPair (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B1363_1384.complete Zimin.F42.BlockCatalogue.UpperBlocks.B1384_1416.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B1416_1441.complete Zimin.F42.BlockCatalogue.UpperBlocks.B1441_1461.complete)) (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B1461_1480.complete Zimin.F42.BlockCatalogue.UpperBlocks.B1480_1498.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B1498_1517.complete Zimin.F42.BlockCatalogue.UpperBlocks.B1517_1536.complete)))

end Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page09

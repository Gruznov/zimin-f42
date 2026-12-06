import Zimin.F42.BlockCatalogue.UpperBlocks.B0000_0016.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0016_0038.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0038_0052.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0052_0065.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0065_0085.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0085_0098.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0098_0111.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0111_0127.Complete

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page00
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

theorem complete : RangePair 0 127 :=
  (joinPair (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0000_0016.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0016_0038.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0038_0052.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0052_0065.complete)) (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0065_0085.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0085_0098.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0098_0111.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0111_0127.complete)))

end Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page00

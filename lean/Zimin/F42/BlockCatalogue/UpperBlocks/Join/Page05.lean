import Zimin.F42.BlockCatalogue.UpperBlocks.B0702_0723.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0723_0755.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0755_0780.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0780_0800.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0800_0819.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0819_0838.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0838_0856.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0856_0874.Complete

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page05
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

theorem complete : RangePair 702 874 :=
  (joinPair (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0702_0723.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0723_0755.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0755_0780.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0780_0800.complete)) (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0800_0819.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0819_0838.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0838_0856.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0856_0874.complete)))

end Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page05

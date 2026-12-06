import Zimin.F42.BlockCatalogue.UpperBlocks.B0874_0892.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0892_0910.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0910_0931.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0931_0951.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0951_0977.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0977_1009.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1009_1028.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1028_1047.Complete

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page06
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

theorem complete : RangePair 874 1047 :=
  (joinPair (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0874_0892.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0892_0910.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0910_0931.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0931_0951.complete)) (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0951_0977.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0977_1009.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B1009_1028.complete Zimin.F42.BlockCatalogue.UpperBlocks.B1028_1047.complete)))

end Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page06

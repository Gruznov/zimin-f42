import Zimin.F42.BlockCatalogue.UpperBlocks.B1047_1066.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1066_1084.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1084_1103.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1103_1123.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1123_1144.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1144_1165.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1165_1186.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1186_1207.Complete

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page07
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

theorem complete : RangePair 1047 1207 :=
  (joinPair (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B1047_1066.complete Zimin.F42.BlockCatalogue.UpperBlocks.B1066_1084.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B1084_1103.complete Zimin.F42.BlockCatalogue.UpperBlocks.B1103_1123.complete)) (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B1123_1144.complete Zimin.F42.BlockCatalogue.UpperBlocks.B1144_1165.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B1165_1186.complete Zimin.F42.BlockCatalogue.UpperBlocks.B1186_1207.complete)))

end Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page07

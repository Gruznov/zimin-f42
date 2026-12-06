import Zimin.F42.BlockCatalogue.UpperBlocks.B1207_1228.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1228_1249.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1249_1270.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1270_1291.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1291_1312.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1312_1333.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1333_1349.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B1349_1363.Complete

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page08
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

theorem complete : RangePair 1207 1363 :=
  (joinPair (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B1207_1228.complete Zimin.F42.BlockCatalogue.UpperBlocks.B1228_1249.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B1249_1270.complete Zimin.F42.BlockCatalogue.UpperBlocks.B1270_1291.complete)) (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B1291_1312.complete Zimin.F42.BlockCatalogue.UpperBlocks.B1312_1333.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B1333_1349.complete Zimin.F42.BlockCatalogue.UpperBlocks.B1349_1363.complete)))

end Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page08

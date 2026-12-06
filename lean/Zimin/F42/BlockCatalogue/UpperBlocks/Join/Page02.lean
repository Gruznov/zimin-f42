import Zimin.F42.BlockCatalogue.UpperBlocks.B0254_0271.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0271_0287.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0287_0307.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0307_0323.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0323_0339.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0339_0357.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0357_0373.Complete
import Zimin.F42.BlockCatalogue.UpperBlocks.B0373_0391.Complete

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page02
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

theorem complete : RangePair 254 391 :=
  (joinPair (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0254_0271.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0271_0287.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0287_0307.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0307_0323.complete)) (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0323_0339.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0339_0357.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.B0357_0373.complete Zimin.F42.BlockCatalogue.UpperBlocks.B0373_0391.complete)))

end Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page02

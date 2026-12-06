import Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page04
import Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page05
import Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page06
import Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page07

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.Join.Tier01
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

theorem complete : RangePair 548 1207 :=
  (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page04.complete Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page05.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page06.complete Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page07.complete))

end Zimin.F42.BlockCatalogue.UpperBlocks.Join.Tier01

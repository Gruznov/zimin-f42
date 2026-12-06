import Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page08
import Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page09
import Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page10
import Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page11

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.Join.Tier02
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

theorem complete : RangePair 1207 1751 :=
  (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page08.complete Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page09.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page10.complete Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page11.complete))

end Zimin.F42.BlockCatalogue.UpperBlocks.Join.Tier02

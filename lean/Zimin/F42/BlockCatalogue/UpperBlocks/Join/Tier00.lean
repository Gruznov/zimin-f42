import Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page00
import Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page01
import Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page02
import Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.Join.Tier00
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

theorem complete : RangePair 0 548 :=
  (joinPair (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page00.complete Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page01.complete) (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page02.complete Zimin.F42.BlockCatalogue.UpperBlocks.Join.Page03.complete))

end Zimin.F42.BlockCatalogue.UpperBlocks.Join.Tier00

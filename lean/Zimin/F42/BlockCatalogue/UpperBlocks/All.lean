import Zimin.F42.BlockCatalogue.UpperBlocks.Join.Tier00
import Zimin.F42.BlockCatalogue.UpperBlocks.Join.Tier01
import Zimin.F42.BlockCatalogue.UpperBlocks.Join.Tier02

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

theorem verified_half : RangePair 0 1751 :=
  (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.Join.Tier00.complete (joinPair Zimin.F42.BlockCatalogue.UpperBlocks.Join.Tier01.complete Zimin.F42.BlockCatalogue.UpperBlocks.Join.Tier02.complete))

theorem concrete_coverage {x : Zimin.Words.Word} {W : List BlockWalks.Step}
    (hw : BlockWalks.IsBlockWalk (κN dict) x W) :
    ∃ r ∈ blockRows, RowKey dict r (BlockWalks.key x W) ∧ (BlockWalks.advance W : ℤ) ≤ r.weight :=
  covers_of_half verified_half hw

end Zimin.F42.BlockCatalogue.UpperBlocks

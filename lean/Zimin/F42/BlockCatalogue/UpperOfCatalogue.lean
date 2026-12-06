import Zimin.F42.BlockCatalogue.CoverTransfer
import Zimin.F42.BlockCatalogue.CapacityBounds
import Zimin.F42.BlockCatalogue.ConcreteUpper

/-!
The coverage of the block walks by the rows of the catalogue (`CoversBlocks`) suffices for the upper bound: every
binary word without an instance of Z₄ has length at most 18614.
-/
namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42

/-- Every binary word without an instance of Z₄ has length at most 18614, from the coverage of the catalogue alone:
the capacities (`cap_bound`) and the bound 18614 on the valid paths of the weighted graph (`weightedGraph_upper`) are
supplied here.
-/
theorem length_le_18614_of_catalogue (hC : CoversBlocks (κN dict)) :
    ∀ w : Word, Free 4 w → w.length ≤ 18614 := by
  intro w hw
  have h := length_le_of_cover hC cap_bound (V := 18614) weightedGraph_upper w hw
  omega

/-- The same bound in the definition by non-erasing morphisms (`UpperGoal`). -/
theorem upperGoal_of_catalogue (hC : CoversBlocks (κN dict)) : UpperGoal := by
  intro w hw
  apply length_le_18614_of_catalogue hC w
  simpa only [Free, Contains, MorphicFree, instance_iff_morphic 3] using hw

end Zimin.F42.BlockCatalogue

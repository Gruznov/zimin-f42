import Zimin.F42.BlockCatalogue.UpperOfCatalogue
import Zimin.F42.BlockCatalogue.UpperBlocks.All

/-!
The catalogue covers every block walk (`catalogue_covers`); with it, every binary word without an instance of Z₄
has length at most 18614 (`z4_free_length_le`; `morphic_upper_goal` in the definition by morphisms).
-/
namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42

theorem catalogue_covers : CoversBlocks (κN dict) :=
  UpperBlocks.concrete_coverage

theorem z4_free_length_le : ∀ w : Word, Free 4 w → w.length ≤ 18614 :=
  length_le_18614_of_catalogue catalogue_covers

theorem morphic_upper_goal : UpperGoal :=
  upperGoal_of_catalogue catalogue_covers

end Zimin.F42.BlockCatalogue

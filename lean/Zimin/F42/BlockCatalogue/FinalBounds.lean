import Zimin.F42.BlockCatalogue.ThresholdOfCatalogue
import Zimin.F42.BlockCatalogue.UpperBound

/-!
The two final statements: the greatest length of a binary word without an instance of Z₄ is 18614, and 18615 is
the first length at which Z₄ is unavoidable.
-/
namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42

theorem longest_avoiding_binary_word :
    (∃ w : Word, w.length = 18614 ∧ MorphicFree 4 w) ∧
    (∀ w : Word, MorphicFree 4 w → w.length ≤ 18614) :=
  ⟨Lower.lowerGoal, morphic_upper_goal⟩

theorem first_unavoidable_binary_length : Lower.LeastUnavoidable 4 18615 :=
  exact_threshold_of_catalogue catalogue_covers

end Zimin.F42.BlockCatalogue

import Zimin.F42.BlockCatalogue.FinalBounds

/-!
# f(4, 2) = 18615

The definitions are in `Zimin/Words.lean`:

* a binary word is a `List Bool` (`Word`);
* `zimin n` is the Zimin pattern `Zₙ` over the variables `0, …, n - 1`: `Z₀` is empty and `Zₙ₊₁ = Zₙ n Zₙ`;
* `MorphicInstance n v`: `v` is the image of `Zₙ` under a substitution of nonempty words for the variables
  (distinct variables may have equal images);
* `Factor v w`: `v` occurs contiguously in `w`;
* `MorphicFree n w`: no factor of `w` is a morphic instance of `Zₙ` (`w` avoids `Zₙ`).

The two theorems below are the result. There is a binary word of length 18614 that avoids `Z₄`, and no longer binary
word does. Hence every binary word of length 18615 contains `Z₄`, and 18615 is the least such length: `f(4, 2) = 18615`.
-/

namespace Zimin
open Words

/-- There is a binary word of length 18614 avoiding `Z₄`, and every binary word avoiding `Z₄` has length at most
18614. -/
theorem longest_Z4_free_binary_word :
    (∃ w : Word, w.length = 18614 ∧ MorphicFree 4 w) ∧
      (∀ w : Word, MorphicFree 4 w → w.length ≤ 18614) :=
  F42.BlockCatalogue.longest_avoiding_binary_word

/-- `f(4, 2) = 18615`: every binary word of length 18615 has a factor that is a morphic instance of `Z₄`, and 18615 is
the least length with this property. -/
theorem f_4_2 :
    (∀ w : Word, w.length = 18615 → ∃ v, MorphicInstance 4 v ∧ Factor v w) ∧
      ∀ m : ℕ, (∀ w : Word, w.length = m → ∃ v, MorphicInstance 4 v ∧ Factor v w) → 18615 ≤ m :=
  F42.BlockCatalogue.first_unavoidable_binary_length

end Zimin

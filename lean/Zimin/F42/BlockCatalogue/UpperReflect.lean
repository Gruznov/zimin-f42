import Zimin.F42.BlockCatalogue.UpperCover
import Zimin.F42.BlockCatalogue.UpperMirror

/-! Reuse coverage of a search when the concrete tables match it after a change of rank.
The two inputs share the same positive kernel computation under different numberings. -/
namespace Zimin.F42.BlockCatalogue.FastCover
open Words Zimin.F42 Zimin.F42.BlockWalks Zimin.F42.LabelGraph

theorem checkAhead_covers_mirror (N : Numbering) (A : List ℕ) (global rt : ℕ → List (ℕ × List NTri))
    (κ : Word → ℕ) (kt len : ℕ → ℕ) (hR : RetCompleteOn N (List.range 3502) global)
    (hrt : ∀ i ∈ A, (global (flipRank i)).map flipReturn = rt i)
    (hk : ∀ i ∈ A, κ (N.lab (flipRank i)) = kt i)
    (hl : ∀ i ∈ A, (N.lab (flipRank i)).length = len i)
    (rows actual : List Row) (hm : ∀ r ∈ rows, ∃ q ∈ actual, MirrorRow r q) (t fuel : ℕ)
    (ht : t < 3502) (hc : checkAhead A rt kt len t rows fuel = true)
    {W : List Step} (h : IsBlockWalk κ (N.lab (flipRank t)) W) :
    ∃ q ∈ actual, RowKey N q (key (N.lab (flipRank t)) W) ∧ (advance W : ℤ) ≤ q.weight := by
  obtain ⟨r, hr, hkey, hw⟩ := checkAhead_covers (mirrorN N) A rt κ kt len
    (mirror_returns N A global rt hR hrt) hk hl rows t fuel ht hc h
  obtain ⟨q, hq, hmirror⟩ := hm r hr
  exact ⟨q, hq, mirror_rowKey N hmirror hkey, Int.le_trans hw hmirror.weight⟩

end Zimin.F42.BlockCatalogue.FastCover

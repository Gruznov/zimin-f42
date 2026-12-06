import Zimin.F42.BlockCatalogue.CapacityCert
import Zimin.F42.LabelDictionary.Dict

/-! A candidate of size 2, 4, or 8 for each word; the checker also verifies
an upper bound, so the choice itself is outside the trusted base. -/

namespace Zimin.F42.BlockCatalogue.CapacityCert
open Words Zimin.F42.BlockWalks Zimin.F42.LabelDictionary

def witness : Word → List ℕ
  | [false, false, false, false, false, false, false] => [0, 1, 2, 3, 4, 5, 6, 7]
  | [false, true, false, false, true, false, false, true, false] => [0, 3, 6, 9]
  | [false, true, false, true, false, true, false] => [0, 2, 4, 6]
  | [false, true, true, false, false, true, true, false, false, true, true, false] => [0, 4, 8, 12]
  | [false, true, true, false, true, true, false, true, true, false] => [0, 3, 6, 9]
  | [true, false, false, true, false, false, true, false, false, true] => [0, 3, 6, 9]
  | [true, false, false, true, true, false, false, true, true, false, false, true] => [0, 4, 8, 12]
  | [true, false, true, false, true, false, true] => [0, 2, 4, 6]
  | [true, false, true, true, false, true, true, false, true] => [0, 3, 6, 9]
  | [true, true, true, true, true, true, true] => [0, 1, 2, 3, 4, 5, 6, 7]
  | z => [0, z.length]

def good (z : Word) : Bool := check z.length (distances z) (witness z)

/-- Check each marked node, carrying its word down the two branches. -/
def treeCheck (p : Word) : Trie → Bool
  | .empty => true
  | .node s l r => (!s || good p) && (treeCheck (p ++ [false]) l && treeCheck (p ++ [true]) r)

theorem treeCheck_node {p : Word} {l r : Trie} (hl : treeCheck (p ++ [false]) l = true)
    (hr : treeCheck (p ++ [true]) r = true) : treeCheck p (.node false l r) = true := by
  simp [treeCheck, hl, hr]

theorem treeCheck_sound {t : Trie} {p : Word} (hc : treeCheck p t = true) (z : Word)
    (hz : z ∈ t.words) : good (p ++ z) = true := by
  induction t generalizing p z with
  | empty => exact absurd hz List.not_mem_nil
  | node s l r il ir =>
    simp only [treeCheck, Bool.and_eq_true] at hc
    simp only [Trie.words, List.mem_append, List.mem_map] at hz
    rcases hz with hz | ⟨u, hu, he⟩ | ⟨u, hu, he⟩
    · have hnil := Trie.mem_stopList hz
      cases s with
      | false => exact absurd hz List.not_mem_nil
      | true => simpa [hnil] using hc.1
    · subst z
      simpa using il hc.2.1 u hu
    · subst z
      simpa using ir hc.2.2 u hu

end Zimin.F42.BlockCatalogue.CapacityCert

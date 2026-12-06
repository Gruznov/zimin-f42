import Zimin.F42.LabelTables.TripleCover.Checks

namespace Zimin.F42.LabelTables.TripleCover.ZeroParents
open Words Z3Full

/-- Restrict the cut coverage implication to actual parents beginning with zero. -/
def CoversZero (t : RTrie) (table : TTree) (pairs : List (Word × Word)) : Prop :=
  ∀ L z, (L, z) ∈ pairs → L.dropLast.head? = some false →
    ∀ dest, RTrie.find t z = some dest →
      ∀ src ∈ RTrie.collect t L.dropLast, (src.1, dest.1, L.length - z.length + 1) ∈ table.cont

theorem of_full {t : RTrie} {table : TTree} {pairs : List (Word × Word)}
    (h : Covers t table pairs) : CoversZero t table pairs := by
  intro L z hmem _
  exact h L z hmem

theorem append {t : RTrie} {table : TTree} {xs ys : List (Word × Word)}
    (hx : CoversZero t table xs) (hy : CoversZero t table ys) : CoversZero t table (xs ++ ys) := by
  intro L z h
  rcases List.mem_append.mp h with h | h
  · exact hx L z h
  · exact hy L z h

/-- A zero parent checks both original cut branches with the original membership test.
Other parents have no obligation. The test consults the actual word, without a hint. -/
def zeroRowOK {q : ℕ} (t : RTrie) (table : TTree) (d : ℕ → Branch q × Branch q) (k : ℕ) : Bool :=
  if (wordAt3 k).head? = some false then
    rowOK t (wordAt3 k) (lenOf3 k) (d k) (fun _ => tmem table)
  else true

private def zeroDesc {q : ℕ} (d : ℕ → Branch q × Branch q) (k : ℕ) : Branch q × Branch q :=
  if (wordAt3 k).head? = some false then d k else (.missing, .missing)

theorem checked_zero_piece {q : ℕ} {t : RTrie} {table : TTree} {d : ℕ → Branch q × Branch q}
    {s n : ℕ} (hlen : AccurateLengths) (bound : s + n ≤ 77381)
    (ok : (List.range' s n).all (zeroRowOK t table d) = true) :
    CoversZero t table (LabelDictionary.entriesOf wordAt3 d s n) := by
  have masked : Covers t table (LabelDictionary.entriesOf wordAt3 (zeroDesc d) s n) := by
    apply checked_piece (d := zeroDesc d) (s := s) (n := n) hlen bound
      (fun _ _ x => tmem table x) (fun _ _ _ h => tmem_sound h)
    apply List.all_eq_true.mpr
    intro k hk
    by_cases hz : (wordAt3 k).head? = some false
    · simpa only [zeroDesc, zeroRowOK, if_pos hz] using List.all_eq_true.mp ok k hk
    · simp [zeroDesc, hz, rowOK, branchOK]
  intro L z hp hzero
  obtain ⟨k, b, hlo, hhi, hslot⟩ := LabelDictionary.mem_entriesOf.mp hp
  have word_eq := (LabelDictionary.branchCut_mem hslot).2
  have hz : (wordAt3 k).head? = some false := by
    simpa only [word_eq, List.dropLast_concat] using hzero
  have included : (L, z) ∈ LabelDictionary.entriesOf wordAt3 (zeroDesc d) s n := by
    apply LabelDictionary.mem_entriesOf.mpr
    refine ⟨k, b, hlo, hhi, ?_⟩
    simpa only [zeroDesc, if_pos hz] using hslot
  exact masked L z included

end Zimin.F42.LabelTables.TripleCover.ZeroParents

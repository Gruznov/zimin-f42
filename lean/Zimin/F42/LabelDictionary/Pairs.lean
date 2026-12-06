import Zimin.F42.LabelDictionary.Count
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.G.Below
import Zimin.F42.LabelDictionary.G.SegB13_0
import Zimin.F42.LabelDictionary.G.SegB14_0
import Zimin.F42.LabelDictionary.G.SegB15_0
import Zimin.F42.LabelDictionary.G.SegB15_1
import Zimin.F42.LabelDictionary.G.SegB16_0
import Zimin.F42.LabelDictionary.G.SegB16_1
import Zimin.F42.LabelDictionary.G.SegB17_0
import Zimin.F42.LabelDictionary.G.SegB17_1
import Zimin.F42.LabelDictionary.G.SegB17_2
import Zimin.F42.LabelDictionary.G.SegB18_0
import Zimin.F42.LabelDictionary.G.SegB18_1
import Zimin.F42.LabelDictionary.G.SegB18_2
import Zimin.F42.LabelDictionary.G.SegB19_0
import Zimin.F42.LabelDictionary.G.SegB19_1
import Zimin.F42.LabelDictionary.G.SegB19_2
import Zimin.F42.LabelDictionary.G.SegB20_0
import Zimin.F42.LabelDictionary.G.SegB20_1
import Zimin.F42.LabelDictionary.G.SegB20_2
import Zimin.F42.LabelDictionary.G.SegB21_0
import Zimin.F42.LabelDictionary.G.SegB21_1
import Zimin.F42.LabelDictionary.G.SegB21_2
import Zimin.F42.LabelDictionary.G.SegB21_3
import Zimin.F42.LabelDictionary.G.SegB21_4
import Zimin.F42.LabelDictionary.G.SegB21_5
import Zimin.F42.LabelDictionary.G.SegB22_0
import Zimin.F42.LabelDictionary.G.SegB22_1
import Zimin.F42.LabelDictionary.G.SegB22_2
import Zimin.F42.LabelDictionary.G.SegB22_3
import Zimin.F42.LabelDictionary.G.SegB22_4
import Zimin.F42.LabelDictionary.G.SegB23_0
import Zimin.F42.LabelDictionary.G.SegB23_1
import Zimin.F42.LabelDictionary.G.SegB23_2
import Zimin.F42.LabelDictionary.G.SegB23_3
import Zimin.F42.LabelDictionary.G.SegB24_0
import Zimin.F42.LabelDictionary.G.SegB24_1
import Zimin.F42.LabelDictionary.G.SegB24_2
import Zimin.F42.LabelDictionary.G.SegB25_0
import Zimin.F42.LabelDictionary.G.SegB25_1
import Zimin.F42.LabelDictionary.G.SegB25_2
import Zimin.F42.LabelDictionary.G.SegB25_3
import Zimin.F42.LabelDictionary.G.SegB26_0
import Zimin.F42.LabelDictionary.G.SegB26_1
import Zimin.F42.LabelDictionary.G.SegB27_0
import Zimin.F42.LabelDictionary.G.SegB28_0
import Zimin.F42.LabelDictionary.G.Term

/-!
# Boundary and dictionary — Pairs: the exact boundary pairs

`boundaryEntries` — the pairs (boundary word, shortest instance suffix) of the cut descriptors of all IDs, in the order
of ID and letter: the `segEntries` of the 46 groups. `all_bsem` glues their `bsem` over [0, 77381) with
`FullTree.free_all`; exactness, absence of repetitions and the count follow by the general lemmas of `Lemmas` with
`Count`; uniqueness of the label by `label_unique` (in `Assembly`); `boundary_cut_mem` — the check (C) of all pairs.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary
open Words Z3Full Z3Tree.SemFull

/-- The boundary pairs in the order of ID and letter. -/
def boundaryEntries : List (Word × Word) :=
  G.Below.segEntries ++ (G.SegB13_0.segEntries ++ (G.SegB14_0.segEntries ++ (G.SegB15_0.segEntries ++ (G.SegB15_1.segEntries ++ (G.SegB16_0.segEntries ++ (G.SegB16_1.segEntries ++ (G.SegB17_0.segEntries ++ (G.SegB17_1.segEntries ++ (G.SegB17_2.segEntries ++ (G.SegB18_0.segEntries ++ (G.SegB18_1.segEntries ++ (G.SegB18_2.segEntries ++ (G.SegB19_0.segEntries ++ (G.SegB19_1.segEntries ++ (G.SegB19_2.segEntries ++ (G.SegB20_0.segEntries ++ (G.SegB20_1.segEntries ++ (G.SegB20_2.segEntries ++ (G.SegB21_0.segEntries ++ (G.SegB21_1.segEntries ++ (G.SegB21_2.segEntries ++ (G.SegB21_3.segEntries ++ (G.SegB21_4.segEntries ++ (G.SegB21_5.segEntries ++ (G.SegB22_0.segEntries ++ (G.SegB22_1.segEntries ++ (G.SegB22_2.segEntries ++ (G.SegB22_3.segEntries ++ (G.SegB22_4.segEntries ++ (G.SegB23_0.segEntries ++ (G.SegB23_1.segEntries ++ (G.SegB23_2.segEntries ++ (G.SegB23_3.segEntries ++ (G.SegB24_0.segEntries ++ (G.SegB24_1.segEntries ++ (G.SegB24_2.segEntries ++ (G.SegB25_0.segEntries ++ (G.SegB25_1.segEntries ++ (G.SegB25_2.segEntries ++ (G.SegB25_3.segEntries ++ (G.SegB26_0.segEntries ++ (G.SegB26_1.segEntries ++ (G.SegB27_0.segEntries ++ (G.SegB28_0.segEntries ++ (G.Term.segEntries)))))))))))))))))))))))))))))))))))))))))))))
def boundaryWords : List Word := boundaryEntries.map Prod.fst

theorem all_bsem : BSem wordAt3 Dict.dict 0 77381 boundaryEntries :=
  bsem_append (by omega) (by omega) (G.Below.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB13_0.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB14_0.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB15_0.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB15_1.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB16_0.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB16_1.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB17_0.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB17_1.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB17_2.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB18_0.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB18_1.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB18_2.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB19_0.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB19_1.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB19_2.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB20_0.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB20_1.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB20_2.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB21_0.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB21_1.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB21_2.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB21_3.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB21_4.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB21_5.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB22_0.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB22_1.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB22_2.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB22_3.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB22_4.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB23_0.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB23_1.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB23_2.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB23_3.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB24_0.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB24_1.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB24_2.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB25_0.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB25_1.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB25_2.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB25_3.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB26_0.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB26_1.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB27_0.bsem Z3Tree.FullTree.free_all)
    (bsem_append (by omega) (by omega) (G.SegB28_0.bsem Z3Tree.FullTree.free_all)
    (G.Term.bsem Z3Tree.FullTree.free_all)))))))))))))))))))))))))))))))))))))))))))))

/-- The listed pairs are exactly the pairs of a boundary word and its shortest instance suffix. -/
theorem boundary_pairs : ∀ L z : Word, (L, z) ∈ boundaryEntries ↔ Boundary3 L ∧ ShortestSuffix3 L z :=
  psem_exact wordAt3 77381 wordsFull rfl Count.free_iff boundaryEntries all_bsem.1

/-- The listed words are exactly the boundary words. -/
theorem boundary_words : ∀ L : Word, L ∈ boundaryWords ↔ Boundary3 L :=
  psem_words wordAt3 77381 wordsFull rfl Count.free_iff boundaryEntries all_bsem.1

/-- No boundary word is listed twice. -/
theorem boundaryWords_nodup : boundaryWords.Nodup :=
  psem_nodup wordAt3 77381 Z3Tree.CountFull.wordsFull_nodup boundaryEntries all_bsem.1

/-- The number of boundary pairs, by counting (no computation over the pairs). -/
theorem boundaryEntries_length : boundaryEntries.length = 77382 :=
  psem_length wordAt3 77381 wordsFull rfl Z3Tree.CountFull.wordsFull_nodup Count.free_iff Count.prefix_closed
    Count.one_empty boundaryEntries all_bsem.1

/-- Every boundary word has exactly one shortest instance suffix. -/
theorem boundary_label_unique : ∀ L : Word, Boundary3 L → ∃! z, ShortestSuffix3 L z :=
  fun _ hL => label_unique hL

/-- The check (C) of all pairs: the shortest suffix of every boundary pair lies in the dictionary. -/
theorem boundary_cut_mem : ∀ L z : Word, (L, z) ∈ boundaryEntries → z ∈ Dict.labels :=
  fun L z hp => all_bsem.2 L z hp
end Zimin.F42.LabelDictionary

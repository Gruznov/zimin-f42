import Zimin.F42.LabelDictionary.S.S00
import Zimin.F42.LabelDictionary.S.S01
import Zimin.F42.LabelDictionary.S.S02
import Zimin.F42.LabelDictionary.S.S03
import Zimin.F42.LabelDictionary.S.S04
import Zimin.F42.LabelDictionary.S.S05
import Zimin.F42.LabelDictionary.S.S06
import Zimin.F42.LabelDictionary.S.S07
import Zimin.F42.LabelDictionary.S.S08
import Zimin.F42.LabelDictionary.S.S09
import Zimin.F42.LabelDictionary.S.S10
import Zimin.F42.LabelDictionary.S.S11
import Zimin.F42.LabelDictionary.S.S12
import Zimin.F42.LabelDictionary.S.S13
import Zimin.F42.LabelDictionary.S.S14
import Zimin.F42.LabelDictionary.S.S15
import Zimin.F42.LabelDictionary.S.S16
import Zimin.F42.LabelDictionary.S.S17
import Zimin.F42.LabelDictionary.S.S18
import Zimin.F42.LabelDictionary.S.S19
import Zimin.F42.LabelDictionary.S.S20
import Zimin.F42.LabelDictionary.S.S21
import Zimin.F42.LabelDictionary.S.S22
import Zimin.F42.LabelDictionary.S.S23
import Zimin.F42.LabelDictionary.S.S24
import Zimin.F42.LabelDictionary.S.S25
import Zimin.F42.LabelDictionary.S.S26
import Zimin.F42.LabelDictionary.S.S27

/-!
# Boundary and dictionary — Minimal: every label is minimal (the check (S) of all parts)

`labels_minimal` — every word of `Dict.labels` is a minimal instance of Z₃,
from `Parts.parts_eq` and the `part_minimal` of the 28 S modules, given freeness of the table words.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.Minimal
open Words Z3Full

theorem labels_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Dict.labels, FactorMinimal3 z := by
  rw [Parts.parts_eq]
  exact all_append_mem (S.S00.part_minimal hfree)
    (all_append_mem (S.S01.part_minimal hfree)
    (all_append_mem (S.S02.part_minimal hfree)
    (all_append_mem (S.S03.part_minimal hfree)
    (all_append_mem (S.S04.part_minimal hfree)
    (all_append_mem (S.S05.part_minimal hfree)
    (all_append_mem (S.S06.part_minimal hfree)
    (all_append_mem (S.S07.part_minimal hfree)
    (all_append_mem (S.S08.part_minimal hfree)
    (all_append_mem (S.S09.part_minimal hfree)
    (all_append_mem (S.S10.part_minimal hfree)
    (all_append_mem (S.S11.part_minimal hfree)
    (all_append_mem (S.S12.part_minimal hfree)
    (all_append_mem (S.S13.part_minimal hfree)
    (all_append_mem (S.S14.part_minimal hfree)
    (all_append_mem (S.S15.part_minimal hfree)
    (all_append_mem (S.S16.part_minimal hfree)
    (all_append_mem (S.S17.part_minimal hfree)
    (all_append_mem (S.S18.part_minimal hfree)
    (all_append_mem (S.S19.part_minimal hfree)
    (all_append_mem (S.S20.part_minimal hfree)
    (all_append_mem (S.S21.part_minimal hfree)
    (all_append_mem (S.S22.part_minimal hfree)
    (all_append_mem (S.S23.part_minimal hfree)
    (all_append_mem (S.S24.part_minimal hfree)
    (all_append_mem (S.S25.part_minimal hfree)
    (all_append_mem (S.S26.part_minimal hfree)
    (S.S27.part_minimal hfree)))))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.Minimal

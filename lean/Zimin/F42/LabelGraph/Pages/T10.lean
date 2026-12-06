import Zimin.F42.LabelTables.Tri10
import Zimin.F42.LabelGraph.Pages.P23
import Zimin.F42.LabelGraph.Pages.P24

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tree10_00_rows : Tri10.s00.cont.map tripleRow =
    r096774 ++ r096896 ++ r097024 := rfl

private theorem tree10_01_rows : Tri10.s01.cont.map tripleRow =
    r097030 ++ r097152 ++ r097280 := rfl

private theorem tree10_02_rows : Tri10.s02.cont.map tripleRow =
    r097286 ++ r097408 ++ r097536 := rfl

private theorem tree10_03_rows : Tri10.s03.cont.map tripleRow =
    r097542 ++ r097664 ++ r097792 := rfl

private theorem tree10_04_rows : Tri10.s04.cont.map tripleRow =
    r097798 ++ r097920 ++ r098048 := rfl

private theorem tree10_05_rows : Tri10.s05.cont.map tripleRow =
    r098054 ++ r098176 ++ r098304 := rfl

private theorem tree10_06_rows : Tri10.s06.cont.map tripleRow =
    r098310 ++ r098432 ++ r098560 := rfl

private theorem tree10_07_rows : Tri10.s07.cont.map tripleRow =
    r098566 ++ r098688 ++ r098816 := rfl

private theorem tree10_08_rows : Tri10.s08.cont.map tripleRow =
    r098822 ++ r098944 ++ r099072 := rfl

private theorem tree10_09_rows : Tri10.s09.cont.map tripleRow =
    r099078 ++ r099200 ++ r099328 := rfl

private theorem tree10_10_rows : Tri10.s10.cont.map tripleRow =
    r099334 ++ r099456 ++ r099584 := rfl

private theorem tree10_11_rows : Tri10.s11.cont.map tripleRow =
    r099590 ++ r099712 ++ r099840 := rfl

private theorem tree10_12_rows : Tri10.s12.cont.map tripleRow =
    r099846 ++ r099968 ++ r100096 := rfl

private theorem tree10_13_rows : Tri10.s13.cont.map tripleRow =
    r100102 ++ r100224 ++ r100352 := rfl

private theorem tree10_14_rows : Tri10.s14.cont.map tripleRow =
    r100358 ++ r100480 ++ r100608 := rfl

private theorem tree10_15_rows : Tri10.s15.cont.map tripleRow =
    r100614 ++ r100736 ++ r100864 := rfl

theorem triples10_rows : Tri10.sub.cont.map tripleRow = seg096774 ++ seg098304 := by
  simp only [Tri10.sub, TTree.cont, List.map_append, tree10_00_rows, tree10_01_rows, tree10_02_rows, tree10_03_rows, tree10_04_rows, tree10_05_rows, tree10_06_rows, tree10_07_rows, tree10_08_rows, tree10_09_rows, tree10_10_rows, tree10_11_rows, tree10_12_rows, tree10_13_rows, tree10_14_rows, tree10_15_rows, seg096774, seg098304, List.append_assoc]

end Zimin.F42.LabelGraph

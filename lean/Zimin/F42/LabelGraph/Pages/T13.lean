import Zimin.F42.LabelTables.Tri13
import Zimin.F42.LabelGraph.Pages.P26
import Zimin.F42.LabelGraph.Pages.P27

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tree13_00_rows : Tri13.s00.cont.map tripleRow =
    r109062 ++ r109184 ++ r109312 := rfl

private theorem tree13_01_rows : Tri13.s01.cont.map tripleRow =
    r109318 ++ r109440 ++ r109568 := rfl

private theorem tree13_02_rows : Tri13.s02.cont.map tripleRow =
    r109574 ++ r109696 ++ r109824 := rfl

private theorem tree13_03_rows : Tri13.s03.cont.map tripleRow =
    r109830 ++ r109952 ++ r110080 := rfl

private theorem tree13_04_rows : Tri13.s04.cont.map tripleRow =
    r110086 ++ r110208 ++ r110336 := rfl

private theorem tree13_05_rows : Tri13.s05.cont.map tripleRow =
    r110342 ++ r110464 ++ r110592 := rfl

private theorem tree13_06_rows : Tri13.s06.cont.map tripleRow =
    r110598 ++ r110720 ++ r110848 := rfl

private theorem tree13_07_rows : Tri13.s07.cont.map tripleRow =
    r110854 ++ r110976 ++ r111104 := rfl

private theorem tree13_08_rows : Tri13.s08.cont.map tripleRow =
    r111110 ++ r111232 ++ r111360 := rfl

private theorem tree13_09_rows : Tri13.s09.cont.map tripleRow =
    r111366 ++ r111488 ++ r111616 := rfl

private theorem tree13_10_rows : Tri13.s10.cont.map tripleRow =
    r111622 ++ r111744 ++ r111872 := rfl

private theorem tree13_11_rows : Tri13.s11.cont.map tripleRow =
    r111878 ++ r112000 ++ r112128 := rfl

private theorem tree13_12_rows : Tri13.s12.cont.map tripleRow =
    r112134 ++ r112256 ++ r112384 := rfl

private theorem tree13_13_rows : Tri13.s13.cont.map tripleRow =
    r112390 ++ r112512 ++ r112640 := rfl

private theorem tree13_14_rows : Tri13.s14.cont.map tripleRow =
    r112646 ++ r112768 ++ r112896 := rfl

private theorem tree13_15_rows : Tri13.s15.cont.map tripleRow =
    r112902 ++ r113024 ++ r113152 := rfl

theorem triples13_rows : Tri13.sub.cont.map tripleRow = seg109062 ++ seg110592 := by
  simp only [Tri13.sub, TTree.cont, List.map_append, tree13_00_rows, tree13_01_rows, tree13_02_rows, tree13_03_rows, tree13_04_rows, tree13_05_rows, tree13_06_rows, tree13_07_rows, tree13_08_rows, tree13_09_rows, tree13_10_rows, tree13_11_rows, tree13_12_rows, tree13_13_rows, tree13_14_rows, tree13_15_rows, seg109062, seg110592, List.append_assoc]

end Zimin.F42.LabelGraph

import Zimin.F42.LabelTables.Tri04
import Zimin.F42.LabelGraph.Pages.P17
import Zimin.F42.LabelGraph.Pages.P18

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tree04_00_rows : Tri04.s00.cont.map tripleRow =
    r072198 ++ r072320 ++ r072448 := rfl

private theorem tree04_01_rows : Tri04.s01.cont.map tripleRow =
    r072454 ++ r072576 ++ r072704 := rfl

private theorem tree04_02_rows : Tri04.s02.cont.map tripleRow =
    r072710 ++ r072832 ++ r072960 := rfl

private theorem tree04_03_rows : Tri04.s03.cont.map tripleRow =
    r072966 ++ r073088 ++ r073216 := rfl

private theorem tree04_04_rows : Tri04.s04.cont.map tripleRow =
    r073222 ++ r073344 ++ r073472 := rfl

private theorem tree04_05_rows : Tri04.s05.cont.map tripleRow =
    r073478 ++ r073600 ++ r073728 := rfl

private theorem tree04_06_rows : Tri04.s06.cont.map tripleRow =
    r073734 ++ r073856 ++ r073984 := rfl

private theorem tree04_07_rows : Tri04.s07.cont.map tripleRow =
    r073990 ++ r074112 ++ r074240 := rfl

private theorem tree04_08_rows : Tri04.s08.cont.map tripleRow =
    r074246 ++ r074368 ++ r074496 := rfl

private theorem tree04_09_rows : Tri04.s09.cont.map tripleRow =
    r074502 ++ r074624 ++ r074752 := rfl

private theorem tree04_10_rows : Tri04.s10.cont.map tripleRow =
    r074758 ++ r074880 ++ r075008 := rfl

private theorem tree04_11_rows : Tri04.s11.cont.map tripleRow =
    r075014 ++ r075136 ++ r075264 := rfl

private theorem tree04_12_rows : Tri04.s12.cont.map tripleRow =
    r075270 ++ r075392 ++ r075520 := rfl

private theorem tree04_13_rows : Tri04.s13.cont.map tripleRow =
    r075526 ++ r075648 ++ r075776 := rfl

private theorem tree04_14_rows : Tri04.s14.cont.map tripleRow =
    r075782 ++ r075904 ++ r076032 := rfl

private theorem tree04_15_rows : Tri04.s15.cont.map tripleRow =
    r076038 ++ r076160 ++ r076288 := rfl

theorem triples04_rows : Tri04.sub.cont.map tripleRow = seg072198 ++ seg073728 := by
  simp only [Tri04.sub, TTree.cont, List.map_append, tree04_00_rows, tree04_01_rows, tree04_02_rows, tree04_03_rows, tree04_04_rows, tree04_05_rows, tree04_06_rows, tree04_07_rows, tree04_08_rows, tree04_09_rows, tree04_10_rows, tree04_11_rows, tree04_12_rows, tree04_13_rows, tree04_14_rows, tree04_15_rows, seg072198, seg073728, List.append_assoc]

end Zimin.F42.LabelGraph

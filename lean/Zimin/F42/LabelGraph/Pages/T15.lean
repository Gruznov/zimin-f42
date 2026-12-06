import Zimin.F42.LabelTables.Tri15
import Zimin.F42.LabelGraph.Pages.P28
import Zimin.F42.LabelGraph.Pages.P29

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tree15_00_rows : Tri15.s00.cont.map tripleRow =
    r117254 ++ r117376 ++ r117504 := rfl

private theorem tree15_01_rows : Tri15.s01.cont.map tripleRow =
    r117510 ++ r117632 ++ r117760 := rfl

private theorem tree15_02_rows : Tri15.s02.cont.map tripleRow =
    r117766 ++ r117888 ++ r118016 := rfl

private theorem tree15_03_rows : Tri15.s03.cont.map tripleRow =
    r118022 ++ r118144 ++ r118272 := rfl

private theorem tree15_04_rows : Tri15.s04.cont.map tripleRow =
    r118278 ++ r118400 ++ r118528 := rfl

private theorem tree15_05_rows : Tri15.s05.cont.map tripleRow =
    r118534 ++ r118656 ++ r118784 := rfl

private theorem tree15_06_rows : Tri15.s06.cont.map tripleRow =
    r118790 ++ r118912 ++ r119040 := rfl

private theorem tree15_07_rows : Tri15.s07.cont.map tripleRow =
    r119046 ++ r119168 ++ r119296 := rfl

private theorem tree15_08_rows : Tri15.s08.cont.map tripleRow =
    r119302 ++ r119424 ++ r119552 := rfl

private theorem tree15_09_rows : Tri15.s09.cont.map tripleRow =
    r119558 ++ r119680 ++ r119808 := rfl

private theorem tree15_10_rows : Tri15.s10.cont.map tripleRow =
    r119814 ++ r119936 ++ r120064 := rfl

private theorem tree15_11_rows : Tri15.s11.cont.map tripleRow =
    r120070 ++ r120192 ++ r120320 := rfl

private theorem tree15_12_rows : Tri15.s12.cont.map tripleRow =
    r120326 ++ r120448 ++ r120576 := rfl

private theorem tree15_13_rows : Tri15.s13.cont.map tripleRow =
    r120582 ++ r120704 ++ r120832 := rfl

private theorem tree15_14_rows : Tri15.s14.cont.map tripleRow =
    r120838 ++ r120960 ++ r121088 := rfl

private theorem tree15_15_rows : Tri15.s15.cont.map tripleRow =
    r121094 ++ r121216 ++ r121344 := rfl

theorem triples15_rows : Tri15.sub.cont.map tripleRow = seg117254 ++ seg118784 := by
  simp only [Tri15.sub, TTree.cont, List.map_append, tree15_00_rows, tree15_01_rows, tree15_02_rows, tree15_03_rows, tree15_04_rows, tree15_05_rows, tree15_06_rows, tree15_07_rows, tree15_08_rows, tree15_09_rows, tree15_10_rows, tree15_11_rows, tree15_12_rows, tree15_13_rows, tree15_14_rows, tree15_15_rows, seg117254, seg118784, List.append_assoc]

end Zimin.F42.LabelGraph

import Zimin.F42.LabelTables.Tri14
import Zimin.F42.LabelGraph.Pages.P27
import Zimin.F42.LabelGraph.Pages.P28

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tree14_00_rows : Tri14.s00.cont.map tripleRow =
    r113158 ++ r113280 ++ r113408 := rfl

private theorem tree14_01_rows : Tri14.s01.cont.map tripleRow =
    r113414 ++ r113536 ++ r113664 := rfl

private theorem tree14_02_rows : Tri14.s02.cont.map tripleRow =
    r113670 ++ r113792 ++ r113920 := rfl

private theorem tree14_03_rows : Tri14.s03.cont.map tripleRow =
    r113926 ++ r114048 ++ r114176 := rfl

private theorem tree14_04_rows : Tri14.s04.cont.map tripleRow =
    r114182 ++ r114304 ++ r114432 := rfl

private theorem tree14_05_rows : Tri14.s05.cont.map tripleRow =
    r114438 ++ r114560 ++ r114688 := rfl

private theorem tree14_06_rows : Tri14.s06.cont.map tripleRow =
    r114694 ++ r114816 ++ r114944 := rfl

private theorem tree14_07_rows : Tri14.s07.cont.map tripleRow =
    r114950 ++ r115072 ++ r115200 := rfl

private theorem tree14_08_rows : Tri14.s08.cont.map tripleRow =
    r115206 ++ r115328 ++ r115456 := rfl

private theorem tree14_09_rows : Tri14.s09.cont.map tripleRow =
    r115462 ++ r115584 ++ r115712 := rfl

private theorem tree14_10_rows : Tri14.s10.cont.map tripleRow =
    r115718 ++ r115840 ++ r115968 := rfl

private theorem tree14_11_rows : Tri14.s11.cont.map tripleRow =
    r115974 ++ r116096 ++ r116224 := rfl

private theorem tree14_12_rows : Tri14.s12.cont.map tripleRow =
    r116230 ++ r116352 ++ r116480 := rfl

private theorem tree14_13_rows : Tri14.s13.cont.map tripleRow =
    r116486 ++ r116608 ++ r116736 := rfl

private theorem tree14_14_rows : Tri14.s14.cont.map tripleRow =
    r116742 ++ r116864 ++ r116992 := rfl

private theorem tree14_15_rows : Tri14.s15.cont.map tripleRow =
    r116998 ++ r117120 ++ r117248 := rfl

theorem triples14_rows : Tri14.sub.cont.map tripleRow = seg113158 ++ seg114688 := by
  simp only [Tri14.sub, TTree.cont, List.map_append, tree14_00_rows, tree14_01_rows, tree14_02_rows, tree14_03_rows, tree14_04_rows, tree14_05_rows, tree14_06_rows, tree14_07_rows, tree14_08_rows, tree14_09_rows, tree14_10_rows, tree14_11_rows, tree14_12_rows, tree14_13_rows, tree14_14_rows, tree14_15_rows, seg113158, seg114688, List.append_assoc]

end Zimin.F42.LabelGraph

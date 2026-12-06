import Zimin.F42.LabelTables.Tri08
import Zimin.F42.LabelGraph.Pages.P21
import Zimin.F42.LabelGraph.Pages.P22

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tree08_00_rows : Tri08.s00.cont.map tripleRow =
    r088582 ++ r088704 ++ r088832 := rfl

private theorem tree08_01_rows : Tri08.s01.cont.map tripleRow =
    r088838 ++ r088960 ++ r089088 := rfl

private theorem tree08_02_rows : Tri08.s02.cont.map tripleRow =
    r089094 ++ r089216 ++ r089344 := rfl

private theorem tree08_03_rows : Tri08.s03.cont.map tripleRow =
    r089350 ++ r089472 ++ r089600 := rfl

private theorem tree08_04_rows : Tri08.s04.cont.map tripleRow =
    r089606 ++ r089728 ++ r089856 := rfl

private theorem tree08_05_rows : Tri08.s05.cont.map tripleRow =
    r089862 ++ r089984 ++ r090112 := rfl

private theorem tree08_06_rows : Tri08.s06.cont.map tripleRow =
    r090118 ++ r090240 ++ r090368 := rfl

private theorem tree08_07_rows : Tri08.s07.cont.map tripleRow =
    r090374 ++ r090496 ++ r090624 := rfl

private theorem tree08_08_rows : Tri08.s08.cont.map tripleRow =
    r090630 ++ r090752 ++ r090880 := rfl

private theorem tree08_09_rows : Tri08.s09.cont.map tripleRow =
    r090886 ++ r091008 ++ r091136 := rfl

private theorem tree08_10_rows : Tri08.s10.cont.map tripleRow =
    r091142 ++ r091264 ++ r091392 := rfl

private theorem tree08_11_rows : Tri08.s11.cont.map tripleRow =
    r091398 ++ r091520 ++ r091648 := rfl

private theorem tree08_12_rows : Tri08.s12.cont.map tripleRow =
    r091654 ++ r091776 ++ r091904 := rfl

private theorem tree08_13_rows : Tri08.s13.cont.map tripleRow =
    r091910 ++ r092032 ++ r092160 := rfl

private theorem tree08_14_rows : Tri08.s14.cont.map tripleRow =
    r092166 ++ r092288 ++ r092416 := rfl

private theorem tree08_15_rows : Tri08.s15.cont.map tripleRow =
    r092422 ++ r092544 ++ r092672 := rfl

theorem triples08_rows : Tri08.sub.cont.map tripleRow = seg088582 ++ seg090112 := by
  simp only [Tri08.sub, TTree.cont, List.map_append, tree08_00_rows, tree08_01_rows, tree08_02_rows, tree08_03_rows, tree08_04_rows, tree08_05_rows, tree08_06_rows, tree08_07_rows, tree08_08_rows, tree08_09_rows, tree08_10_rows, tree08_11_rows, tree08_12_rows, tree08_13_rows, tree08_14_rows, tree08_15_rows, seg088582, seg090112, List.append_assoc]

end Zimin.F42.LabelGraph

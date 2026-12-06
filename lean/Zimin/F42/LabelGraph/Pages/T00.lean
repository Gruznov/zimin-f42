import Zimin.F42.LabelTables.Tri00
import Zimin.F42.LabelGraph.Pages.P13
import Zimin.F42.LabelGraph.Pages.P14

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tree00_00_rows : Tri00.s00.cont.map tripleRow =
    r055814 ++ r055936 ++ r056064 := rfl

private theorem tree00_01_rows : Tri00.s01.cont.map tripleRow =
    r056070 ++ r056192 ++ r056320 := rfl

private theorem tree00_02_rows : Tri00.s02.cont.map tripleRow =
    r056326 ++ r056448 ++ r056576 := rfl

private theorem tree00_03_rows : Tri00.s03.cont.map tripleRow =
    r056582 ++ r056704 ++ r056832 := rfl

private theorem tree00_04_rows : Tri00.s04.cont.map tripleRow =
    r056838 ++ r056960 ++ r057088 := rfl

private theorem tree00_05_rows : Tri00.s05.cont.map tripleRow =
    r057094 ++ r057216 ++ r057344 := rfl

private theorem tree00_06_rows : Tri00.s06.cont.map tripleRow =
    r057350 ++ r057472 ++ r057600 := rfl

private theorem tree00_07_rows : Tri00.s07.cont.map tripleRow =
    r057606 ++ r057728 ++ r057856 := rfl

private theorem tree00_08_rows : Tri00.s08.cont.map tripleRow =
    r057862 ++ r057984 ++ r058112 := rfl

private theorem tree00_09_rows : Tri00.s09.cont.map tripleRow =
    r058118 ++ r058240 ++ r058368 := rfl

private theorem tree00_10_rows : Tri00.s10.cont.map tripleRow =
    r058374 ++ r058496 ++ r058624 := rfl

private theorem tree00_11_rows : Tri00.s11.cont.map tripleRow =
    r058630 ++ r058752 ++ r058880 := rfl

private theorem tree00_12_rows : Tri00.s12.cont.map tripleRow =
    r058886 ++ r059008 ++ r059136 := rfl

private theorem tree00_13_rows : Tri00.s13.cont.map tripleRow =
    r059142 ++ r059264 ++ r059392 := rfl

private theorem tree00_14_rows : Tri00.s14.cont.map tripleRow =
    r059398 ++ r059520 ++ r059648 := rfl

private theorem tree00_15_rows : Tri00.s15.cont.map tripleRow =
    r059654 ++ r059776 ++ r059904 := rfl

theorem triples00_rows : Tri00.sub.cont.map tripleRow = seg055814 ++ seg057344 := by
  simp only [Tri00.sub, TTree.cont, List.map_append, tree00_00_rows, tree00_01_rows, tree00_02_rows, tree00_03_rows, tree00_04_rows, tree00_05_rows, tree00_06_rows, tree00_07_rows, tree00_08_rows, tree00_09_rows, tree00_10_rows, tree00_11_rows, tree00_12_rows, tree00_13_rows, tree00_14_rows, tree00_15_rows, seg055814, seg057344, List.append_assoc]

end Zimin.F42.LabelGraph

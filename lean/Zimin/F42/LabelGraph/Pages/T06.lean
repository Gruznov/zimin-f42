import Zimin.F42.LabelTables.Tri06
import Zimin.F42.LabelGraph.Pages.P19
import Zimin.F42.LabelGraph.Pages.P20

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tree06_00_rows : Tri06.s00.cont.map tripleRow =
    r080390 ++ r080512 ++ r080640 := rfl

private theorem tree06_01_rows : Tri06.s01.cont.map tripleRow =
    r080646 ++ r080768 ++ r080896 := rfl

private theorem tree06_02_rows : Tri06.s02.cont.map tripleRow =
    r080902 ++ r081024 ++ r081152 := rfl

private theorem tree06_03_rows : Tri06.s03.cont.map tripleRow =
    r081158 ++ r081280 ++ r081408 := rfl

private theorem tree06_04_rows : Tri06.s04.cont.map tripleRow =
    r081414 ++ r081536 ++ r081664 := rfl

private theorem tree06_05_rows : Tri06.s05.cont.map tripleRow =
    r081670 ++ r081792 ++ r081920 := rfl

private theorem tree06_06_rows : Tri06.s06.cont.map tripleRow =
    r081926 ++ r082048 ++ r082176 := rfl

private theorem tree06_07_rows : Tri06.s07.cont.map tripleRow =
    r082182 ++ r082304 ++ r082432 := rfl

private theorem tree06_08_rows : Tri06.s08.cont.map tripleRow =
    r082438 ++ r082560 ++ r082688 := rfl

private theorem tree06_09_rows : Tri06.s09.cont.map tripleRow =
    r082694 ++ r082816 ++ r082944 := rfl

private theorem tree06_10_rows : Tri06.s10.cont.map tripleRow =
    r082950 ++ r083072 ++ r083200 := rfl

private theorem tree06_11_rows : Tri06.s11.cont.map tripleRow =
    r083206 ++ r083328 ++ r083456 := rfl

private theorem tree06_12_rows : Tri06.s12.cont.map tripleRow =
    r083462 ++ r083584 ++ r083712 := rfl

private theorem tree06_13_rows : Tri06.s13.cont.map tripleRow =
    r083718 ++ r083840 ++ r083968 := rfl

private theorem tree06_14_rows : Tri06.s14.cont.map tripleRow =
    r083974 ++ r084096 ++ r084224 := rfl

private theorem tree06_15_rows : Tri06.s15.cont.map tripleRow =
    r084230 ++ r084352 ++ r084480 := rfl

theorem triples06_rows : Tri06.sub.cont.map tripleRow = seg080390 ++ seg081920 := by
  simp only [Tri06.sub, TTree.cont, List.map_append, tree06_00_rows, tree06_01_rows, tree06_02_rows, tree06_03_rows, tree06_04_rows, tree06_05_rows, tree06_06_rows, tree06_07_rows, tree06_08_rows, tree06_09_rows, tree06_10_rows, tree06_11_rows, tree06_12_rows, tree06_13_rows, tree06_14_rows, tree06_15_rows, seg080390, seg081920, List.append_assoc]

end Zimin.F42.LabelGraph

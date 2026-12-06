import Zimin.F42.LabelTables.Tri12
import Zimin.F42.LabelGraph.Pages.P25
import Zimin.F42.LabelGraph.Pages.P26

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tree12_00_rows : Tri12.s00.cont.map tripleRow =
    r104966 ++ r105088 ++ r105216 := rfl

private theorem tree12_01_rows : Tri12.s01.cont.map tripleRow =
    r105222 ++ r105344 ++ r105472 := rfl

private theorem tree12_02_rows : Tri12.s02.cont.map tripleRow =
    r105478 ++ r105600 ++ r105728 := rfl

private theorem tree12_03_rows : Tri12.s03.cont.map tripleRow =
    r105734 ++ r105856 ++ r105984 := rfl

private theorem tree12_04_rows : Tri12.s04.cont.map tripleRow =
    r105990 ++ r106112 ++ r106240 := rfl

private theorem tree12_05_rows : Tri12.s05.cont.map tripleRow =
    r106246 ++ r106368 ++ r106496 := rfl

private theorem tree12_06_rows : Tri12.s06.cont.map tripleRow =
    r106502 ++ r106624 ++ r106752 := rfl

private theorem tree12_07_rows : Tri12.s07.cont.map tripleRow =
    r106758 ++ r106880 ++ r107008 := rfl

private theorem tree12_08_rows : Tri12.s08.cont.map tripleRow =
    r107014 ++ r107136 ++ r107264 := rfl

private theorem tree12_09_rows : Tri12.s09.cont.map tripleRow =
    r107270 ++ r107392 ++ r107520 := rfl

private theorem tree12_10_rows : Tri12.s10.cont.map tripleRow =
    r107526 ++ r107648 ++ r107776 := rfl

private theorem tree12_11_rows : Tri12.s11.cont.map tripleRow =
    r107782 ++ r107904 ++ r108032 := rfl

private theorem tree12_12_rows : Tri12.s12.cont.map tripleRow =
    r108038 ++ r108160 ++ r108288 := rfl

private theorem tree12_13_rows : Tri12.s13.cont.map tripleRow =
    r108294 ++ r108416 ++ r108544 := rfl

private theorem tree12_14_rows : Tri12.s14.cont.map tripleRow =
    r108550 ++ r108672 ++ r108800 := rfl

private theorem tree12_15_rows : Tri12.s15.cont.map tripleRow =
    r108806 ++ r108928 ++ r109056 := rfl

theorem triples12_rows : Tri12.sub.cont.map tripleRow = seg104966 ++ seg106496 := by
  simp only [Tri12.sub, TTree.cont, List.map_append, tree12_00_rows, tree12_01_rows, tree12_02_rows, tree12_03_rows, tree12_04_rows, tree12_05_rows, tree12_06_rows, tree12_07_rows, tree12_08_rows, tree12_09_rows, tree12_10_rows, tree12_11_rows, tree12_12_rows, tree12_13_rows, tree12_14_rows, tree12_15_rows, seg104966, seg106496, List.append_assoc]

end Zimin.F42.LabelGraph

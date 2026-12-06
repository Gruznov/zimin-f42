import Zimin.F42.LabelTables.Tri05
import Zimin.F42.LabelGraph.Pages.P18
import Zimin.F42.LabelGraph.Pages.P19

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tree05_00_rows : Tri05.s00.cont.map tripleRow =
    r076294 ++ r076416 ++ r076544 := rfl

private theorem tree05_01_rows : Tri05.s01.cont.map tripleRow =
    r076550 ++ r076672 ++ r076800 := rfl

private theorem tree05_02_rows : Tri05.s02.cont.map tripleRow =
    r076806 ++ r076928 ++ r077056 := rfl

private theorem tree05_03_rows : Tri05.s03.cont.map tripleRow =
    r077062 ++ r077184 ++ r077312 := rfl

private theorem tree05_04_rows : Tri05.s04.cont.map tripleRow =
    r077318 ++ r077440 ++ r077568 := rfl

private theorem tree05_05_rows : Tri05.s05.cont.map tripleRow =
    r077574 ++ r077696 ++ r077824 := rfl

private theorem tree05_06_rows : Tri05.s06.cont.map tripleRow =
    r077830 ++ r077952 ++ r078080 := rfl

private theorem tree05_07_rows : Tri05.s07.cont.map tripleRow =
    r078086 ++ r078208 ++ r078336 := rfl

private theorem tree05_08_rows : Tri05.s08.cont.map tripleRow =
    r078342 ++ r078464 ++ r078592 := rfl

private theorem tree05_09_rows : Tri05.s09.cont.map tripleRow =
    r078598 ++ r078720 ++ r078848 := rfl

private theorem tree05_10_rows : Tri05.s10.cont.map tripleRow =
    r078854 ++ r078976 ++ r079104 := rfl

private theorem tree05_11_rows : Tri05.s11.cont.map tripleRow =
    r079110 ++ r079232 ++ r079360 := rfl

private theorem tree05_12_rows : Tri05.s12.cont.map tripleRow =
    r079366 ++ r079488 ++ r079616 := rfl

private theorem tree05_13_rows : Tri05.s13.cont.map tripleRow =
    r079622 ++ r079744 ++ r079872 := rfl

private theorem tree05_14_rows : Tri05.s14.cont.map tripleRow =
    r079878 ++ r080000 ++ r080128 := rfl

private theorem tree05_15_rows : Tri05.s15.cont.map tripleRow =
    r080134 ++ r080256 ++ r080384 := rfl

theorem triples05_rows : Tri05.sub.cont.map tripleRow = seg076294 ++ seg077824 := by
  simp only [Tri05.sub, TTree.cont, List.map_append, tree05_00_rows, tree05_01_rows, tree05_02_rows, tree05_03_rows, tree05_04_rows, tree05_05_rows, tree05_06_rows, tree05_07_rows, tree05_08_rows, tree05_09_rows, tree05_10_rows, tree05_11_rows, tree05_12_rows, tree05_13_rows, tree05_14_rows, tree05_15_rows, seg076294, seg077824, List.append_assoc]

end Zimin.F42.LabelGraph

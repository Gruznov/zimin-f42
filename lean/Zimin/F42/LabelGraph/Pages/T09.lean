import Zimin.F42.LabelTables.Tri09
import Zimin.F42.LabelGraph.Pages.P22
import Zimin.F42.LabelGraph.Pages.P23

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tree09_00_rows : Tri09.s00.cont.map tripleRow =
    r092678 ++ r092800 ++ r092928 := rfl

private theorem tree09_01_rows : Tri09.s01.cont.map tripleRow =
    r092934 ++ r093056 ++ r093184 := rfl

private theorem tree09_02_rows : Tri09.s02.cont.map tripleRow =
    r093190 ++ r093312 ++ r093440 := rfl

private theorem tree09_03_rows : Tri09.s03.cont.map tripleRow =
    r093446 ++ r093568 ++ r093696 := rfl

private theorem tree09_04_rows : Tri09.s04.cont.map tripleRow =
    r093702 ++ r093824 ++ r093952 := rfl

private theorem tree09_05_rows : Tri09.s05.cont.map tripleRow =
    r093958 ++ r094080 ++ r094208 := rfl

private theorem tree09_06_rows : Tri09.s06.cont.map tripleRow =
    r094214 ++ r094336 ++ r094464 := rfl

private theorem tree09_07_rows : Tri09.s07.cont.map tripleRow =
    r094470 ++ r094592 ++ r094720 := rfl

private theorem tree09_08_rows : Tri09.s08.cont.map tripleRow =
    r094726 ++ r094848 ++ r094976 := rfl

private theorem tree09_09_rows : Tri09.s09.cont.map tripleRow =
    r094982 ++ r095104 ++ r095232 := rfl

private theorem tree09_10_rows : Tri09.s10.cont.map tripleRow =
    r095238 ++ r095360 ++ r095488 := rfl

private theorem tree09_11_rows : Tri09.s11.cont.map tripleRow =
    r095494 ++ r095616 ++ r095744 := rfl

private theorem tree09_12_rows : Tri09.s12.cont.map tripleRow =
    r095750 ++ r095872 ++ r096000 := rfl

private theorem tree09_13_rows : Tri09.s13.cont.map tripleRow =
    r096006 ++ r096128 ++ r096256 := rfl

private theorem tree09_14_rows : Tri09.s14.cont.map tripleRow =
    r096262 ++ r096384 ++ r096512 := rfl

private theorem tree09_15_rows : Tri09.s15.cont.map tripleRow =
    r096518 ++ r096640 ++ r096768 := rfl

theorem triples09_rows : Tri09.sub.cont.map tripleRow = seg092678 ++ seg094208 := by
  simp only [Tri09.sub, TTree.cont, List.map_append, tree09_00_rows, tree09_01_rows, tree09_02_rows, tree09_03_rows, tree09_04_rows, tree09_05_rows, tree09_06_rows, tree09_07_rows, tree09_08_rows, tree09_09_rows, tree09_10_rows, tree09_11_rows, tree09_12_rows, tree09_13_rows, tree09_14_rows, tree09_15_rows, seg092678, seg094208, List.append_assoc]

end Zimin.F42.LabelGraph

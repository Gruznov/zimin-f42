import Zimin.F42.LabelTables.Tri01
import Zimin.F42.LabelGraph.Pages.P14
import Zimin.F42.LabelGraph.Pages.P15

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tree01_00_rows : Tri01.s00.cont.map tripleRow =
    r059910 ++ r060032 ++ r060160 := rfl

private theorem tree01_01_rows : Tri01.s01.cont.map tripleRow =
    r060166 ++ r060288 ++ r060416 := rfl

private theorem tree01_02_rows : Tri01.s02.cont.map tripleRow =
    r060422 ++ r060544 ++ r060672 := rfl

private theorem tree01_03_rows : Tri01.s03.cont.map tripleRow =
    r060678 ++ r060800 ++ r060928 := rfl

private theorem tree01_04_rows : Tri01.s04.cont.map tripleRow =
    r060934 ++ r061056 ++ r061184 := rfl

private theorem tree01_05_rows : Tri01.s05.cont.map tripleRow =
    r061190 ++ r061312 ++ r061440 := rfl

private theorem tree01_06_rows : Tri01.s06.cont.map tripleRow =
    r061446 ++ r061568 ++ r061696 := rfl

private theorem tree01_07_rows : Tri01.s07.cont.map tripleRow =
    r061702 ++ r061824 ++ r061952 := rfl

private theorem tree01_08_rows : Tri01.s08.cont.map tripleRow =
    r061958 ++ r062080 ++ r062208 := rfl

private theorem tree01_09_rows : Tri01.s09.cont.map tripleRow =
    r062214 ++ r062336 ++ r062464 := rfl

private theorem tree01_10_rows : Tri01.s10.cont.map tripleRow =
    r062470 ++ r062592 ++ r062720 := rfl

private theorem tree01_11_rows : Tri01.s11.cont.map tripleRow =
    r062726 ++ r062848 ++ r062976 := rfl

private theorem tree01_12_rows : Tri01.s12.cont.map tripleRow =
    r062982 ++ r063104 ++ r063232 := rfl

private theorem tree01_13_rows : Tri01.s13.cont.map tripleRow =
    r063238 ++ r063360 ++ r063488 := rfl

private theorem tree01_14_rows : Tri01.s14.cont.map tripleRow =
    r063494 ++ r063616 ++ r063744 := rfl

private theorem tree01_15_rows : Tri01.s15.cont.map tripleRow =
    r063750 ++ r063872 ++ r064000 := rfl

theorem triples01_rows : Tri01.sub.cont.map tripleRow = seg059910 ++ seg061440 := by
  simp only [Tri01.sub, TTree.cont, List.map_append, tree01_00_rows, tree01_01_rows, tree01_02_rows, tree01_03_rows, tree01_04_rows, tree01_05_rows, tree01_06_rows, tree01_07_rows, tree01_08_rows, tree01_09_rows, tree01_10_rows, tree01_11_rows, tree01_12_rows, tree01_13_rows, tree01_14_rows, tree01_15_rows, seg059910, seg061440, List.append_assoc]

end Zimin.F42.LabelGraph

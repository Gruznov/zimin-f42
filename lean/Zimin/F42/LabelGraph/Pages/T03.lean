import Zimin.F42.LabelTables.Tri03
import Zimin.F42.LabelGraph.Pages.P16
import Zimin.F42.LabelGraph.Pages.P17

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tree03_00_rows : Tri03.s00.cont.map tripleRow =
    r068102 ++ r068224 ++ r068352 := rfl

private theorem tree03_01_rows : Tri03.s01.cont.map tripleRow =
    r068358 ++ r068480 ++ r068608 := rfl

private theorem tree03_02_rows : Tri03.s02.cont.map tripleRow =
    r068614 ++ r068736 ++ r068864 := rfl

private theorem tree03_03_rows : Tri03.s03.cont.map tripleRow =
    r068870 ++ r068992 ++ r069120 := rfl

private theorem tree03_04_rows : Tri03.s04.cont.map tripleRow =
    r069126 ++ r069248 ++ r069376 := rfl

private theorem tree03_05_rows : Tri03.s05.cont.map tripleRow =
    r069382 ++ r069504 ++ r069632 := rfl

private theorem tree03_06_rows : Tri03.s06.cont.map tripleRow =
    r069638 ++ r069760 ++ r069888 := rfl

private theorem tree03_07_rows : Tri03.s07.cont.map tripleRow =
    r069894 ++ r070016 ++ r070144 := rfl

private theorem tree03_08_rows : Tri03.s08.cont.map tripleRow =
    r070150 ++ r070272 ++ r070400 := rfl

private theorem tree03_09_rows : Tri03.s09.cont.map tripleRow =
    r070406 ++ r070528 ++ r070656 := rfl

private theorem tree03_10_rows : Tri03.s10.cont.map tripleRow =
    r070662 ++ r070784 ++ r070912 := rfl

private theorem tree03_11_rows : Tri03.s11.cont.map tripleRow =
    r070918 ++ r071040 ++ r071168 := rfl

private theorem tree03_12_rows : Tri03.s12.cont.map tripleRow =
    r071174 ++ r071296 ++ r071424 := rfl

private theorem tree03_13_rows : Tri03.s13.cont.map tripleRow =
    r071430 ++ r071552 ++ r071680 := rfl

private theorem tree03_14_rows : Tri03.s14.cont.map tripleRow =
    r071686 ++ r071808 ++ r071936 := rfl

private theorem tree03_15_rows : Tri03.s15.cont.map tripleRow =
    r071942 ++ r072064 ++ r072192 := rfl

theorem triples03_rows : Tri03.sub.cont.map tripleRow = seg068102 ++ seg069632 := by
  simp only [Tri03.sub, TTree.cont, List.map_append, tree03_00_rows, tree03_01_rows, tree03_02_rows, tree03_03_rows, tree03_04_rows, tree03_05_rows, tree03_06_rows, tree03_07_rows, tree03_08_rows, tree03_09_rows, tree03_10_rows, tree03_11_rows, tree03_12_rows, tree03_13_rows, tree03_14_rows, tree03_15_rows, seg068102, seg069632, List.append_assoc]

end Zimin.F42.LabelGraph

import Zimin.F42.LabelTables.Tri11
import Zimin.F42.LabelGraph.Pages.P24
import Zimin.F42.LabelGraph.Pages.P25

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tree11_00_rows : Tri11.s00.cont.map tripleRow =
    r100870 ++ r100992 ++ r101120 := rfl

private theorem tree11_01_rows : Tri11.s01.cont.map tripleRow =
    r101126 ++ r101248 ++ r101376 := rfl

private theorem tree11_02_rows : Tri11.s02.cont.map tripleRow =
    r101382 ++ r101504 ++ r101632 := rfl

private theorem tree11_03_rows : Tri11.s03.cont.map tripleRow =
    r101638 ++ r101760 ++ r101888 := rfl

private theorem tree11_04_rows : Tri11.s04.cont.map tripleRow =
    r101894 ++ r102016 ++ r102144 := rfl

private theorem tree11_05_rows : Tri11.s05.cont.map tripleRow =
    r102150 ++ r102272 ++ r102400 := rfl

private theorem tree11_06_rows : Tri11.s06.cont.map tripleRow =
    r102406 ++ r102528 ++ r102656 := rfl

private theorem tree11_07_rows : Tri11.s07.cont.map tripleRow =
    r102662 ++ r102784 ++ r102912 := rfl

private theorem tree11_08_rows : Tri11.s08.cont.map tripleRow =
    r102918 ++ r103040 ++ r103168 := rfl

private theorem tree11_09_rows : Tri11.s09.cont.map tripleRow =
    r103174 ++ r103296 ++ r103424 := rfl

private theorem tree11_10_rows : Tri11.s10.cont.map tripleRow =
    r103430 ++ r103552 ++ r103680 := rfl

private theorem tree11_11_rows : Tri11.s11.cont.map tripleRow =
    r103686 ++ r103808 ++ r103936 := rfl

private theorem tree11_12_rows : Tri11.s12.cont.map tripleRow =
    r103942 ++ r104064 ++ r104192 := rfl

private theorem tree11_13_rows : Tri11.s13.cont.map tripleRow =
    r104198 ++ r104320 ++ r104448 := rfl

private theorem tree11_14_rows : Tri11.s14.cont.map tripleRow =
    r104454 ++ r104576 ++ r104704 := rfl

private theorem tree11_15_rows : Tri11.s15.cont.map tripleRow =
    r104710 ++ r104832 ++ r104960 := rfl

theorem triples11_rows : Tri11.sub.cont.map tripleRow = seg100870 ++ seg102400 := by
  simp only [Tri11.sub, TTree.cont, List.map_append, tree11_00_rows, tree11_01_rows, tree11_02_rows, tree11_03_rows, tree11_04_rows, tree11_05_rows, tree11_06_rows, tree11_07_rows, tree11_08_rows, tree11_09_rows, tree11_10_rows, tree11_11_rows, tree11_12_rows, tree11_13_rows, tree11_14_rows, tree11_15_rows, seg100870, seg102400, List.append_assoc]

end Zimin.F42.LabelGraph

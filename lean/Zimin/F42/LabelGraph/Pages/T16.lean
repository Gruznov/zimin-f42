import Zimin.F42.LabelTables.Tri16
import Zimin.F42.LabelGraph.Pages.P29
import Zimin.F42.LabelGraph.Pages.P30

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tree16_00_rows : Tri16.s00.cont.map tripleRow =
    r121350 ++ r121472 ++ r121600 := rfl

private theorem tree16_01_rows : Tri16.s01.cont.map tripleRow =
    r121606 ++ r121728 ++ r121856 := rfl

private theorem tree16_02_rows : Tri16.s02.cont.map tripleRow =
    r121862 ++ r121984 ++ r122112 := rfl

private theorem tree16_03_rows : Tri16.s03.cont.map tripleRow =
    r122118 ++ r122240 ++ r122368 := rfl

private theorem tree16_04_rows : Tri16.s04.cont.map tripleRow =
    r122374 ++ r122496 ++ r122624 := rfl

private theorem tree16_05_rows : Tri16.s05.cont.map tripleRow =
    r122630 ++ r122752 ++ r122880 := rfl

private theorem tree16_06_rows : Tri16.s06.cont.map tripleRow =
    r122886 ++ r123008 ++ r123136 := rfl

private theorem tree16_07_rows : Tri16.s07.cont.map tripleRow =
    r123142 ++ r123264 ++ r123392 := rfl

private theorem tree16_08_rows : Tri16.s08.cont.map tripleRow =
    r123398 ++ r123520 ++ r123648 := rfl

private theorem tree16_09_rows : Tri16.s09.cont.map tripleRow =
    r123654 ++ r123776 ++ r123904 := rfl

private theorem tree16_10_rows : Tri16.s10.cont.map tripleRow =
    r123910 ++ r124032 ++ r124160 := rfl

private theorem tree16_11_rows : Tri16.s11.cont.map tripleRow =
    r124166 ++ r124288 ++ r124416 := rfl

private theorem tree16_12_rows : Tri16.s12.cont.map tripleRow =
    r124422 ++ r124544 ++ r124672 := rfl

private theorem tree16_13_rows : Tri16.s13.cont.map tripleRow =
    r124678 ++ r124800 ++ r124928 := rfl

private theorem tree16_14_rows : Tri16.s14.cont.map tripleRow =
    r124934 ++ r125056 ++ r125184 := rfl

private theorem tree16_15_rows : Tri16.s15.cont.map tripleRow =
    r125190 ++ r125312 ++ r125440 := rfl

theorem triples16_rows : Tri16.sub.cont.map tripleRow = seg121350 ++ seg122880 := by
  simp only [Tri16.sub, TTree.cont, List.map_append, tree16_00_rows, tree16_01_rows, tree16_02_rows, tree16_03_rows, tree16_04_rows, tree16_05_rows, tree16_06_rows, tree16_07_rows, tree16_08_rows, tree16_09_rows, tree16_10_rows, tree16_11_rows, tree16_12_rows, tree16_13_rows, tree16_14_rows, tree16_15_rows, seg121350, seg122880, List.append_assoc]

end Zimin.F42.LabelGraph

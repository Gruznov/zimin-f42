import Zimin.F42.LabelTables.Tri18
import Zimin.F42.LabelGraph.Pages.P31
import Zimin.F42.LabelGraph.Pages.P32

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tree18_00_rows : Tri18.s00.cont.map tripleRow =
    r129542 ++ r129664 ++ r129792 := rfl

private theorem tree18_01_rows : Tri18.s01.cont.map tripleRow =
    r129798 ++ r129920 ++ r130048 := rfl

private theorem tree18_02_rows : Tri18.s02.cont.map tripleRow =
    r130054 ++ r130176 ++ r130304 := rfl

private theorem tree18_03_rows : Tri18.s03.cont.map tripleRow =
    r130310 ++ r130432 ++ r130560 := rfl

private theorem tree18_04_rows : Tri18.s04.cont.map tripleRow =
    r130566 ++ r130688 ++ r130816 := rfl

private theorem tree18_05_rows : Tri18.s05.cont.map tripleRow =
    r130822 ++ r130944 ++ r131072 := rfl

private theorem tree18_06_rows : Tri18.s06.cont.map tripleRow =
    r131078 ++ r131200 ++ r131328 := rfl

private theorem tree18_07_rows : Tri18.s07.cont.map tripleRow =
    r131334 ++ r131456 ++ r131584 := rfl

private theorem tree18_08_rows : Tri18.s08.cont.map tripleRow =
    r131590 ++ r131712 ++ r131840 := rfl

private theorem tree18_09_rows : Tri18.s09.cont.map tripleRow =
    r131846 ++ r131968 ++ r132096 := rfl

private theorem tree18_10_rows : Tri18.s10.cont.map tripleRow =
    r132102 ++ r132224 ++ r132352 := rfl

private theorem tree18_11_rows : Tri18.s11.cont.map tripleRow =
    r132358 ++ r132480 ++ r132608 := rfl

private theorem tree18_12_rows : Tri18.s12.cont.map tripleRow =
    r132614 ++ r132736 := rfl

theorem triples18_rows : Tri18.sub.cont.map tripleRow = seg129542 ++ seg131072 := by
  simp only [Tri18.sub, TTree.cont, List.map_append, tree18_00_rows, tree18_01_rows, tree18_02_rows, tree18_03_rows, tree18_04_rows, tree18_05_rows, tree18_06_rows, tree18_07_rows, tree18_08_rows, tree18_09_rows, tree18_10_rows, tree18_11_rows, tree18_12_rows, seg129542, seg131072, List.append_assoc]

end Zimin.F42.LabelGraph

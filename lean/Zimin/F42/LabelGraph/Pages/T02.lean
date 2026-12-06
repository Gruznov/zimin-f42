import Zimin.F42.LabelTables.Tri02
import Zimin.F42.LabelGraph.Pages.P15
import Zimin.F42.LabelGraph.Pages.P16

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tree02_00_rows : Tri02.s00.cont.map tripleRow =
    r064006 ++ r064128 ++ r064256 := rfl

private theorem tree02_01_rows : Tri02.s01.cont.map tripleRow =
    r064262 ++ r064384 ++ r064512 := rfl

private theorem tree02_02_rows : Tri02.s02.cont.map tripleRow =
    r064518 ++ r064640 ++ r064768 := rfl

private theorem tree02_03_rows : Tri02.s03.cont.map tripleRow =
    r064774 ++ r064896 ++ r065024 := rfl

private theorem tree02_04_rows : Tri02.s04.cont.map tripleRow =
    r065030 ++ r065152 ++ r065280 := rfl

private theorem tree02_05_rows : Tri02.s05.cont.map tripleRow =
    r065286 ++ r065408 ++ r065536 := rfl

private theorem tree02_06_rows : Tri02.s06.cont.map tripleRow =
    r065542 ++ r065664 ++ r065792 := rfl

private theorem tree02_07_rows : Tri02.s07.cont.map tripleRow =
    r065798 ++ r065920 ++ r066048 := rfl

private theorem tree02_08_rows : Tri02.s08.cont.map tripleRow =
    r066054 ++ r066176 ++ r066304 := rfl

private theorem tree02_09_rows : Tri02.s09.cont.map tripleRow =
    r066310 ++ r066432 ++ r066560 := rfl

private theorem tree02_10_rows : Tri02.s10.cont.map tripleRow =
    r066566 ++ r066688 ++ r066816 := rfl

private theorem tree02_11_rows : Tri02.s11.cont.map tripleRow =
    r066822 ++ r066944 ++ r067072 := rfl

private theorem tree02_12_rows : Tri02.s12.cont.map tripleRow =
    r067078 ++ r067200 ++ r067328 := rfl

private theorem tree02_13_rows : Tri02.s13.cont.map tripleRow =
    r067334 ++ r067456 ++ r067584 := rfl

private theorem tree02_14_rows : Tri02.s14.cont.map tripleRow =
    r067590 ++ r067712 ++ r067840 := rfl

private theorem tree02_15_rows : Tri02.s15.cont.map tripleRow =
    r067846 ++ r067968 ++ r068096 := rfl

theorem triples02_rows : Tri02.sub.cont.map tripleRow = seg064006 ++ seg065536 := by
  simp only [Tri02.sub, TTree.cont, List.map_append, tree02_00_rows, tree02_01_rows, tree02_02_rows, tree02_03_rows, tree02_04_rows, tree02_05_rows, tree02_06_rows, tree02_07_rows, tree02_08_rows, tree02_09_rows, tree02_10_rows, tree02_11_rows, tree02_12_rows, tree02_13_rows, tree02_14_rows, tree02_15_rows, seg064006, seg065536, List.append_assoc]

end Zimin.F42.LabelGraph

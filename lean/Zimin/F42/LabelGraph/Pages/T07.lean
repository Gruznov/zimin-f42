import Zimin.F42.LabelTables.Tri07
import Zimin.F42.LabelGraph.Pages.P20
import Zimin.F42.LabelGraph.Pages.P21

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tree07_00_rows : Tri07.s00.cont.map tripleRow =
    r084486 ++ r084608 ++ r084736 := rfl

private theorem tree07_01_rows : Tri07.s01.cont.map tripleRow =
    r084742 ++ r084864 ++ r084992 := rfl

private theorem tree07_02_rows : Tri07.s02.cont.map tripleRow =
    r084998 ++ r085120 ++ r085248 := rfl

private theorem tree07_03_rows : Tri07.s03.cont.map tripleRow =
    r085254 ++ r085376 ++ r085504 := rfl

private theorem tree07_04_rows : Tri07.s04.cont.map tripleRow =
    r085510 ++ r085632 ++ r085760 := rfl

private theorem tree07_05_rows : Tri07.s05.cont.map tripleRow =
    r085766 ++ r085888 ++ r086016 := rfl

private theorem tree07_06_rows : Tri07.s06.cont.map tripleRow =
    r086022 ++ r086144 ++ r086272 := rfl

private theorem tree07_07_rows : Tri07.s07.cont.map tripleRow =
    r086278 ++ r086400 ++ r086528 := rfl

private theorem tree07_08_rows : Tri07.s08.cont.map tripleRow =
    r086534 ++ r086656 ++ r086784 := rfl

private theorem tree07_09_rows : Tri07.s09.cont.map tripleRow =
    r086790 ++ r086912 ++ r087040 := rfl

private theorem tree07_10_rows : Tri07.s10.cont.map tripleRow =
    r087046 ++ r087168 ++ r087296 := rfl

private theorem tree07_11_rows : Tri07.s11.cont.map tripleRow =
    r087302 ++ r087424 ++ r087552 := rfl

private theorem tree07_12_rows : Tri07.s12.cont.map tripleRow =
    r087558 ++ r087680 ++ r087808 := rfl

private theorem tree07_13_rows : Tri07.s13.cont.map tripleRow =
    r087814 ++ r087936 ++ r088064 := rfl

private theorem tree07_14_rows : Tri07.s14.cont.map tripleRow =
    r088070 ++ r088192 ++ r088320 := rfl

private theorem tree07_15_rows : Tri07.s15.cont.map tripleRow =
    r088326 ++ r088448 ++ r088576 := rfl

theorem triples07_rows : Tri07.sub.cont.map tripleRow = seg084486 ++ seg086016 := by
  simp only [Tri07.sub, TTree.cont, List.map_append, tree07_00_rows, tree07_01_rows, tree07_02_rows, tree07_03_rows, tree07_04_rows, tree07_05_rows, tree07_06_rows, tree07_07_rows, tree07_08_rows, tree07_09_rows, tree07_10_rows, tree07_11_rows, tree07_12_rows, tree07_13_rows, tree07_14_rows, tree07_15_rows, seg084486, seg086016, List.append_assoc]

end Zimin.F42.LabelGraph

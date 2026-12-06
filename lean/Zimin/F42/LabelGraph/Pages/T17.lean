import Zimin.F42.LabelTables.Tri17
import Zimin.F42.LabelGraph.Pages.P30
import Zimin.F42.LabelGraph.Pages.P31

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

private theorem tree17_00_rows : Tri17.s00.cont.map tripleRow =
    r125446 ++ r125568 ++ r125696 := rfl

private theorem tree17_01_rows : Tri17.s01.cont.map tripleRow =
    r125702 ++ r125824 ++ r125952 := rfl

private theorem tree17_02_rows : Tri17.s02.cont.map tripleRow =
    r125958 ++ r126080 ++ r126208 := rfl

private theorem tree17_03_rows : Tri17.s03.cont.map tripleRow =
    r126214 ++ r126336 ++ r126464 := rfl

private theorem tree17_04_rows : Tri17.s04.cont.map tripleRow =
    r126470 ++ r126592 ++ r126720 := rfl

private theorem tree17_05_rows : Tri17.s05.cont.map tripleRow =
    r126726 ++ r126848 ++ r126976 := rfl

private theorem tree17_06_rows : Tri17.s06.cont.map tripleRow =
    r126982 ++ r127104 ++ r127232 := rfl

private theorem tree17_07_rows : Tri17.s07.cont.map tripleRow =
    r127238 ++ r127360 ++ r127488 := rfl

private theorem tree17_08_rows : Tri17.s08.cont.map tripleRow =
    r127494 ++ r127616 ++ r127744 := rfl

private theorem tree17_09_rows : Tri17.s09.cont.map tripleRow =
    r127750 ++ r127872 ++ r128000 := rfl

private theorem tree17_10_rows : Tri17.s10.cont.map tripleRow =
    r128006 ++ r128128 ++ r128256 := rfl

private theorem tree17_11_rows : Tri17.s11.cont.map tripleRow =
    r128262 ++ r128384 ++ r128512 := rfl

private theorem tree17_12_rows : Tri17.s12.cont.map tripleRow =
    r128518 ++ r128640 ++ r128768 := rfl

private theorem tree17_13_rows : Tri17.s13.cont.map tripleRow =
    r128774 ++ r128896 ++ r129024 := rfl

private theorem tree17_14_rows : Tri17.s14.cont.map tripleRow =
    r129030 ++ r129152 ++ r129280 := rfl

private theorem tree17_15_rows : Tri17.s15.cont.map tripleRow =
    r129286 ++ r129408 ++ r129536 := rfl

theorem triples17_rows : Tri17.sub.cont.map tripleRow = seg125446 ++ seg126976 := by
  simp only [Tri17.sub, TTree.cont, List.map_append, tree17_00_rows, tree17_01_rows, tree17_02_rows, tree17_03_rows, tree17_04_rows, tree17_05_rows, tree17_06_rows, tree17_07_rows, tree17_08_rows, tree17_09_rows, tree17_10_rows, tree17_11_rows, tree17_12_rows, tree17_13_rows, tree17_14_rows, tree17_15_rows, seg125446, seg126976, List.append_assoc]

end Zimin.F42.LabelGraph

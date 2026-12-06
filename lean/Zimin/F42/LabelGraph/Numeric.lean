import Zimin.Data.Full.Records
import Zimin.F42.LabelGraph.Pages.P00
import Zimin.F42.LabelGraph.Pages.P01
import Zimin.F42.LabelGraph.Pages.P02
import Zimin.F42.LabelGraph.Pages.P03
import Zimin.F42.LabelGraph.Pages.P04
import Zimin.F42.LabelGraph.Pages.P05
import Zimin.F42.LabelGraph.Pages.P06
import Zimin.F42.LabelGraph.Pages.P07
import Zimin.F42.LabelGraph.Pages.P08
import Zimin.F42.LabelGraph.Pages.P09
import Zimin.F42.LabelGraph.Pages.P10
import Zimin.F42.LabelGraph.Pages.P11
import Zimin.F42.LabelGraph.Pages.P12
import Zimin.F42.LabelGraph.Pages.P13
import Zimin.F42.LabelGraph.Pages.T00
import Zimin.F42.LabelGraph.Pages.T01
import Zimin.F42.LabelGraph.Pages.T02
import Zimin.F42.LabelGraph.Pages.T03
import Zimin.F42.LabelGraph.Pages.T04
import Zimin.F42.LabelGraph.Pages.T05
import Zimin.F42.LabelGraph.Pages.T06
import Zimin.F42.LabelGraph.Pages.T07
import Zimin.F42.LabelGraph.Pages.T08
import Zimin.F42.LabelGraph.Pages.T09
import Zimin.F42.LabelGraph.Pages.T10
import Zimin.F42.LabelGraph.Pages.T11
import Zimin.F42.LabelGraph.Pages.T12
import Zimin.F42.LabelGraph.Pages.T13
import Zimin.F42.LabelGraph.Pages.T14
import Zimin.F42.LabelGraph.Pages.T15
import Zimin.F42.LabelGraph.Pages.T16
import Zimin.F42.LabelGraph.Pages.T17
import Zimin.F42.LabelGraph.Pages.T18
import Zimin.F42.LabelGraph.Pages.G
import Zimin.F42.LabelGraph.Pages.Tail

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full Zimin.F42.LabelTables

def blockRows : List Row := seg000000 ++ seg004096 ++ seg008192 ++ seg012288 ++ seg016384 ++ seg020480 ++ seg024576 ++ seg028672 ++ seg032768 ++ seg036864 ++ seg040960 ++ seg045056 ++ seg049152 ++ seg053248

theorem blockRows_length : blockRows.length = 55814 := by
  simp only [blockRows, List.length_append, seg000000_length, seg004096_length, seg008192_length, seg012288_length, seg016384_length, seg020480_length, seg024576_length, seg028672_length, seg032768_length, seg036864_length, seg040960_length, seg045056_length, seg049152_length, seg053248_length, Nat.reduceAdd]

private theorem blocks_ok : blockRows.all blockOK = true := by
  simp only [blockRows, List.all_append, seg000000_block, seg004096_block, seg008192_block, seg012288_block, seg016384_block, seg020480_block, seg024576_block, seg028672_block, seg032768_block, seg036864_block, seg040960_block, seg045056_block, seg049152_block, seg053248_block, Bool.and_true]

theorem blockRows_shape : ∀ r ∈ blockRows, r.src < 3502 ∧ 3502 ≤ r.dst ∧ r.dst < 7004 ∧
    r.src ∈ r.labels ∧ r.dst - 3502 ∈ r.labels :=
  fun r hr => (blockOK_sound (List.all_eq_true.mp blocks_ok r hr)).1

theorem blockRows_labels : ∀ r ∈ blockRows, (∀ k ∈ r.labels, k < 3502) ∧ r.labels.Nodup :=
  fun r hr => (blockOK_sound (List.all_eq_true.mp blocks_ok r hr)).2

theorem numeric_rows : Zimin.Data.Full.arcs.map toRow = blockRows ++ tripList.map tripleRow ++
    (List.range 3502).map (fun t => startRow t (gList.getD t 0)) ++
    (List.range 3502).map (fun t => endRow t (tList.getD t 0)) := by
  simp only [Zimin.Data.Full.arcs, List.map_append, page00_rows, page01_rows, page02_rows, page03_rows, page04_rows, page05_rows, page06_rows, page07_rows, page08_rows, page09_rows, page10_rows, page11_rows, page12_rows, page13_rows, page14_rows, page15_rows, page16_rows, page17_rows, page18_rows, page19_rows, page20_rows, page21_rows, page22_rows, page23_rows, page24_rows, page25_rows, page26_rows, page27_rows, page28_rows, page29_rows, page30_rows, page31_rows, page32_rows, page33_rows, page34_rows, blockRows, tripList, triTree, TTree.cont, triples00_rows, triples01_rows, triples02_rows, triples03_rows, triples04_rows, triples05_rows, triples06_rows, triples07_rows, triples08_rows, triples09_rows, triples10_rows, triples11_rows, triples12_rows, triples13_rows, triples14_rows, triples15_rows, triples16_rows, triples17_rows, triples18_rows, start_rows, end_rows, List.append_assoc]

end Zimin.F42.LabelGraph

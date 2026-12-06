import Zimin.Data.Tables

namespace Zimin.Data.Small
open Zimin.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def arcs_0 : List Arc := [
  ⟨0, 0, 3502, 7, [0]⟩,
  ⟨1, 1, 3503, 0, [1]⟩,
  ⟨2, 1, 3503, 7, [1, 423]⟩,
  ⟨3, 1, 3503, 6, [1, 486]⟩,
  ⟨4, 1, 3503, 5, [1, 549]⟩,
  ⟨5, 1, 3503, 4, [1, 612]⟩,
  ⟨6, 1, 3925, 9, [1, 423]⟩,
  ⟨7, 1, 3988, 8, [1, 486]⟩,
  ⟨8, 1, 4051, 7, [1, 549]⟩,
  ⟨9, 1, 4114, 6, [1, 612]⟩,
  ⟨10, 2, 3504, 0, [2]⟩,
  ⟨11, 2, 3504, 10, [2, 423]⟩,
  ⟨15, 2, 3925, 15, [2, 423]⟩,
  ⟨24, 3, 4179, 19, [3, 677, 1087, 1957]⟩,
  ⟨30, 3, 4715, 20, [3, 687, 1213, 2001]⟩,
  ⟨1324, 63, 6590, 24, [63, 859, 2352, 3088]⟩,
  ⟨9227, 446, 6759, 23, [261, 446, 1761, 3257]⟩,
  ⟨55814, 3502, 0, 1, []⟩,
  ⟨55819, 3502, 5, 4, []⟩,
  ⟨55823, 3502, 9, 4, []⟩,
  ⟨56031, 3502, 217, 4, []⟩,
  ⟨58187, 3505, 0, 11, []⟩,
  ⟨58961, 3536, 130, 17, []⟩,
  ⟨63818, 3685, 3134, 7, []⟩,
  ⟨132830, 7004, 0, 21, []⟩,
  ⟨132833, 7004, 3, 13, []⟩,
  ⟨133089, 7004, 259, 18, []⟩,
  ⟨134365, 7004, 1535, 6, []⟩,
  ⟨135334, 7004, 2504, 7, []⟩,
  ⟨136332, 3502, 7005, 26, []⟩,
  ⟨136591, 3761, 7005, 25, []⟩,
  ⟨136809, 3979, 7005, 25, []⟩
]
private theorem arcs_0_ok : arcs_0.all (fun e => decide (ArcOK d0 d1 cut e)) = true := by decide
def arcs : List Arc := arcs_0
theorem accepted : check d0 d1 cut arcs = true := by
  simp only [check, tables_ok, Bool.true_and, arcs, List.all_append, arcs_0_ok, Bool.and_self]
theorem cut_for_records : ∀ e ∈ arcs, Enters cut e → 1 < slack d0 e ∨ 100000083 < slack d1 e := by
  intro e he hin
  exact checked_cut accepted he hin
end Zimin.Data.Small

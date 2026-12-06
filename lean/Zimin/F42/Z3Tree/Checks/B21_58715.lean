import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_58715`: parents 58715 … 58778

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 58715 58779` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_58715
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨65379, by decide⟩),
  (.live ⟨65380, by decide⟩, .live ⟨65381, by decide⟩),
  (.live ⟨65382, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨65383, by decide⟩, .live ⟨65384, by decide⟩),
  (.live ⟨65385, by decide⟩, .live ⟨65386, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨65387, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,false,true,true,false,false,false], .live ⟨65388, by decide⟩),
  (.live ⟨65389, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨65390, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,false,true,false,false,false], .live ⟨65391, by decide⟩),
  (.live ⟨65392, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨65393, by decide⟩, .live ⟨65394, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨65395, by decide⟩),
  (.live ⟨65396, by decide⟩, .live ⟨65397, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨65398, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨65399, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨65400, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨65401, by decide⟩),
  (.live ⟨65402, by decide⟩, .live ⟨65403, by decide⟩),
  (.live ⟨65404, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨65405, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,false,true,true,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨65406, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨65407, by decide⟩, .live ⟨65408, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨65409, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨65410, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨65411, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨65412, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨65413, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨65414, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨65415, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨65416, by decide⟩, .live ⟨65417, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨65418, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨65419, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨65420, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨65421, by decide⟩),
  (.live ⟨65422, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨65423, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨65424, by decide⟩, .live ⟨65425, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨65426, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨65427, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨65428, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨65429, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨65430, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,false,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,false,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨65431, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨65432, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,true,true]⟩ [false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 58715) (.missing, .missing)
def part0 : List ℕ := [58715, 58716, 58717, 58718, 58719, 58720, 58721, 58722]
def part1 : List ℕ := [58723, 58724, 58725, 58726, 58727, 58728, 58729, 58730]
def part2 : List ℕ := [58731, 58732, 58733, 58734, 58735, 58736, 58737, 58738]
def part3 : List ℕ := [58739, 58740, 58741, 58742, 58743, 58744, 58745, 58746]
def part4 : List ℕ := [58747, 58748, 58749, 58750, 58751, 58752, 58753, 58754]
def part5 : List ℕ := [58755, 58756, 58757, 58758, 58759, 58760, 58761, 58762]
def part6 : List ℕ := [58763, 58764, 58765, 58766, 58767, 58768, 58769, 58770]
def part7 : List ℕ := [58771, 58772, 58773, 58774, 58775, 58776, 58777, 58778]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 58715 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 58715 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 58715 58779 := isem_of_all desc 68187 58715 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_58715

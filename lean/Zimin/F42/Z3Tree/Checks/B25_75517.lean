import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B25_75517`: parents 75517 … 75548

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 77109
(`brOkD desc 77109`), in 8 explicit parts of at most 4 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 77109 75517 75549` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B25_75517
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨76693, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false,true,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨76694, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,true,false,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨76695, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨76696, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨76697, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨76698, by decide⟩, .live ⟨76699, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨76700, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,true,false,false,true,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,false,true,true,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨76701, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨76702, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨76703, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨76704, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 75517) (.missing, .missing)
def part0 : List ℕ := [75517, 75518, 75519, 75520]
def part1 : List ℕ := [75521, 75522, 75523, 75524]
def part2 : List ℕ := [75525, 75526, 75527, 75528]
def part3 : List ℕ := [75529, 75530, 75531, 75532]
def part4 : List ℕ := [75533, 75534, 75535, 75536]
def part5 : List ℕ := [75537, 75538, 75539, 75540]
def part6 : List ℕ := [75541, 75542, 75543, 75544]
def part7 : List ℕ := [75545, 75546, 75547, 75548]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 75517 32 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 77109) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 77109) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 77109) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 77109) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 77109) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 77109) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 77109) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 77109) = true := by decide +kernel
theorem chunk_checked : (List.range' 75517 32).all (brOkD desc 77109) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 77109) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 77109) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 77109) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 77109) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 77109) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 77109) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 77109) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 77109 75517 75549 := isem_of_all desc 77109 75517 32 chunk_checked
end Zimin.F42.Z3Tree.Checks.B25_75517

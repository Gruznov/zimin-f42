import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B25_75805`: parents 75805 … 75836

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 77109
(`brOkD desc 77109`), in 8 explicit parts of at most 4 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 77109 75805 75837` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B25_75805
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨76816, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨76817, by decide⟩, .live ⟨76818, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨76819, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨76820, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨76821, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨76822, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,false,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨76823, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨76824, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,true]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,false,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨76825, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨76826, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,false,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true,false,false,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨76827, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨76828, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.live ⟨76829, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 75805) (.missing, .missing)
def part0 : List ℕ := [75805, 75806, 75807, 75808]
def part1 : List ℕ := [75809, 75810, 75811, 75812]
def part2 : List ℕ := [75813, 75814, 75815, 75816]
def part3 : List ℕ := [75817, 75818, 75819, 75820]
def part4 : List ℕ := [75821, 75822, 75823, 75824]
def part5 : List ℕ := [75825, 75826, 75827, 75828]
def part6 : List ℕ := [75829, 75830, 75831, 75832]
def part7 : List ℕ := [75833, 75834, 75835, 75836]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 75805 32 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 77109) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 77109) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 77109) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 77109) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 77109) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 77109) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 77109) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 77109) = true := by decide +kernel
theorem chunk_checked : (List.range' 75805 32).all (brOkD desc 77109) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 77109) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 77109) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 77109) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 77109) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 77109) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 77109) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 77109) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 77109 75805 75837 := isem_of_all desc 77109 75805 32 chunk_checked
end Zimin.F42.Z3Tree.Checks.B25_75805

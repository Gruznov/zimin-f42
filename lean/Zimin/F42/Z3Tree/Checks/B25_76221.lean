import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B25_76221`: parents 76221 … 76252

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 77109
(`brOkD desc 77109`), in 8 explicit parts of at most 4 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 77109 76221 76253` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B25_76221
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨77002, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨77003, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨77004, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,true,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨77005, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,false,true,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨77006, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨77007, by decide⟩, .live ⟨77008, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨77009, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨77010, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨77011, by decide⟩, .live ⟨77012, by decide⟩),
  (.live ⟨77013, by decide⟩, .live ⟨77014, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,false,true,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨77015, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨77016, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨77017, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,false,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨77018, by decide⟩, .live ⟨77019, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,false,true,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,false,true,false,true,true,true,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 76221) (.missing, .missing)
def part0 : List ℕ := [76221, 76222, 76223, 76224]
def part1 : List ℕ := [76225, 76226, 76227, 76228]
def part2 : List ℕ := [76229, 76230, 76231, 76232]
def part3 : List ℕ := [76233, 76234, 76235, 76236]
def part4 : List ℕ := [76237, 76238, 76239, 76240]
def part5 : List ℕ := [76241, 76242, 76243, 76244]
def part6 : List ℕ := [76245, 76246, 76247, 76248]
def part7 : List ℕ := [76249, 76250, 76251, 76252]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 76221 32 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 77109) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 77109) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 77109) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 77109) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 77109) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 77109) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 77109) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 77109) = true := by decide +kernel
theorem chunk_checked : (List.range' 76221 32).all (brOkD desc 77109) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 77109) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 77109) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 77109) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 77109) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 77109) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 77109) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 77109) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 77109 76221 76253 := isem_of_all desc 77109 76221 32 chunk_checked
end Zimin.F42.Z3Tree.Checks.B25_76221

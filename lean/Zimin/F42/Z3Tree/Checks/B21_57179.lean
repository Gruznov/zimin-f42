import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_57179`: parents 57179 … 57242

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 57179 57243` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_57179
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨64192, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨64193, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨64194, by decide⟩, .live ⟨64195, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,true,true,true,false,false,false,false,true,false], .live ⟨64196, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨64197, by decide⟩, .live ⟨64198, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false,true,false], .live ⟨64199, by decide⟩),
  (.live ⟨64200, by decide⟩, .live ⟨64201, by decide⟩),
  (.live ⟨64202, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨64203, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨64204, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨64205, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨64206, by decide⟩, .live ⟨64207, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨64208, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨64209, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨64210, by decide⟩, .live ⟨64211, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨64212, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨64213, by decide⟩, .live ⟨64214, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,false,true,true,false,true,true,false,false,false,false,true,false], .live ⟨64215, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false,true,false], .live ⟨64216, by decide⟩),
  (.live ⟨64217, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨64218, by decide⟩, .live ⟨64219, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,false,false,true,true,false,true,true,false,true,false], .live ⟨64220, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨64221, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨64222, by decide⟩, .live ⟨64223, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false,true,false], .live ⟨64224, by decide⟩),
  (.live ⟨64225, by decide⟩, .live ⟨64226, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false,true,false], .live ⟨64227, by decide⟩),
  (.live ⟨64228, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨64229, by decide⟩, .live ⟨64230, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨64231, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨64232, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨64233, by decide⟩, .live ⟨64234, by decide⟩),
  (.live ⟨64235, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨64236, by decide⟩, .live ⟨64237, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false,true,false], .live ⟨64238, by decide⟩),
  (.live ⟨64239, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨64240, by decide⟩, .live ⟨64241, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,true,false,false,false,false,true,false], .live ⟨64242, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨64243, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨64244, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨64245, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨64246, by decide⟩, .live ⟨64247, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨64248, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨64249, by decide⟩, .live ⟨64250, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 57179) (.missing, .missing)
def part0 : List ℕ := [57179, 57180, 57181, 57182, 57183, 57184, 57185, 57186]
def part1 : List ℕ := [57187, 57188, 57189, 57190, 57191, 57192, 57193, 57194]
def part2 : List ℕ := [57195, 57196, 57197, 57198, 57199, 57200, 57201, 57202]
def part3 : List ℕ := [57203, 57204, 57205, 57206, 57207, 57208, 57209, 57210]
def part4 : List ℕ := [57211, 57212, 57213, 57214, 57215, 57216, 57217, 57218]
def part5 : List ℕ := [57219, 57220, 57221, 57222, 57223, 57224, 57225, 57226]
def part6 : List ℕ := [57227, 57228, 57229, 57230, 57231, 57232, 57233, 57234]
def part7 : List ℕ := [57235, 57236, 57237, 57238, 57239, 57240, 57241, 57242]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 57179 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 57179 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 57179 57243 := isem_of_all desc 68187 57179 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_57179

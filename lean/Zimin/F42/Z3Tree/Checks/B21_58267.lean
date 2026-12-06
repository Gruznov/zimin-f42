import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_58267`: parents 58267 … 58330

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 58267 58331` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_58267
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨64995, by decide⟩, .live ⟨64996, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,true,false], .live ⟨64997, by decide⟩),
  (.live ⟨64998, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨64999, by decide⟩, .live ⟨65000, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨65001, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,false], .live ⟨65002, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨65003, by decide⟩, .live ⟨65004, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨65005, by decide⟩, .live ⟨65006, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,false,false,false,true,false], .live ⟨65007, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,false,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨65008, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨65009, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨65010, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨65011, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨65012, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨65013, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,false,false]⟩ [false,true,true,false,false,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨65014, by decide⟩, .live ⟨65015, by decide⟩),
  (.live ⟨65016, by decide⟩, .live ⟨65017, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨65018, by decide⟩, .live ⟨65019, by decide⟩),
  (.live ⟨65020, by decide⟩, .live ⟨65021, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true]⟩ [false,true,true,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,false,true,true,true]),
  (.live ⟨65022, by decide⟩, .live ⟨65023, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨65024, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false]⟩ [false,true,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨65025, by decide⟩, .live ⟨65026, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨65027, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨65028, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,false,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨65029, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨65030, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨65031, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨65032, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨65033, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨65034, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨65035, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,false,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨65036, by decide⟩, .live ⟨65037, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨65038, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,false,false,true,false], .live ⟨65039, by decide⟩),
  (.live ⟨65040, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨65041, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨65042, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨65043, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨65044, by decide⟩, .live ⟨65045, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨65046, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 58267) (.missing, .missing)
def part0 : List ℕ := [58267, 58268, 58269, 58270, 58271, 58272, 58273, 58274]
def part1 : List ℕ := [58275, 58276, 58277, 58278, 58279, 58280, 58281, 58282]
def part2 : List ℕ := [58283, 58284, 58285, 58286, 58287, 58288, 58289, 58290]
def part3 : List ℕ := [58291, 58292, 58293, 58294, 58295, 58296, 58297, 58298]
def part4 : List ℕ := [58299, 58300, 58301, 58302, 58303, 58304, 58305, 58306]
def part5 : List ℕ := [58307, 58308, 58309, 58310, 58311, 58312, 58313, 58314]
def part6 : List ℕ := [58315, 58316, 58317, 58318, 58319, 58320, 58321, 58322]
def part7 : List ℕ := [58323, 58324, 58325, 58326, 58327, 58328, 58329, 58330]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 58267 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 58267 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 58267 58331 := isem_of_all desc 68187 58267 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_58267

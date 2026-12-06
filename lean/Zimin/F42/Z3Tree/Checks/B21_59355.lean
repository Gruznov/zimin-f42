import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_59355`: parents 59355 … 59418

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 59355 59419` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_59355
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨65851, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨65852, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨65853, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,false], .live ⟨65854, by decide⟩),
  (.live ⟨65855, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨65856, by decide⟩, .live ⟨65857, by decide⟩),
  (.live ⟨65858, by decide⟩, .live ⟨65859, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨65860, by decide⟩, .live ⟨65861, by decide⟩),
  (.live ⟨65862, by decide⟩, .live ⟨65863, by decide⟩),
  (.live ⟨65864, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨65865, by decide⟩, .live ⟨65866, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,true,true,true,false,false,true]),
  (.live ⟨65867, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨65868, by decide⟩, .live ⟨65869, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,false,true,false,false,true]),
  (.live ⟨65870, by decide⟩, .live ⟨65871, by decide⟩),
  (.live ⟨65872, by decide⟩, .live ⟨65873, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨65874, by decide⟩, .live ⟨65875, by decide⟩),
  (.live ⟨65876, by decide⟩, .live ⟨65877, by decide⟩),
  (.live ⟨65878, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨65879, by decide⟩, .live ⟨65880, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨65881, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨65882, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨65883, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,false,true]⟩ [false,true,true,false,false,false,false,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,false,true,false,false,true]),
  (.live ⟨65884, by decide⟩, .live ⟨65885, by decide⟩),
  (.live ⟨65886, by decide⟩, .live ⟨65887, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨65888, by decide⟩, .live ⟨65889, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,false,true,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨65890, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨65891, by decide⟩, .live ⟨65892, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨65893, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,false,true,false]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨65894, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,false,true]⟩ [false,true,true,false,false,false,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨65895, by decide⟩, .live ⟨65896, by decide⟩),
  (.live ⟨65897, by decide⟩, .live ⟨65898, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨65899, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨65900, by decide⟩, .live ⟨65901, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨65902, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨65903, by decide⟩, .live ⟨65904, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨65905, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨65906, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨65907, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,false,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,false,false,false,true,true,false], .live ⟨65908, by decide⟩),
  (.live ⟨65909, by decide⟩, .live ⟨65910, by decide⟩),
  (.live ⟨65911, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨65912, by decide⟩, .live ⟨65913, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 59355) (.missing, .missing)
def part0 : List ℕ := [59355, 59356, 59357, 59358, 59359, 59360, 59361, 59362]
def part1 : List ℕ := [59363, 59364, 59365, 59366, 59367, 59368, 59369, 59370]
def part2 : List ℕ := [59371, 59372, 59373, 59374, 59375, 59376, 59377, 59378]
def part3 : List ℕ := [59379, 59380, 59381, 59382, 59383, 59384, 59385, 59386]
def part4 : List ℕ := [59387, 59388, 59389, 59390, 59391, 59392, 59393, 59394]
def part5 : List ℕ := [59395, 59396, 59397, 59398, 59399, 59400, 59401, 59402]
def part6 : List ℕ := [59403, 59404, 59405, 59406, 59407, 59408, 59409, 59410]
def part7 : List ℕ := [59411, 59412, 59413, 59414, 59415, 59416, 59417, 59418]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 59355 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 59355 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 59355 59419 := isem_of_all desc 68187 59355 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_59355

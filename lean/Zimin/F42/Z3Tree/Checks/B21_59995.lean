import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_59995`: parents 59995 … 60058

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 59995 60059` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_59995
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨66331, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨66332, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨66333, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨66334, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,false,false,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨66335, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨66336, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨66337, by decide⟩),
  (.live ⟨66338, by decide⟩, .live ⟨66339, by decide⟩),
  (.live ⟨66340, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false]⟩ [true,false,false,true,true,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨66341, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨66342, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨66343, by decide⟩),
  (.live ⟨66344, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨66345, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨66346, by decide⟩),
  (.live ⟨66347, by decide⟩, .live ⟨66348, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨66349, by decide⟩),
  (.live ⟨66350, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,true,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨66351, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨66352, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨66353, by decide⟩, .live ⟨66354, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.live ⟨66355, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨66356, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨66357, by decide⟩),
  (.live ⟨66358, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨66359, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,false,false,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨66360, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨66361, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨66362, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨66363, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨66364, by decide⟩, .live ⟨66365, by decide⟩),
  (.live ⟨66366, by decide⟩, .live ⟨66367, by decide⟩),
  (.live ⟨66368, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨66369, by decide⟩),
  (.live ⟨66370, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨66371, by decide⟩, .live ⟨66372, by decide⟩),
  (.live ⟨66373, by decide⟩, .live ⟨66374, by decide⟩),
  (.live ⟨66375, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,true,false], .live ⟨66376, by decide⟩),
  (.live ⟨66377, by decide⟩, .live ⟨66378, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,false,true,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨66379, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨66380, by decide⟩, .live ⟨66381, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 59995) (.missing, .missing)
def part0 : List ℕ := [59995, 59996, 59997, 59998, 59999, 60000, 60001, 60002]
def part1 : List ℕ := [60003, 60004, 60005, 60006, 60007, 60008, 60009, 60010]
def part2 : List ℕ := [60011, 60012, 60013, 60014, 60015, 60016, 60017, 60018]
def part3 : List ℕ := [60019, 60020, 60021, 60022, 60023, 60024, 60025, 60026]
def part4 : List ℕ := [60027, 60028, 60029, 60030, 60031, 60032, 60033, 60034]
def part5 : List ℕ := [60035, 60036, 60037, 60038, 60039, 60040, 60041, 60042]
def part6 : List ℕ := [60043, 60044, 60045, 60046, 60047, 60048, 60049, 60050]
def part7 : List ℕ := [60051, 60052, 60053, 60054, 60055, 60056, 60057, 60058]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 59995 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 59995 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 59995 60059 := isem_of_all desc 68187 59995 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_59995

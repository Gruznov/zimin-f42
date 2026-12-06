import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_58395`: parents 58395 … 58458

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 58395 58459` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_58395
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,false], .live ⟨65107, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨65108, by decide⟩),
  (.live ⟨65109, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨65110, by decide⟩, .live ⟨65111, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨65112, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨65113, by decide⟩),
  (.live ⟨65114, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,true,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,true,true,false,false,false], .live ⟨65115, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false]⟩ [false,true,false,true,true,false,true,true,false,false,true,false], .live ⟨65116, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨65117, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true]⟩ [false,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,false,true,false,true,true,true]),
  (.live ⟨65118, by decide⟩, .live ⟨65119, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨65120, by decide⟩, .live ⟨65121, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨65122, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false]⟩ [false,true,true,false,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,true,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,false,false,false], .live ⟨65123, by decide⟩),
  (.live ⟨65124, by decide⟩, .live ⟨65125, by decide⟩),
  (.live ⟨65126, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false,true,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,true]),
  (.live ⟨65127, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,false,true,false], .live ⟨65128, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨65129, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨65130, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨65131, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,true,true,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,false,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,true]⟩ [false,true,true,false,false,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,false,false,true,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨65132, by decide⟩, .live ⟨65133, by decide⟩),
  (.live ⟨65134, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨65135, by decide⟩, .live ⟨65136, by decide⟩),
  (.live ⟨65137, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,true,false,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨65138, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨65139, by decide⟩, .live ⟨65140, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨65141, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨65142, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨65143, by decide⟩, .live ⟨65144, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,false,true,false], .live ⟨65145, by decide⟩),
  (.live ⟨65146, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨65147, by decide⟩, .live ⟨65148, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,true,false], .live ⟨65149, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨65150, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨65151, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨65152, by decide⟩, .live ⟨65153, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,false,false,true,false], .live ⟨65154, by decide⟩),
  (.live ⟨65155, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,false,true]⟩ [true,false,false,true,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨65156, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,false], .live ⟨65157, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,true,true,false,false,false,false,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 58395) (.missing, .missing)
def part0 : List ℕ := [58395, 58396, 58397, 58398, 58399, 58400, 58401, 58402]
def part1 : List ℕ := [58403, 58404, 58405, 58406, 58407, 58408, 58409, 58410]
def part2 : List ℕ := [58411, 58412, 58413, 58414, 58415, 58416, 58417, 58418]
def part3 : List ℕ := [58419, 58420, 58421, 58422, 58423, 58424, 58425, 58426]
def part4 : List ℕ := [58427, 58428, 58429, 58430, 58431, 58432, 58433, 58434]
def part5 : List ℕ := [58435, 58436, 58437, 58438, 58439, 58440, 58441, 58442]
def part6 : List ℕ := [58443, 58444, 58445, 58446, 58447, 58448, 58449, 58450]
def part7 : List ℕ := [58451, 58452, 58453, 58454, 58455, 58456, 58457, 58458]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 58395 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 58395 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 58395 58459 := isem_of_all desc 68187 58395 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_58395

import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_60379`: parents 60379 … 60442

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 60379 60443` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_60379
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨66675, by decide⟩, .live ⟨66676, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,true,false,false,true,false,false,false], .live ⟨66677, by decide⟩),
  (.live ⟨66678, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨66679, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨66680, by decide⟩),
  (.live ⟨66681, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨66682, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨66683, by decide⟩, .live ⟨66684, by decide⟩),
  (.live ⟨66685, by decide⟩, .live ⟨66686, by decide⟩),
  (.live ⟨66687, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨66688, by decide⟩, .live ⟨66689, by decide⟩),
  (.live ⟨66690, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨66691, by decide⟩),
  (.live ⟨66692, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨66693, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,true]),
  (.live ⟨66694, by decide⟩, .live ⟨66695, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,true,true,false,false,false], .live ⟨66696, by decide⟩),
  (.live ⟨66697, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨66698, by decide⟩, .live ⟨66699, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨66700, by decide⟩),
  (.live ⟨66701, by decide⟩, .live ⟨66702, by decide⟩),
  (.live ⟨66703, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨66704, by decide⟩),
  (.live ⟨66705, by decide⟩, .live ⟨66706, by decide⟩),
  (.live ⟨66707, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨66708, by decide⟩, .live ⟨66709, by decide⟩),
  (.live ⟨66710, by decide⟩, .live ⟨66711, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨66712, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,false,true,true,false,false,false], .live ⟨66713, by decide⟩),
  (.live ⟨66714, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨66715, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,false,true,false,false,false], .live ⟨66716, by decide⟩),
  (.live ⟨66717, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨66718, by decide⟩, .live ⟨66719, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨66720, by decide⟩),
  (.live ⟨66721, by decide⟩, .live ⟨66722, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨66723, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨66724, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨66725, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨66726, by decide⟩),
  (.live ⟨66727, by decide⟩, .live ⟨66728, by decide⟩),
  (.live ⟨66729, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨66730, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,false,true,true,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨66731, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨66732, by decide⟩, .live ⟨66733, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨66734, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨66735, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨66736, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 60379) (.missing, .missing)
def part0 : List ℕ := [60379, 60380, 60381, 60382, 60383, 60384, 60385, 60386]
def part1 : List ℕ := [60387, 60388, 60389, 60390, 60391, 60392, 60393, 60394]
def part2 : List ℕ := [60395, 60396, 60397, 60398, 60399, 60400, 60401, 60402]
def part3 : List ℕ := [60403, 60404, 60405, 60406, 60407, 60408, 60409, 60410]
def part4 : List ℕ := [60411, 60412, 60413, 60414, 60415, 60416, 60417, 60418]
def part5 : List ℕ := [60419, 60420, 60421, 60422, 60423, 60424, 60425, 60426]
def part6 : List ℕ := [60427, 60428, 60429, 60430, 60431, 60432, 60433, 60434]
def part7 : List ℕ := [60435, 60436, 60437, 60438, 60439, 60440, 60441, 60442]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 60379 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 60379 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 60379 60443 := isem_of_all desc 68187 60379 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_60379

import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B22_66691`: parents 66691 … 66754

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 72391
(`brOkD desc 72391`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 72391 66691 66755` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B22_66691
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨71329, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,true,false,false,true,true,false,false,false], .live ⟨71330, by decide⟩),
  (.live ⟨71331, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨71332, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨71333, by decide⟩, .live ⟨71334, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,true,false,false,true,false,false,false], .live ⟨71335, by decide⟩),
  (.live ⟨71336, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨71337, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨71338, by decide⟩),
  (.live ⟨71339, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨71340, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨71341, by decide⟩, .live ⟨71342, by decide⟩),
  (.live ⟨71343, by decide⟩, .live ⟨71344, by decide⟩),
  (.live ⟨71345, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨71346, by decide⟩, .live ⟨71347, by decide⟩),
  (.live ⟨71348, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨71349, by decide⟩),
  (.live ⟨71350, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨71351, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,true]),
  (.live ⟨71352, by decide⟩, .live ⟨71353, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,false,true,true,false,false,false], .live ⟨71354, by decide⟩),
  (.live ⟨71355, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨71356, by decide⟩, .live ⟨71357, by decide⟩),
  (.live ⟨71358, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨71359, by decide⟩, .live ⟨71360, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨71361, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨71362, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨71363, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,true,true,false,true,false], .live ⟨71364, by decide⟩),
  (.live ⟨71365, by decide⟩, .live ⟨71366, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨71367, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨71368, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨71369, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨71370, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨71371, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨71372, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨71373, by decide⟩, .live ⟨71374, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨71375, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨71376, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨71377, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨71378, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨71379, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨71380, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨71381, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨71382, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 66691) (.missing, .missing)
def part0 : List ℕ := [66691, 66692, 66693, 66694, 66695, 66696, 66697, 66698]
def part1 : List ℕ := [66699, 66700, 66701, 66702, 66703, 66704, 66705, 66706]
def part2 : List ℕ := [66707, 66708, 66709, 66710, 66711, 66712, 66713, 66714]
def part3 : List ℕ := [66715, 66716, 66717, 66718, 66719, 66720, 66721, 66722]
def part4 : List ℕ := [66723, 66724, 66725, 66726, 66727, 66728, 66729, 66730]
def part5 : List ℕ := [66731, 66732, 66733, 66734, 66735, 66736, 66737, 66738]
def part6 : List ℕ := [66739, 66740, 66741, 66742, 66743, 66744, 66745, 66746]
def part7 : List ℕ := [66747, 66748, 66749, 66750, 66751, 66752, 66753, 66754]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 66691 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 72391) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 72391) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 72391) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 72391) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 72391) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 72391) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 72391) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 72391) = true := by decide +kernel
theorem chunk_checked : (List.range' 66691 64).all (brOkD desc 72391) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 72391) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 72391) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 72391) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 72391) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 72391) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 72391) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 72391) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 72391 66691 66755 := isem_of_all desc 72391 66691 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B22_66691

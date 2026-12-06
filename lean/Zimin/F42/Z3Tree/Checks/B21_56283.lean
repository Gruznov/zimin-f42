import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_56283`: parents 56283 … 56346

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 56283 56347` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_56283
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨63437, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨63438, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨63439, by decide⟩, .live ⟨63440, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,true,false], .live ⟨63441, by decide⟩),
  (.live ⟨63442, by decide⟩, .live ⟨63443, by decide⟩),
  (.live ⟨63444, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨63445, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨63446, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨63447, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨63448, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨63449, by decide⟩, .live ⟨63450, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨63451, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,true,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨63452, by decide⟩, .live ⟨63453, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨63454, by decide⟩),
  (.live ⟨63455, by decide⟩, .live ⟨63456, by decide⟩),
  (.live ⟨63457, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨63458, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨63459, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨63460, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨63461, by decide⟩, .live ⟨63462, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨63463, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨63464, by decide⟩),
  (.live ⟨63465, by decide⟩, .live ⟨63466, by decide⟩),
  (.live ⟨63467, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨63468, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨63469, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨63470, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨63471, by decide⟩, .live ⟨63472, by decide⟩),
  (.live ⟨63473, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨63474, by decide⟩),
  (.live ⟨63475, by decide⟩, .live ⟨63476, by decide⟩),
  (.live ⟨63477, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.live ⟨63478, by decide⟩, .live ⟨63479, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨63480, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨63481, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨63482, by decide⟩, .live ⟨63483, by decide⟩),
  (.live ⟨63484, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨63485, by decide⟩),
  (.live ⟨63486, by decide⟩, .live ⟨63487, by decide⟩),
  (.live ⟨63488, by decide⟩, .live ⟨63489, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨63490, by decide⟩),
  (.live ⟨63491, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨63492, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,false,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨63493, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false,false,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨63494, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨63495, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨63496, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨63497, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,true,false,false,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 56283) (.missing, .missing)
def part0 : List ℕ := [56283, 56284, 56285, 56286, 56287, 56288, 56289, 56290]
def part1 : List ℕ := [56291, 56292, 56293, 56294, 56295, 56296, 56297, 56298]
def part2 : List ℕ := [56299, 56300, 56301, 56302, 56303, 56304, 56305, 56306]
def part3 : List ℕ := [56307, 56308, 56309, 56310, 56311, 56312, 56313, 56314]
def part4 : List ℕ := [56315, 56316, 56317, 56318, 56319, 56320, 56321, 56322]
def part5 : List ℕ := [56323, 56324, 56325, 56326, 56327, 56328, 56329, 56330]
def part6 : List ℕ := [56331, 56332, 56333, 56334, 56335, 56336, 56337, 56338]
def part7 : List ℕ := [56339, 56340, 56341, 56342, 56343, 56344, 56345, 56346]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 56283 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 56283 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 56283 56347 := isem_of_all desc 68187 56283 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_56283

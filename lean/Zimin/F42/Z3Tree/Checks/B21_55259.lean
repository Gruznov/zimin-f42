import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_55259`: parents 55259 … 55322

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 55259 55323` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_55259
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨62587, by decide⟩, .live ⟨62588, by decide⟩),
  (.live ⟨62589, by decide⟩, .live ⟨62590, by decide⟩),
  (.live ⟨62591, by decide⟩, .live ⟨62592, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨62593, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨62594, by decide⟩, .live ⟨62595, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨62596, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨62597, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨62598, by decide⟩, .live ⟨62599, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,true,true,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,false,true,true,false,true,true,true,false,false,true,false], .live ⟨62600, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false], .live ⟨62601, by decide⟩),
  (.live ⟨62602, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨62603, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,false,true,true,true,true,true,true,false,false,true,false], .live ⟨62604, by decide⟩),
  (.live ⟨62605, by decide⟩, .live ⟨62606, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false,true,true,false,true,false], .live ⟨62607, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,false], .live ⟨62608, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,false,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,true,true,false,true,true,false,false,true,false], .live ⟨62609, by decide⟩),
  (.live ⟨62610, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨62611, by decide⟩, .live ⟨62612, by decide⟩),
  (.live ⟨62613, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨62614, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨62615, by decide⟩),
  (.live ⟨62616, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨62617, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨62618, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨62619, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,true,false], .live ⟨62620, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false,false,true,false], .live ⟨62621, by decide⟩),
  (.live ⟨62622, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,false,true,true,false,false,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true,false], .live ⟨62623, by decide⟩),
  (.live ⟨62624, by decide⟩, .live ⟨62625, by decide⟩),
  (.live ⟨62626, by decide⟩, .live ⟨62627, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨62628, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨62629, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨62630, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨62631, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,true,true,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,true,false], .live ⟨62632, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false], .live ⟨62633, by decide⟩),
  (.live ⟨62634, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,true,false], .live ⟨62635, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨62636, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨62637, by decide⟩, .live ⟨62638, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false,true,true,false,true,false], .live ⟨62639, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,true,true,false,false,false], .live ⟨62640, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,true,false], .live ⟨62641, by decide⟩),
  (.live ⟨62642, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨62643, by decide⟩, .live ⟨62644, by decide⟩),
  (.live ⟨62645, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 55259) (.missing, .missing)
def part0 : List ℕ := [55259, 55260, 55261, 55262, 55263, 55264, 55265, 55266]
def part1 : List ℕ := [55267, 55268, 55269, 55270, 55271, 55272, 55273, 55274]
def part2 : List ℕ := [55275, 55276, 55277, 55278, 55279, 55280, 55281, 55282]
def part3 : List ℕ := [55283, 55284, 55285, 55286, 55287, 55288, 55289, 55290]
def part4 : List ℕ := [55291, 55292, 55293, 55294, 55295, 55296, 55297, 55298]
def part5 : List ℕ := [55299, 55300, 55301, 55302, 55303, 55304, 55305, 55306]
def part6 : List ℕ := [55307, 55308, 55309, 55310, 55311, 55312, 55313, 55314]
def part7 : List ℕ := [55315, 55316, 55317, 55318, 55319, 55320, 55321, 55322]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 55259 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 55259 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 55259 55323 := isem_of_all desc 68187 55259 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_55259

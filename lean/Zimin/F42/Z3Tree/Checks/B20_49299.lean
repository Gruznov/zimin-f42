import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_49299`: parents 49299 … 49362

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 49299 49363` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_49299
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨57486, by decide⟩, .live ⟨57487, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,false], .live ⟨57488, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true,false], .live ⟨57489, by decide⟩),
  (.live ⟨57490, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨57491, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨57492, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨57493, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨57494, by decide⟩, .live ⟨57495, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨57496, by decide⟩),
  (.live ⟨57497, by decide⟩, .live ⟨57498, by decide⟩),
  (.live ⟨57499, by decide⟩, .live ⟨57500, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨57501, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨57502, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false,false,true,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,false,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨57503, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨57504, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨57505, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false,true,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,false], .live ⟨57506, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,true,false,false,false], .live ⟨57507, by decide⟩),
  (.live ⟨57508, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,false], .live ⟨57509, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨57510, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨57511, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,false,true,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,false,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.live ⟨57512, by decide⟩, .live ⟨57513, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨57514, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,true,false,false,false], .live ⟨57515, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨57516, by decide⟩),
  (.live ⟨57517, by decide⟩, .live ⟨57518, by decide⟩),
  (.live ⟨57519, by decide⟩, .live ⟨57520, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,false,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false]⟩ [true,true,true,false,false,true,false,true,true,true]),
  (.live ⟨57521, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,true,false,false,false], .live ⟨57522, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,false], .live ⟨57523, by decide⟩),
  (.live ⟨57524, by decide⟩, .live ⟨57525, by decide⟩),
  (.live ⟨57526, by decide⟩, .live ⟨57527, by decide⟩),
  (.live ⟨57528, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,true,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,false,true,false,false,true,true,true]⟩ [false,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨57529, by decide⟩),
  (.live ⟨57530, by decide⟩, .live ⟨57531, by decide⟩),
  (.live ⟨57532, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨57533, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,false,true,true,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,true,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨57534, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,true,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,false], .live ⟨57535, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false], .live ⟨57536, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 49299) (.missing, .missing)
def part0 : List ℕ := [49299, 49300, 49301, 49302, 49303, 49304, 49305, 49306]
def part1 : List ℕ := [49307, 49308, 49309, 49310, 49311, 49312, 49313, 49314]
def part2 : List ℕ := [49315, 49316, 49317, 49318, 49319, 49320, 49321, 49322]
def part3 : List ℕ := [49323, 49324, 49325, 49326, 49327, 49328, 49329, 49330]
def part4 : List ℕ := [49331, 49332, 49333, 49334, 49335, 49336, 49337, 49338]
def part5 : List ℕ := [49339, 49340, 49341, 49342, 49343, 49344, 49345, 49346]
def part6 : List ℕ := [49347, 49348, 49349, 49350, 49351, 49352, 49353, 49354]
def part7 : List ℕ := [49355, 49356, 49357, 49358, 49359, 49360, 49361, 49362]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 49299 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 49299 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 49299 49363 := isem_of_all desc 62275 49299 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_49299

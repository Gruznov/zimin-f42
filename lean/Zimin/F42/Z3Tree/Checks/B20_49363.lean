import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_49363`: parents 49363 … 49426

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 49363 49427` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_49363
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,false,false,true,false,false,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,false,false,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨57537, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨57538, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,false,true,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,false,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.live ⟨57539, by decide⟩, .live ⟨57540, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨57541, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,true,false,false,false], .live ⟨57542, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨57543, by decide⟩),
  (.live ⟨57544, by decide⟩, .live ⟨57545, by decide⟩),
  (.live ⟨57546, by decide⟩, .live ⟨57547, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,true,false,false,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false]⟩ [true,true,true,false,false,true,false,true,true,true]),
  (.live ⟨57548, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,true,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,false], .live ⟨57549, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,false,false,true,false,false,true,true,true,true]⟩ [false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,true,false], .live ⟨57550, by decide⟩),
  (.live ⟨57551, by decide⟩, .live ⟨57552, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,false,true,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,false,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,false], .live ⟨57553, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,false,false,true,false,false,true]⟩ [false,true,true,false,false,false,false,true,true,true,true,false,false,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨57554, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨57555, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,false,true,false,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.live ⟨57556, by decide⟩, .live ⟨57557, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨57558, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,false,true,false,false,false], .live ⟨57559, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨57560, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,false,false,true,false,false,true,true,true,true,true]⟩ [false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨57561, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,false,true,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,true,true,false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨57562, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,true,false,false,true,false,true]⟩ [false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨57563, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,true,false,true,false,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false,false,false,true,true,true,true,true]⟩ [false,true,true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨57564, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false,false,true,true,true,true,true,true]⟩ [false,true,true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,true,false], .live ⟨57565, by decide⟩),
  (.live ⟨57566, by decide⟩, .live ⟨57567, by decide⟩),
  (.live ⟨57568, by decide⟩, .live ⟨57569, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false,false,false,true,true,true]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,true,false], .live ⟨57570, by decide⟩),
  (.live ⟨57571, by decide⟩, .live ⟨57572, by decide⟩),
  (.live ⟨57573, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 49363) (.missing, .missing)
def part0 : List ℕ := [49363, 49364, 49365, 49366, 49367, 49368, 49369, 49370]
def part1 : List ℕ := [49371, 49372, 49373, 49374, 49375, 49376, 49377, 49378]
def part2 : List ℕ := [49379, 49380, 49381, 49382, 49383, 49384, 49385, 49386]
def part3 : List ℕ := [49387, 49388, 49389, 49390, 49391, 49392, 49393, 49394]
def part4 : List ℕ := [49395, 49396, 49397, 49398, 49399, 49400, 49401, 49402]
def part5 : List ℕ := [49403, 49404, 49405, 49406, 49407, 49408, 49409, 49410]
def part6 : List ℕ := [49411, 49412, 49413, 49414, 49415, 49416, 49417, 49418]
def part7 : List ℕ := [49419, 49420, 49421, 49422, 49423, 49424, 49425, 49426]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 49363 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 49363 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 49363 49427 := isem_of_all desc 62275 49363 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_49363

import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_49171`: parents 49171 … 49234

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 49171 49235` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_49171
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,false,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨57377, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨57378, by decide⟩),
  (.live ⟨57379, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨57380, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨57381, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨57382, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨57383, by decide⟩, .live ⟨57384, by decide⟩),
  (.live ⟨57385, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨57386, by decide⟩, .live ⟨57387, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨57388, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨57389, by decide⟩, .live ⟨57390, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨57391, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨57392, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨57393, by decide⟩, .live ⟨57394, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false,true,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false,true,false], .live ⟨57395, by decide⟩),
  (.live ⟨57396, by decide⟩, .live ⟨57397, by decide⟩),
  (.live ⟨57398, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨57399, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨57400, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨57401, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨57402, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨57403, by decide⟩, .live ⟨57404, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨57405, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨57406, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨57407, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨57408, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨57409, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨57410, by decide⟩, .live ⟨57411, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,false], .live ⟨57412, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true,false], .live ⟨57413, by decide⟩),
  (.live ⟨57414, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨57415, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨57416, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨57417, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨57418, by decide⟩, .live ⟨57419, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨57420, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true,false], .live ⟨57421, by decide⟩),
  (.live ⟨57422, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨57423, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨57424, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨57425, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨57426, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨57427, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨57428, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true,false], .live ⟨57429, by decide⟩),
  (.live ⟨57430, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨57431, by decide⟩, .live ⟨57432, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨57433, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨57434, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨57435, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 49171) (.missing, .missing)
def part0 : List ℕ := [49171, 49172, 49173, 49174, 49175, 49176, 49177, 49178]
def part1 : List ℕ := [49179, 49180, 49181, 49182, 49183, 49184, 49185, 49186]
def part2 : List ℕ := [49187, 49188, 49189, 49190, 49191, 49192, 49193, 49194]
def part3 : List ℕ := [49195, 49196, 49197, 49198, 49199, 49200, 49201, 49202]
def part4 : List ℕ := [49203, 49204, 49205, 49206, 49207, 49208, 49209, 49210]
def part5 : List ℕ := [49211, 49212, 49213, 49214, 49215, 49216, 49217, 49218]
def part6 : List ℕ := [49219, 49220, 49221, 49222, 49223, 49224, 49225, 49226]
def part7 : List ℕ := [49227, 49228, 49229, 49230, 49231, 49232, 49233, 49234]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 49171 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 49171 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 49171 49235 := isem_of_all desc 62275 49171 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_49171

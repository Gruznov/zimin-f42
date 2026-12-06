import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_47251`: parents 47251 … 47314

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 47251 47315` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_47251
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨55619, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨55620, by decide⟩),
  (.live ⟨55621, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨55622, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true,true,false,false,true,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨55623, by decide⟩, .live ⟨55624, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨55625, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨55626, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨55627, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨55628, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨55629, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨55630, by decide⟩, .live ⟨55631, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨55632, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨55633, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨55634, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨55635, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨55636, by decide⟩),
  (.live ⟨55637, by decide⟩, .live ⟨55638, by decide⟩),
  (.live ⟨55639, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,false,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨55640, by decide⟩, .live ⟨55641, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨55642, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,false,false,false,false,false,true,false], .live ⟨55643, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨55644, by decide⟩, .live ⟨55645, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,false,false,false,false,true,false], .live ⟨55646, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨55647, by decide⟩, .live ⟨55648, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false,true,false], .live ⟨55649, by decide⟩),
  (.live ⟨55650, by decide⟩, .live ⟨55651, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨55652, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨55653, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨55654, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨55655, by decide⟩),
  (.live ⟨55656, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨55657, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true,true,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,false,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨55658, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨55659, by decide⟩),
  (.live ⟨55660, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨55661, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨55662, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨55663, by decide⟩),
  (.live ⟨55664, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨55665, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨55666, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨55667, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨55668, by decide⟩),
  (.live ⟨55669, by decide⟩, .live ⟨55670, by decide⟩),
  (.live ⟨55671, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨55672, by decide⟩, .live ⟨55673, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨55674, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨55675, by decide⟩, .live ⟨55676, by decide⟩),
  (.live ⟨55677, by decide⟩, .live ⟨55678, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 47251) (.missing, .missing)
def part0 : List ℕ := [47251, 47252, 47253, 47254, 47255, 47256, 47257, 47258]
def part1 : List ℕ := [47259, 47260, 47261, 47262, 47263, 47264, 47265, 47266]
def part2 : List ℕ := [47267, 47268, 47269, 47270, 47271, 47272, 47273, 47274]
def part3 : List ℕ := [47275, 47276, 47277, 47278, 47279, 47280, 47281, 47282]
def part4 : List ℕ := [47283, 47284, 47285, 47286, 47287, 47288, 47289, 47290]
def part5 : List ℕ := [47291, 47292, 47293, 47294, 47295, 47296, 47297, 47298]
def part6 : List ℕ := [47299, 47300, 47301, 47302, 47303, 47304, 47305, 47306]
def part7 : List ℕ := [47307, 47308, 47309, 47310, 47311, 47312, 47313, 47314]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 47251 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 47251 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 47251 47315 := isem_of_all desc 62275 47251 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_47251

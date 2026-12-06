import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_51411`: parents 51411 … 51474

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 51411 51475` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_51411
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,false,true,false,true,true,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨59291, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,true,true,false,false,false,false,false,true]⟩ [true,false,false,true,false,true,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨59292, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨59293, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,true,true,true,false,false,false,false,true]⟩ [true,false,false,true,false,true,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨59294, by decide⟩),
  (.live ⟨59295, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨59296, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,true,true,true,true,false,false,false,true]⟩ [true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨59297, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨59298, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨59299, by decide⟩, .live ⟨59300, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨59301, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨59302, by decide⟩, .live ⟨59303, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨59304, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨59305, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨59306, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨59307, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨59308, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨59309, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨59310, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true,true,true,false,false,false,false,false,true]⟩ [true,false,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,false,true,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨59311, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨59312, by decide⟩, .live ⟨59313, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨59314, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨59315, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨59316, by decide⟩, .live ⟨59317, by decide⟩),
  (.live ⟨59318, by decide⟩, .live ⟨59319, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,false,true,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨59320, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨59321, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨59322, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,false,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨59323, by decide⟩, .live ⟨59324, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,false,true,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨59325, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,true,true,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨59326, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,true,false,true]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,false,true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true,true,true,false,true,false]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false,false,false,true,true,true]⟩ [false,true,true,false,false,true,false,false,false,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,false,true,false], .live ⟨59327, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 51411) (.missing, .missing)
def part0 : List ℕ := [51411, 51412, 51413, 51414, 51415, 51416, 51417, 51418]
def part1 : List ℕ := [51419, 51420, 51421, 51422, 51423, 51424, 51425, 51426]
def part2 : List ℕ := [51427, 51428, 51429, 51430, 51431, 51432, 51433, 51434]
def part3 : List ℕ := [51435, 51436, 51437, 51438, 51439, 51440, 51441, 51442]
def part4 : List ℕ := [51443, 51444, 51445, 51446, 51447, 51448, 51449, 51450]
def part5 : List ℕ := [51451, 51452, 51453, 51454, 51455, 51456, 51457, 51458]
def part6 : List ℕ := [51459, 51460, 51461, 51462, 51463, 51464, 51465, 51466]
def part7 : List ℕ := [51467, 51468, 51469, 51470, 51471, 51472, 51473, 51474]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 51411 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 51411 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 51411 51475 := isem_of_all desc 62275 51411 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_51411

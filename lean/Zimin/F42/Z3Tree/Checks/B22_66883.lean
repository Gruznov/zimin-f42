import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B22_66883`: parents 66883 … 66946

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 72391
(`brOkD desc 72391`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 72391 66883 66947` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B22_66883
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨71469, by decide⟩, .live ⟨71470, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨71471, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,true,false]⟩ [true,false,false,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨71472, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,true]⟩ [false,true,true,false,false,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true,true,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false]⟩ [true,false,false,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨71473, by decide⟩, .live ⟨71474, by decide⟩),
  (.live ⟨71475, by decide⟩, .live ⟨71476, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨71477, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,false,false,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨71478, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨71479, by decide⟩, .live ⟨71480, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨71481, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨71482, by decide⟩, .live ⟨71483, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,true,false,false,false], .live ⟨71484, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,false,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,false,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨71485, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨71486, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.live ⟨71487, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨71488, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨71489, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨71490, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true]⟩ [false,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true,false,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨71491, by decide⟩, .live ⟨71492, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨71493, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨71494, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨71495, by decide⟩, .live ⟨71496, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨71497, by decide⟩),
  (.live ⟨71498, by decide⟩, .live ⟨71499, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨71500, by decide⟩),
  (.live ⟨71501, by decide⟩, .live ⟨71502, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false]⟩ [true,false,false,true,true,false,true,true,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.live ⟨71503, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨71504, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,false,false], .live ⟨71505, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨71506, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 66883) (.missing, .missing)
def part0 : List ℕ := [66883, 66884, 66885, 66886, 66887, 66888, 66889, 66890]
def part1 : List ℕ := [66891, 66892, 66893, 66894, 66895, 66896, 66897, 66898]
def part2 : List ℕ := [66899, 66900, 66901, 66902, 66903, 66904, 66905, 66906]
def part3 : List ℕ := [66907, 66908, 66909, 66910, 66911, 66912, 66913, 66914]
def part4 : List ℕ := [66915, 66916, 66917, 66918, 66919, 66920, 66921, 66922]
def part5 : List ℕ := [66923, 66924, 66925, 66926, 66927, 66928, 66929, 66930]
def part6 : List ℕ := [66931, 66932, 66933, 66934, 66935, 66936, 66937, 66938]
def part7 : List ℕ := [66939, 66940, 66941, 66942, 66943, 66944, 66945, 66946]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 66883 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 72391) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 72391) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 72391) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 72391) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 72391) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 72391) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 72391) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 72391) = true := by decide +kernel
theorem chunk_checked : (List.range' 66883 64).all (brOkD desc 72391) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 72391) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 72391) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 72391) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 72391) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 72391) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 72391) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 72391) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 72391 66883 66947 := isem_of_all desc 72391 66883 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B22_66883

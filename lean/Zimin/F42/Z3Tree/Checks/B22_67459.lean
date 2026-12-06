import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B22_67459`: parents 67459 … 67522

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 72391
(`brOkD desc 72391`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 72391 67459 67523` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B22_67459
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨71882, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨71883, by decide⟩, .live ⟨71884, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨71885, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨71886, by decide⟩, .live ⟨71887, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨71888, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨71889, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨71890, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨71891, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨71892, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨71893, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨71894, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨71895, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨71896, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨71897, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨71898, by decide⟩),
  (.live ⟨71899, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨71900, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨71901, by decide⟩, .live ⟨71902, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨71903, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨71904, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨71905, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨71906, by decide⟩),
  (.live ⟨71907, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨71908, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,false,false,true,true,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨71909, by decide⟩, .live ⟨71910, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨71911, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨71912, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨71913, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨71914, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨71915, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨71916, by decide⟩, .live ⟨71917, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨71918, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨71919, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨71920, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨71921, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨71922, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨71923, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨71924, by decide⟩),
  (.live ⟨71925, by decide⟩, .live ⟨71926, by decide⟩),
  (.live ⟨71927, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨71928, by decide⟩, .live ⟨71929, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨71930, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨71931, by decide⟩, .live ⟨71932, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨71933, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨71934, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨71935, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 67459) (.missing, .missing)
def part0 : List ℕ := [67459, 67460, 67461, 67462, 67463, 67464, 67465, 67466]
def part1 : List ℕ := [67467, 67468, 67469, 67470, 67471, 67472, 67473, 67474]
def part2 : List ℕ := [67475, 67476, 67477, 67478, 67479, 67480, 67481, 67482]
def part3 : List ℕ := [67483, 67484, 67485, 67486, 67487, 67488, 67489, 67490]
def part4 : List ℕ := [67491, 67492, 67493, 67494, 67495, 67496, 67497, 67498]
def part5 : List ℕ := [67499, 67500, 67501, 67502, 67503, 67504, 67505, 67506]
def part6 : List ℕ := [67507, 67508, 67509, 67510, 67511, 67512, 67513, 67514]
def part7 : List ℕ := [67515, 67516, 67517, 67518, 67519, 67520, 67521, 67522]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 67459 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 72391) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 72391) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 72391) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 72391) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 72391) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 72391) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 72391) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 72391) = true := by decide +kernel
theorem chunk_checked : (List.range' 67459 64).all (brOkD desc 72391) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 72391) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 72391) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 72391) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 72391) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 72391) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 72391) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 72391) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 72391 67459 67523 := isem_of_all desc 72391 67459 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B22_67459

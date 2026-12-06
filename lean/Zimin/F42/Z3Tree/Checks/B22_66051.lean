import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B22_66051`: parents 66051 … 66114

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 72391
(`brOkD desc 72391`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 72391 66051 66115` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B22_66051
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨70844, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨70845, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨70846, by decide⟩, .live ⟨70847, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨70848, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨70849, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨70850, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨70851, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨70852, by decide⟩, .live ⟨70853, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨70854, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨70855, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨70856, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨70857, by decide⟩),
  (.live ⟨70858, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨70859, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,false,false,true,true,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨70860, by decide⟩, .live ⟨70861, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨70862, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨70863, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨70864, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨70865, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨70866, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨70867, by decide⟩, .live ⟨70868, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨70869, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨70870, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨70871, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨70872, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨70873, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨70874, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨70875, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨70876, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨70877, by decide⟩, .live ⟨70878, by decide⟩),
  (.live ⟨70879, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨70880, by decide⟩, .live ⟨70881, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨70882, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨70883, by decide⟩, .live ⟨70884, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨70885, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨70886, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨70887, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨70888, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨70889, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨70890, by decide⟩, .live ⟨70891, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨70892, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨70893, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 66051) (.missing, .missing)
def part0 : List ℕ := [66051, 66052, 66053, 66054, 66055, 66056, 66057, 66058]
def part1 : List ℕ := [66059, 66060, 66061, 66062, 66063, 66064, 66065, 66066]
def part2 : List ℕ := [66067, 66068, 66069, 66070, 66071, 66072, 66073, 66074]
def part3 : List ℕ := [66075, 66076, 66077, 66078, 66079, 66080, 66081, 66082]
def part4 : List ℕ := [66083, 66084, 66085, 66086, 66087, 66088, 66089, 66090]
def part5 : List ℕ := [66091, 66092, 66093, 66094, 66095, 66096, 66097, 66098]
def part6 : List ℕ := [66099, 66100, 66101, 66102, 66103, 66104, 66105, 66106]
def part7 : List ℕ := [66107, 66108, 66109, 66110, 66111, 66112, 66113, 66114]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 66051 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 72391) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 72391) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 72391) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 72391) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 72391) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 72391) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 72391) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 72391) = true := by decide +kernel
theorem chunk_checked : (List.range' 66051 64).all (brOkD desc 72391) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 72391) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 72391) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 72391) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 72391) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 72391) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 72391) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 72391) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 72391 66051 66115 := isem_of_all desc 72391 66051 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B22_66051

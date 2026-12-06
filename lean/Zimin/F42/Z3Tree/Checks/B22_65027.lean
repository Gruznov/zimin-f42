import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B22_65027`: parents 65027 … 65090

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 72391
(`brOkD desc 72391`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 72391 65027 65091` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B22_65027
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [true,false,true,false,false,false,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨70129, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨70130, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨70131, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨70132, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨70133, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨70134, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,true,false,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨70135, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨70136, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨70137, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨70138, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨70139, by decide⟩, .live ⟨70140, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,true,false], .live ⟨70141, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨70142, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨70143, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨70144, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨70145, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨70146, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,true,false,false,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨70147, by decide⟩, .live ⟨70148, by decide⟩),
  (.live ⟨70149, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨70150, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨70151, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨70152, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨70153, by decide⟩, .live ⟨70154, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨70155, by decide⟩),
  (.live ⟨70156, by decide⟩, .live ⟨70157, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨70158, by decide⟩),
  (.live ⟨70159, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨70160, by decide⟩, .live ⟨70161, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,false], .live ⟨70162, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨70163, by decide⟩),
  (.live ⟨70164, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .live ⟨70165, by decide⟩),
  (.live ⟨70166, by decide⟩, .live ⟨70167, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨70168, by decide⟩),
  (.live ⟨70169, by decide⟩, .live ⟨70170, by decide⟩),
  (.live ⟨70171, by decide⟩, .live ⟨70172, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,false,false,true,false,false,false], .live ⟨70173, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨70174, by decide⟩),
  (.live ⟨70175, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,false], .live ⟨70176, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨70177, by decide⟩),
  (.live ⟨70178, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨70179, by decide⟩, .live ⟨70180, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 65027) (.missing, .missing)
def part0 : List ℕ := [65027, 65028, 65029, 65030, 65031, 65032, 65033, 65034]
def part1 : List ℕ := [65035, 65036, 65037, 65038, 65039, 65040, 65041, 65042]
def part2 : List ℕ := [65043, 65044, 65045, 65046, 65047, 65048, 65049, 65050]
def part3 : List ℕ := [65051, 65052, 65053, 65054, 65055, 65056, 65057, 65058]
def part4 : List ℕ := [65059, 65060, 65061, 65062, 65063, 65064, 65065, 65066]
def part5 : List ℕ := [65067, 65068, 65069, 65070, 65071, 65072, 65073, 65074]
def part6 : List ℕ := [65075, 65076, 65077, 65078, 65079, 65080, 65081, 65082]
def part7 : List ℕ := [65083, 65084, 65085, 65086, 65087, 65088, 65089, 65090]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 65027 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 72391) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 72391) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 72391) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 72391) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 72391) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 72391) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 72391) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 72391) = true := by decide +kernel
theorem chunk_checked : (List.range' 65027 64).all (brOkD desc 72391) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 72391) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 72391) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 72391) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 72391) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 72391) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 72391) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 72391) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 72391 65027 65091 := isem_of_all desc 72391 65027 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B22_65027

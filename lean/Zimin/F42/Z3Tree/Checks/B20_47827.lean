import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_47827`: parents 47827 … 47890

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 47827 47891` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_47827
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨56145, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨56146, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨56147, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨56148, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨56149, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨56150, by decide⟩, .live ⟨56151, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨56152, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨56153, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨56154, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨56155, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,true,false], .live ⟨56156, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨56157, by decide⟩, .live ⟨56158, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,true,false], .live ⟨56159, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,true,true,true,true,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨56160, by decide⟩, .live ⟨56161, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,true,false], .live ⟨56162, by decide⟩),
  (.live ⟨56163, by decide⟩, .live ⟨56164, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨56165, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨56166, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨56167, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨56168, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨56169, by decide⟩),
  (.live ⟨56170, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨56171, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,false,false,false,true,true,true,false]⟩ [false,true,true,false,true,false,true,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨56172, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨56173, by decide⟩),
  (.live ⟨56174, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,true,false,true,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨56175, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨56176, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,true,false,true,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨56177, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨56178, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,false,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨56179, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨56180, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,true,false,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨56181, by decide⟩, .live ⟨56182, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨56183, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,true,true,true,true,true,false,false]⟩ [false,true,true,false,true,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨56184, by decide⟩, .live ⟨56185, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨56186, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨56187, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨56188, by decide⟩),
  (.live ⟨56189, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨56190, by decide⟩, .live ⟨56191, by decide⟩),
  (.live ⟨56192, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨56193, by decide⟩, .live ⟨56194, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨56195, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 47827) (.missing, .missing)
def part0 : List ℕ := [47827, 47828, 47829, 47830, 47831, 47832, 47833, 47834]
def part1 : List ℕ := [47835, 47836, 47837, 47838, 47839, 47840, 47841, 47842]
def part2 : List ℕ := [47843, 47844, 47845, 47846, 47847, 47848, 47849, 47850]
def part3 : List ℕ := [47851, 47852, 47853, 47854, 47855, 47856, 47857, 47858]
def part4 : List ℕ := [47859, 47860, 47861, 47862, 47863, 47864, 47865, 47866]
def part5 : List ℕ := [47867, 47868, 47869, 47870, 47871, 47872, 47873, 47874]
def part6 : List ℕ := [47875, 47876, 47877, 47878, 47879, 47880, 47881, 47882]
def part7 : List ℕ := [47883, 47884, 47885, 47886, 47887, 47888, 47889, 47890]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 47827 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 47827 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 47827 47891 := isem_of_all desc 62275 47827 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_47827

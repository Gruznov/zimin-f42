import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_55835`: parents 55835 … 55898

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 55835 55899` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_55835
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨63078, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,true,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,false,true,false,false,true,true,true]⟩ [false,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨63079, by decide⟩),
  (.live ⟨63080, by decide⟩, .live ⟨63081, by decide⟩),
  (.live ⟨63082, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨63083, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,false,true,true,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,true,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨63084, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,true,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,false], .live ⟨63085, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false], .live ⟨63086, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,false,false,true,false,false,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,false,false,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨63087, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨63088, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,false,true,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,false,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.live ⟨63089, by decide⟩, .live ⟨63090, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨63091, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,true,false,false,false], .live ⟨63092, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨63093, by decide⟩),
  (.live ⟨63094, by decide⟩, .live ⟨63095, by decide⟩),
  (.live ⟨63096, by decide⟩, .live ⟨63097, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,true,false,false,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false]⟩ [true,true,true,false,false,true,false,true,true,true]),
  (.live ⟨63098, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,true,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,false], .live ⟨63099, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,false,false,true,false,false,true,true,true,true]⟩ [false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,true,false], .live ⟨63100, by decide⟩),
  (.live ⟨63101, by decide⟩, .live ⟨63102, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,false,true,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,false,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,false], .live ⟨63103, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,false,false,true,false,false,true]⟩ [false,true,true,false,false,false,false,true,true,true,true,false,false,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨63104, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨63105, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,false,true,false,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.live ⟨63106, by decide⟩, .live ⟨63107, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨63108, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,false,true,false,false,false], .live ⟨63109, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨63110, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,false,false,true,false,false,true,true,true,true,true]⟩ [false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨63111, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,false,true,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,true,true,false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨63112, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 55835) (.missing, .missing)
def part0 : List ℕ := [55835, 55836, 55837, 55838, 55839, 55840, 55841, 55842]
def part1 : List ℕ := [55843, 55844, 55845, 55846, 55847, 55848, 55849, 55850]
def part2 : List ℕ := [55851, 55852, 55853, 55854, 55855, 55856, 55857, 55858]
def part3 : List ℕ := [55859, 55860, 55861, 55862, 55863, 55864, 55865, 55866]
def part4 : List ℕ := [55867, 55868, 55869, 55870, 55871, 55872, 55873, 55874]
def part5 : List ℕ := [55875, 55876, 55877, 55878, 55879, 55880, 55881, 55882]
def part6 : List ℕ := [55883, 55884, 55885, 55886, 55887, 55888, 55889, 55890]
def part7 : List ℕ := [55891, 55892, 55893, 55894, 55895, 55896, 55897, 55898]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 55835 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 55835 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 55835 55899 := isem_of_all desc 68187 55835 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_55835

import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_60827`: parents 60827 … 60890

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 60827 60891` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_60827
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨67046, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,false,true,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,true,false], .live ⟨67047, by decide⟩),
  (.live ⟨67048, by decide⟩, .live ⟨67049, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨67050, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨67051, by decide⟩, .live ⟨67052, by decide⟩),
  (.live ⟨67053, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨67054, by decide⟩, .live ⟨67055, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨67056, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨67057, by decide⟩, .live ⟨67058, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨67059, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨67060, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨67061, by decide⟩, .live ⟨67062, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,true,true,true,false,false,false,false,true,false], .live ⟨67063, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨67064, by decide⟩, .live ⟨67065, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false,true,false], .live ⟨67066, by decide⟩),
  (.live ⟨67067, by decide⟩, .live ⟨67068, by decide⟩),
  (.live ⟨67069, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨67070, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨67071, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨67072, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨67073, by decide⟩, .live ⟨67074, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨67075, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨67076, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨67077, by decide⟩, .live ⟨67078, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨67079, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨67080, by decide⟩, .live ⟨67081, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,false,true,true,false,true,true,false,false,false,false,true,false], .live ⟨67082, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false,true,false], .live ⟨67083, by decide⟩),
  (.live ⟨67084, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨67085, by decide⟩, .live ⟨67086, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,false,false,true,true,false,true,true,false,true,false], .live ⟨67087, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨67088, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨67089, by decide⟩, .live ⟨67090, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false,true,false], .live ⟨67091, by decide⟩),
  (.live ⟨67092, by decide⟩, .live ⟨67093, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false,true,false], .live ⟨67094, by decide⟩),
  (.live ⟨67095, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨67096, by decide⟩, .live ⟨67097, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨67098, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨67099, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨67100, by decide⟩, .live ⟨67101, by decide⟩),
  (.live ⟨67102, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨67103, by decide⟩, .live ⟨67104, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 60827) (.missing, .missing)
def part0 : List ℕ := [60827, 60828, 60829, 60830, 60831, 60832, 60833, 60834]
def part1 : List ℕ := [60835, 60836, 60837, 60838, 60839, 60840, 60841, 60842]
def part2 : List ℕ := [60843, 60844, 60845, 60846, 60847, 60848, 60849, 60850]
def part3 : List ℕ := [60851, 60852, 60853, 60854, 60855, 60856, 60857, 60858]
def part4 : List ℕ := [60859, 60860, 60861, 60862, 60863, 60864, 60865, 60866]
def part5 : List ℕ := [60867, 60868, 60869, 60870, 60871, 60872, 60873, 60874]
def part6 : List ℕ := [60875, 60876, 60877, 60878, 60879, 60880, 60881, 60882]
def part7 : List ℕ := [60883, 60884, 60885, 60886, 60887, 60888, 60889, 60890]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 60827 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 60827 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 60827 60891 := isem_of_all desc 68187 60827 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_60827

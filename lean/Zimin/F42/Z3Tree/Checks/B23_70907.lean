import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B23_70907`: parents 70907 … 70970

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 75037
(`brOkD desc 75037`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 75037 70907 70971` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B23_70907
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨74083, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨74084, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨74085, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨74086, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨74087, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨74088, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨74089, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨74090, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨74091, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨74092, by decide⟩, .live ⟨74093, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨74094, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨74095, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨74096, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨74097, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨74098, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨74099, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨74100, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨74101, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨74102, by decide⟩, .live ⟨74103, by decide⟩),
  (.live ⟨74104, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨74105, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨74106, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨74107, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨74108, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨74109, by decide⟩, .live ⟨74110, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨74111, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨74112, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨74113, by decide⟩, .live ⟨74114, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,false], .live ⟨74115, by decide⟩),
  (.live ⟨74116, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨74117, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨74118, by decide⟩, .live ⟨74119, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 70907) (.missing, .missing)
def part0 : List ℕ := [70907, 70908, 70909, 70910, 70911, 70912, 70913, 70914]
def part1 : List ℕ := [70915, 70916, 70917, 70918, 70919, 70920, 70921, 70922]
def part2 : List ℕ := [70923, 70924, 70925, 70926, 70927, 70928, 70929, 70930]
def part3 : List ℕ := [70931, 70932, 70933, 70934, 70935, 70936, 70937, 70938]
def part4 : List ℕ := [70939, 70940, 70941, 70942, 70943, 70944, 70945, 70946]
def part5 : List ℕ := [70947, 70948, 70949, 70950, 70951, 70952, 70953, 70954]
def part6 : List ℕ := [70955, 70956, 70957, 70958, 70959, 70960, 70961, 70962]
def part7 : List ℕ := [70963, 70964, 70965, 70966, 70967, 70968, 70969, 70970]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 70907 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 75037) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 75037) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 75037) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 75037) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 75037) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 75037) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 75037) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 75037) = true := by decide +kernel
theorem chunk_checked : (List.range' 70907 64).all (brOkD desc 75037) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 75037) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 75037) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 75037) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 75037) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 75037) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 75037) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 75037) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 75037 70907 70971 := isem_of_all desc 75037 70907 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B23_70907

import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B22_63939`: parents 63939 … 64002

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 72391
(`brOkD desc 72391`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 72391 63939 64003` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B22_63939
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨69389, by decide⟩, .live ⟨69390, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,false,false,true,false,false,false], .live ⟨69391, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨69392, by decide⟩),
  (.live ⟨69393, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,false], .live ⟨69394, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨69395, by decide⟩),
  (.live ⟨69396, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨69397, by decide⟩, .live ⟨69398, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨69399, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨69400, by decide⟩),
  (.live ⟨69401, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,true,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,true,true,false,false,false], .live ⟨69402, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false]⟩ [false,true,false,true,true,false,true,true,false,false,true,false], .live ⟨69403, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨69404, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true]⟩ [false,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,false,true,false,true,true,true]),
  (.live ⟨69405, by decide⟩, .live ⟨69406, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨69407, by decide⟩, .live ⟨69408, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨69409, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false]⟩ [false,true,true,false,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,true,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,false,false,false], .live ⟨69410, by decide⟩),
  (.live ⟨69411, by decide⟩, .live ⟨69412, by decide⟩),
  (.live ⟨69413, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false,true,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true,true]),
  (.live ⟨69414, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,false,true,false], .live ⟨69415, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨69416, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨69417, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨69418, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,true,true,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,false,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,true]⟩ [false,true,true,false,false,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,false,false,true,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨69419, by decide⟩, .live ⟨69420, by decide⟩),
  (.live ⟨69421, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨69422, by decide⟩, .live ⟨69423, by decide⟩),
  (.live ⟨69424, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,true,false,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨69425, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨69426, by decide⟩, .live ⟨69427, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨69428, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨69429, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨69430, by decide⟩, .live ⟨69431, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,false,true,false], .live ⟨69432, by decide⟩),
  (.live ⟨69433, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨69434, by decide⟩, .live ⟨69435, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,true,false], .live ⟨69436, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨69437, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨69438, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨69439, by decide⟩, .live ⟨69440, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,false,false,true,false], .live ⟨69441, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 63939) (.missing, .missing)
def part0 : List ℕ := [63939, 63940, 63941, 63942, 63943, 63944, 63945, 63946]
def part1 : List ℕ := [63947, 63948, 63949, 63950, 63951, 63952, 63953, 63954]
def part2 : List ℕ := [63955, 63956, 63957, 63958, 63959, 63960, 63961, 63962]
def part3 : List ℕ := [63963, 63964, 63965, 63966, 63967, 63968, 63969, 63970]
def part4 : List ℕ := [63971, 63972, 63973, 63974, 63975, 63976, 63977, 63978]
def part5 : List ℕ := [63979, 63980, 63981, 63982, 63983, 63984, 63985, 63986]
def part6 : List ℕ := [63987, 63988, 63989, 63990, 63991, 63992, 63993, 63994]
def part7 : List ℕ := [63995, 63996, 63997, 63998, 63999, 64000, 64001, 64002]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 63939 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 72391) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 72391) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 72391) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 72391) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 72391) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 72391) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 72391) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 72391) = true := by decide +kernel
theorem chunk_checked : (List.range' 63939 64).all (brOkD desc 72391) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 72391) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 72391) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 72391) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 72391) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 72391) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 72391) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 72391) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 72391 63939 64003 := isem_of_all desc 72391 63939 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B22_63939

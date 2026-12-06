import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B22_62915`: parents 62915 … 62978

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 72391
(`brOkD desc 72391`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 72391 62915 62979` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B22_62915
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨68626, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨68627, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨68628, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨68629, by decide⟩, .live ⟨68630, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨68631, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨68632, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨68633, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨68634, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨68635, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨68636, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨68637, by decide⟩, .live ⟨68638, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨68639, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨68640, by decide⟩, .live ⟨68641, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨68642, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨68643, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨68644, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨68645, by decide⟩, .live ⟨68646, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false,false,true,false], .live ⟨68647, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨68648, by decide⟩, .live ⟨68649, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false,true,true,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨68650, by decide⟩),
  (.live ⟨68651, by decide⟩, .live ⟨68652, by decide⟩),
  (.live ⟨68653, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨68654, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨68655, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨68656, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨68657, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨68658, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨68659, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨68660, by decide⟩, .live ⟨68661, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨68662, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨68663, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨68664, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨68665, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨68666, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨68667, by decide⟩, .live ⟨68668, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,false], .live ⟨68669, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true,false], .live ⟨68670, by decide⟩),
  (.live ⟨68671, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨68672, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨68673, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨68674, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨68675, by decide⟩, .live ⟨68676, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨68677, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true,false], .live ⟨68678, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 62915) (.missing, .missing)
def part0 : List ℕ := [62915, 62916, 62917, 62918, 62919, 62920, 62921, 62922]
def part1 : List ℕ := [62923, 62924, 62925, 62926, 62927, 62928, 62929, 62930]
def part2 : List ℕ := [62931, 62932, 62933, 62934, 62935, 62936, 62937, 62938]
def part3 : List ℕ := [62939, 62940, 62941, 62942, 62943, 62944, 62945, 62946]
def part4 : List ℕ := [62947, 62948, 62949, 62950, 62951, 62952, 62953, 62954]
def part5 : List ℕ := [62955, 62956, 62957, 62958, 62959, 62960, 62961, 62962]
def part6 : List ℕ := [62963, 62964, 62965, 62966, 62967, 62968, 62969, 62970]
def part7 : List ℕ := [62971, 62972, 62973, 62974, 62975, 62976, 62977, 62978]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 62915 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 72391) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 72391) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 72391) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 72391) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 72391) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 72391) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 72391) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 72391) = true := by decide +kernel
theorem chunk_checked : (List.range' 62915 64).all (brOkD desc 72391) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 72391) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 72391) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 72391) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 72391) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 72391) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 72391) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 72391) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 72391 62915 62979 := isem_of_all desc 72391 62915 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B22_62915

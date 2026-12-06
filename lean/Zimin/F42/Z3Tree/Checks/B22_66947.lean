import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B22_66947`: parents 66947 … 67010

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 72391
(`brOkD desc 72391`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 72391 66947 67011` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B22_66947
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨71507, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,true,false,false,false], .live ⟨71508, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,false,true,true,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨71509, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨71510, by decide⟩, .live ⟨71511, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨71512, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨71513, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false,true,false], .live ⟨71514, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,false,true,true,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨71515, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨71516, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,true,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨71517, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨71518, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,false,true,true,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨71519, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true,true,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨71520, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,false,true,true,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true,true,true,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨71521, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨71522, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨71523, by decide⟩, .live ⟨71524, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,true,true,false,true,false], .live ⟨71525, by decide⟩),
  (.live ⟨71526, by decide⟩, .live ⟨71527, by decide⟩),
  (.live ⟨71528, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨71529, by decide⟩),
  (.live ⟨71530, by decide⟩, .live ⟨71531, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨71532, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨71533, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨71534, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨71535, by decide⟩),
  (.live ⟨71536, by decide⟩, .live ⟨71537, by decide⟩),
  (.live ⟨71538, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨71539, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨71540, by decide⟩, .live ⟨71541, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨71542, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨71543, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨71544, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,true,true,false,true,false], .live ⟨71545, by decide⟩),
  (.live ⟨71546, by decide⟩, .live ⟨71547, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,false,true,true,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨71548, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨71549, by decide⟩, .live ⟨71550, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨71551, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨71552, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,true,true,true,true,false,true,true,false,true,false], .live ⟨71553, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨71554, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨71555, by decide⟩, .live ⟨71556, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 66947) (.missing, .missing)
def part0 : List ℕ := [66947, 66948, 66949, 66950, 66951, 66952, 66953, 66954]
def part1 : List ℕ := [66955, 66956, 66957, 66958, 66959, 66960, 66961, 66962]
def part2 : List ℕ := [66963, 66964, 66965, 66966, 66967, 66968, 66969, 66970]
def part3 : List ℕ := [66971, 66972, 66973, 66974, 66975, 66976, 66977, 66978]
def part4 : List ℕ := [66979, 66980, 66981, 66982, 66983, 66984, 66985, 66986]
def part5 : List ℕ := [66987, 66988, 66989, 66990, 66991, 66992, 66993, 66994]
def part6 : List ℕ := [66995, 66996, 66997, 66998, 66999, 67000, 67001, 67002]
def part7 : List ℕ := [67003, 67004, 67005, 67006, 67007, 67008, 67009, 67010]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 66947 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 72391) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 72391) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 72391) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 72391) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 72391) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 72391) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 72391) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 72391) = true := by decide +kernel
theorem chunk_checked : (List.range' 66947 64).all (brOkD desc 72391) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 72391) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 72391) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 72391) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 72391) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 72391) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 72391) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 72391) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 72391 66947 67011 := isem_of_all desc 72391 66947 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B22_66947

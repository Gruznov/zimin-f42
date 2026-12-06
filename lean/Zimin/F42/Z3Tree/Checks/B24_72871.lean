import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B24_72871`: parents 72871 … 72902

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 76469
(`brOkD desc 76469`), in 8 explicit parts of at most 4 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 76469 72871 72903` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B24_72871
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨75294, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨75295, by decide⟩, .live ⟨75296, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨75297, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨75298, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨75299, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨75300, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨75301, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨75302, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨75303, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨75304, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨75305, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨75306, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨75307, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨75308, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨75309, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 72871) (.missing, .missing)
def part0 : List ℕ := [72871, 72872, 72873, 72874]
def part1 : List ℕ := [72875, 72876, 72877, 72878]
def part2 : List ℕ := [72879, 72880, 72881, 72882]
def part3 : List ℕ := [72883, 72884, 72885, 72886]
def part4 : List ℕ := [72887, 72888, 72889, 72890]
def part5 : List ℕ := [72891, 72892, 72893, 72894]
def part6 : List ℕ := [72895, 72896, 72897, 72898]
def part7 : List ℕ := [72899, 72900, 72901, 72902]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 72871 32 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 76469) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 76469) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 76469) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 76469) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 76469) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 76469) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 76469) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 76469) = true := by decide +kernel
theorem chunk_checked : (List.range' 72871 32).all (brOkD desc 76469) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 76469) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 76469) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 76469) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 76469) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 76469) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 76469) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 76469) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 76469 72871 72903 := isem_of_all desc 76469 72871 32 chunk_checked
end Zimin.F42.Z3Tree.Checks.B24_72871

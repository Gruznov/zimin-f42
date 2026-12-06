import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B24_74439`: parents 74439 … 74470

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 76469
(`brOkD desc 76469`), in 8 explicit parts of at most 4 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 76469 74439 74471` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B24_74439
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨76146, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨76147, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true]⟩ [false,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨76148, by decide⟩, .live ⟨76149, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨76150, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨76151, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨76152, by decide⟩, .live ⟨76153, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨76154, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨76155, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨76156, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨76157, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,false,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨76158, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨76159, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,true]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,false,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨76160, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨76161, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,false,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 74439) (.missing, .missing)
def part0 : List ℕ := [74439, 74440, 74441, 74442]
def part1 : List ℕ := [74443, 74444, 74445, 74446]
def part2 : List ℕ := [74447, 74448, 74449, 74450]
def part3 : List ℕ := [74451, 74452, 74453, 74454]
def part4 : List ℕ := [74455, 74456, 74457, 74458]
def part5 : List ℕ := [74459, 74460, 74461, 74462]
def part6 : List ℕ := [74463, 74464, 74465, 74466]
def part7 : List ℕ := [74467, 74468, 74469, 74470]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 74439 32 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 76469) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 76469) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 76469) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 76469) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 76469) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 76469) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 76469) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 76469) = true := by decide +kernel
theorem chunk_checked : (List.range' 74439 32).all (brOkD desc 76469) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 76469) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 76469) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 76469) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 76469) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 76469) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 76469) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 76469) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 76469 74439 74471 := isem_of_all desc 76469 74439 32 chunk_checked
end Zimin.F42.Z3Tree.Checks.B24_74439

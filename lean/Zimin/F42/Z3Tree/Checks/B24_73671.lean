import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B24_73671`: parents 73671 … 73702

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 76469
(`brOkD desc 76469`), in 8 explicit parts of at most 4 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 76469 73671 73703` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B24_73671
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨75728, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,true,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,true,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨75729, by decide⟩, .live ⟨75730, by decide⟩),
  (.live ⟨75731, by decide⟩, .live ⟨75732, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true]⟩ [false,true,true,false,false,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false,false,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨75733, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,false,true]⟩ [false,true,true,false,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨75734, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨75735, by decide⟩, .live ⟨75736, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨75737, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,true,false,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨75738, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨75739, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,true,false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨75740, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨75741, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨75742, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨75743, by decide⟩, .live ⟨75744, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨75745, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false,true,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 73671) (.missing, .missing)
def part0 : List ℕ := [73671, 73672, 73673, 73674]
def part1 : List ℕ := [73675, 73676, 73677, 73678]
def part2 : List ℕ := [73679, 73680, 73681, 73682]
def part3 : List ℕ := [73683, 73684, 73685, 73686]
def part4 : List ℕ := [73687, 73688, 73689, 73690]
def part5 : List ℕ := [73691, 73692, 73693, 73694]
def part6 : List ℕ := [73695, 73696, 73697, 73698]
def part7 : List ℕ := [73699, 73700, 73701, 73702]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 73671 32 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 76469) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 76469) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 76469) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 76469) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 76469) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 76469) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 76469) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 76469) = true := by decide +kernel
theorem chunk_checked : (List.range' 73671 32).all (brOkD desc 76469) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 76469) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 76469) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 76469) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 76469) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 76469) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 76469) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 76469) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 76469 73671 73703 := isem_of_all desc 76469 73671 32 chunk_checked
end Zimin.F42.Z3Tree.Checks.B24_73671

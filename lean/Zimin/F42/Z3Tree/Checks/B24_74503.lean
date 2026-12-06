import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B24_74503`: parents 74503 … 74534

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 76469
(`brOkD desc 76469`), in 8 explicit parts of at most 4 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 76469 74503 74535` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B24_74503
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨76181, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false,true,false], .live ⟨76182, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,false,true,true,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨76183, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨76184, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨76185, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨76186, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,false,true,true,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨76187, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true,true,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨76188, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨76189, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨76190, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨76191, by decide⟩, .live ⟨76192, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨76193, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨76194, by decide⟩, .live ⟨76195, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨76196, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨76197, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨76198, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨76199, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨76200, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨76201, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 74503) (.missing, .missing)
def part0 : List ℕ := [74503, 74504, 74505, 74506]
def part1 : List ℕ := [74507, 74508, 74509, 74510]
def part2 : List ℕ := [74511, 74512, 74513, 74514]
def part3 : List ℕ := [74515, 74516, 74517, 74518]
def part4 : List ℕ := [74519, 74520, 74521, 74522]
def part5 : List ℕ := [74523, 74524, 74525, 74526]
def part6 : List ℕ := [74527, 74528, 74529, 74530]
def part7 : List ℕ := [74531, 74532, 74533, 74534]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 74503 32 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 76469) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 76469) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 76469) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 76469) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 76469) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 76469) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 76469) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 76469) = true := by decide +kernel
theorem chunk_checked : (List.range' 74503 32).all (brOkD desc 76469) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 76469) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 76469) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 76469) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 76469) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 76469) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 76469) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 76469) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 76469 74503 74535 := isem_of_all desc 76469 74503 32 chunk_checked
end Zimin.F42.Z3Tree.Checks.B24_74503

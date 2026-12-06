import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_61147`: parents 61147 … 61210

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 61147 61211` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_61147
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [true,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨67322, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨67323, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨67324, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨67325, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨67326, by decide⟩, .live ⟨67327, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨67328, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨67329, by decide⟩, .live ⟨67330, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨67331, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨67332, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨67333, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨67334, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨67335, by decide⟩, .live ⟨67336, by decide⟩),
  (.live ⟨67337, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true,true,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨67338, by decide⟩),
  (.live ⟨67339, by decide⟩, .live ⟨67340, by decide⟩),
  (.live ⟨67341, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true,true,true,false,false,false]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨67342, by decide⟩, .live ⟨67343, by decide⟩),
  (.live ⟨67344, by decide⟩, .live ⟨67345, by decide⟩),
  (.live ⟨67346, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨67347, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,false,true,false,true,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,false,false,true,false,true,false,true,true,false,false,true]),
  (.live ⟨67348, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,false,true,true,false,true,false]⟩ [true,false,false,true,true,true,false,false,false,false,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨67349, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,true,true,false,true,true,false]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,true,false,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,true,false,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨67350, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,true,true,false,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,false,true,true,false,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨67351, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨67352, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨67353, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨67354, by decide⟩, .live ⟨67355, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,true,false,true,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true]),
  (.live ⟨67356, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨67357, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,true,true,false,true,true,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,true,false,true,true,false,true,false,false,true]),
  (.live ⟨67358, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true,false,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,true,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,false,false,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 61147) (.missing, .missing)
def part0 : List ℕ := [61147, 61148, 61149, 61150, 61151, 61152, 61153, 61154]
def part1 : List ℕ := [61155, 61156, 61157, 61158, 61159, 61160, 61161, 61162]
def part2 : List ℕ := [61163, 61164, 61165, 61166, 61167, 61168, 61169, 61170]
def part3 : List ℕ := [61171, 61172, 61173, 61174, 61175, 61176, 61177, 61178]
def part4 : List ℕ := [61179, 61180, 61181, 61182, 61183, 61184, 61185, 61186]
def part5 : List ℕ := [61187, 61188, 61189, 61190, 61191, 61192, 61193, 61194]
def part6 : List ℕ := [61195, 61196, 61197, 61198, 61199, 61200, 61201, 61202]
def part7 : List ℕ := [61203, 61204, 61205, 61206, 61207, 61208, 61209, 61210]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 61147 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 61147 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 61147 61211 := isem_of_all desc 68187 61147 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_61147

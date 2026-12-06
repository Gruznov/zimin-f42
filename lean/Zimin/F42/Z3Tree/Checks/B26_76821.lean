import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B26_76821`: parents 76821 … 76852

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 77333
(`brOkD desc 77333`), in 8 explicit parts of at most 4 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 77333 76821 76853` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B26_76821
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,false,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,false,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true,false,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,false,true,true,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨77233, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨77234, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,false,true,true,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,true,true,true,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨77235, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,false,true,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨77236, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true,true,true,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨77237, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,true,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,false,true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true,true,true,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨77238, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 76821) (.missing, .missing)
def part0 : List ℕ := [76821, 76822, 76823, 76824]
def part1 : List ℕ := [76825, 76826, 76827, 76828]
def part2 : List ℕ := [76829, 76830, 76831, 76832]
def part3 : List ℕ := [76833, 76834, 76835, 76836]
def part4 : List ℕ := [76837, 76838, 76839, 76840]
def part5 : List ℕ := [76841, 76842, 76843, 76844]
def part6 : List ℕ := [76845, 76846, 76847, 76848]
def part7 : List ℕ := [76849, 76850, 76851, 76852]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 76821 32 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 77333) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 77333) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 77333) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 77333) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 77333) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 77333) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 77333) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 77333) = true := by decide +kernel
theorem chunk_checked : (List.range' 76821 32).all (brOkD desc 77333) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 77333) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 77333) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 77333) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 77333) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 77333) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 77333) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 77333) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 77333 76821 76853 := isem_of_all desc 77333 76821 32 chunk_checked
end Zimin.F42.Z3Tree.Checks.B26_76821

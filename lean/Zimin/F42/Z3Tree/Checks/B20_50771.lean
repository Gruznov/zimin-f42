import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_50771`: parents 50771 … 50834

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 50771 50835` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_50771
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨58756, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨58757, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨58758, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨58759, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨58760, by decide⟩),
  (.live ⟨58761, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨58762, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨58763, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨58764, by decide⟩, .live ⟨58765, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨58766, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨58767, by decide⟩, .live ⟨58768, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,true,true,true,true,true,true,false,false,true,false], .live ⟨58769, by decide⟩),
  (.live ⟨58770, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨58771, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨58772, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨58773, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,false,true,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true]⟩ [true,false,false,true,false,true,true,true,false,false,true]),
  (.live ⟨58774, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨58775, by decide⟩, .live ⟨58776, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,true]⟩ [false,true,true,false,false,true,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,true,false], .live ⟨58777, by decide⟩),
  (.live ⟨58778, by decide⟩, .live ⟨58779, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨58780, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨58781, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false,true]⟩ [false,true,true,false,false,true,false,true,false,true,true,false], .live ⟨58782, by decide⟩),
  (.live ⟨58783, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨58784, by decide⟩, .live ⟨58785, by decide⟩),
  (.live ⟨58786, by decide⟩, .live ⟨58787, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true]⟩ [false,true,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨58788, by decide⟩, .live ⟨58789, by decide⟩),
  (.live ⟨58790, by decide⟩, .live ⟨58791, by decide⟩),
  (.live ⟨58792, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,true,true]⟩ [true,false,false,true,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨58793, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨58794, by decide⟩, .live ⟨58795, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨58796, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨58797, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false]⟩ [true,false,false,true,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨58798, by decide⟩, .live ⟨58799, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,true,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨58800, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨58801, by decide⟩, .live ⟨58802, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨58803, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨58804, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,true,true,false]⟩ [false,true,true,false,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,false], .live ⟨58805, by decide⟩),
  (.live ⟨58806, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨58807, by decide⟩, .live ⟨58808, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨58809, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .live ⟨58810, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 50771) (.missing, .missing)
def part0 : List ℕ := [50771, 50772, 50773, 50774, 50775, 50776, 50777, 50778]
def part1 : List ℕ := [50779, 50780, 50781, 50782, 50783, 50784, 50785, 50786]
def part2 : List ℕ := [50787, 50788, 50789, 50790, 50791, 50792, 50793, 50794]
def part3 : List ℕ := [50795, 50796, 50797, 50798, 50799, 50800, 50801, 50802]
def part4 : List ℕ := [50803, 50804, 50805, 50806, 50807, 50808, 50809, 50810]
def part5 : List ℕ := [50811, 50812, 50813, 50814, 50815, 50816, 50817, 50818]
def part6 : List ℕ := [50819, 50820, 50821, 50822, 50823, 50824, 50825, 50826]
def part7 : List ℕ := [50827, 50828, 50829, 50830, 50831, 50832, 50833, 50834]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 50771 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 50771 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 50771 50835 := isem_of_all desc 62275 50771 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_50771

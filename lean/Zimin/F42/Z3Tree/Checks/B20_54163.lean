import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_54163`: parents 54163 … 54226

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 54163 54227` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_54163
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨61753, by decide⟩, .live ⟨61754, by decide⟩),
  (.live ⟨61755, by decide⟩, .live ⟨61756, by decide⟩),
  (.live ⟨61757, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,true,false,false,true,true,false,false,false]⟩ [true,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨61758, by decide⟩),
  (.live ⟨61759, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,false,true,false,false,true,true,false,true]),
  (.live ⟨61760, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,false,true,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true,false,true]),
  (.live ⟨61761, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨61762, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨61763, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨61764, by decide⟩),
  (.live ⟨61765, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨61766, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨61767, by decide⟩),
  (.live ⟨61768, by decide⟩, .live ⟨61769, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨61770, by decide⟩),
  (.live ⟨61771, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨61772, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨61773, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨61774, by decide⟩, .live ⟨61775, by decide⟩),
  (.live ⟨61776, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨61777, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨61778, by decide⟩),
  (.live ⟨61779, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨61780, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,false,false,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,false,false,true,false,false,false,true,true,false,true]),
  (.live ⟨61781, by decide⟩, .live ⟨61782, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,true,false], .live ⟨61783, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨61784, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨61785, by decide⟩, .live ⟨61786, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨61787, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false]⟩ [false,true,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨61788, by decide⟩, .live ⟨61789, by decide⟩),
  (.live ⟨61790, by decide⟩, .live ⟨61791, by decide⟩),
  (.live ⟨61792, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false,false,true,false,true]),
  (.live ⟨61793, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,false,true,true,true]),
  (.live ⟨61794, by decide⟩, .live ⟨61795, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨61796, by decide⟩),
  (.live ⟨61797, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,true,false,false,true,true,false,true]),
  (.live ⟨61798, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,true,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true,false,true]),
  (.live ⟨61799, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨61800, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨61801, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨61802, by decide⟩),
  (.live ⟨61803, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨61804, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨61805, by decide⟩),
  (.live ⟨61806, by decide⟩, .live ⟨61807, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨61808, by decide⟩),
  (.live ⟨61809, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨61810, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,false,true]),
  (.live ⟨61811, by decide⟩, .live ⟨61812, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨61813, by decide⟩),
  (.live ⟨61814, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨61815, by decide⟩, .live ⟨61816, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨61817, by decide⟩),
  (.live ⟨61818, by decide⟩, .live ⟨61819, by decide⟩),
  (.live ⟨61820, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 54163) (.missing, .missing)
def part0 : List ℕ := [54163, 54164, 54165, 54166, 54167, 54168, 54169, 54170]
def part1 : List ℕ := [54171, 54172, 54173, 54174, 54175, 54176, 54177, 54178]
def part2 : List ℕ := [54179, 54180, 54181, 54182, 54183, 54184, 54185, 54186]
def part3 : List ℕ := [54187, 54188, 54189, 54190, 54191, 54192, 54193, 54194]
def part4 : List ℕ := [54195, 54196, 54197, 54198, 54199, 54200, 54201, 54202]
def part5 : List ℕ := [54203, 54204, 54205, 54206, 54207, 54208, 54209, 54210]
def part6 : List ℕ := [54211, 54212, 54213, 54214, 54215, 54216, 54217, 54218]
def part7 : List ℕ := [54219, 54220, 54221, 54222, 54223, 54224, 54225, 54226]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 54163 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 54163 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 54163 54227 := isem_of_all desc 62275 54163 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_54163

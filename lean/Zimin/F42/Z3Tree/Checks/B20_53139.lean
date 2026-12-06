import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_53139`: parents 53139 … 53202

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 53139 53203` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_53139
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨60817, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨60818, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨60819, by decide⟩, .live ⟨60820, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨60821, by decide⟩),
  (.live ⟨60822, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,false,false,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,false,false,false,true,true,true,false,true,false], .live ⟨60823, by decide⟩),
  (.live ⟨60824, by decide⟩, .live ⟨60825, by decide⟩),
  (.live ⟨60826, by decide⟩, .live ⟨60827, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,false,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,true,false], .live ⟨60828, by decide⟩),
  (.live ⟨60829, by decide⟩, .live ⟨60830, by decide⟩),
  (.live ⟨60831, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true]⟩ [false,true,true,false,false,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,true,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,true,false], .live ⟨60832, by decide⟩),
  (.live ⟨60833, by decide⟩, .live ⟨60834, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨60835, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨60836, by decide⟩),
  (.live ⟨60837, by decide⟩, .live ⟨60838, by decide⟩),
  (.live ⟨60839, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨60840, by decide⟩, .live ⟨60841, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨60842, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨60843, by decide⟩, .live ⟨60844, by decide⟩),
  (.live ⟨60845, by decide⟩, .live ⟨60846, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,true,true,true,false,false,false,true,false], .live ⟨60847, by decide⟩),
  (.live ⟨60848, by decide⟩, .live ⟨60849, by decide⟩),
  (.live ⟨60850, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨60851, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨60852, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨60853, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨60854, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨60855, by decide⟩, .live ⟨60856, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨60857, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨60858, by decide⟩, .live ⟨60859, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨60860, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false,true,false], .live ⟨60861, by decide⟩),
  (.live ⟨60862, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨60863, by decide⟩, .live ⟨60864, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,false,false,false,true,true,false,true,true,false,true,false], .live ⟨60865, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨60866, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨60867, by decide⟩, .live ⟨60868, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,true,false,true,true,false,true,true,false,false,false,true,false], .live ⟨60869, by decide⟩),
  (.live ⟨60870, by decide⟩, .live ⟨60871, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false,true,false], .live ⟨60872, by decide⟩),
  (.live ⟨60873, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨60874, by decide⟩, .live ⟨60875, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨60876, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨60877, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨60878, by decide⟩, .live ⟨60879, by decide⟩),
  (.live ⟨60880, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨60881, by decide⟩, .live ⟨60882, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 53139) (.missing, .missing)
def part0 : List ℕ := [53139, 53140, 53141, 53142, 53143, 53144, 53145, 53146]
def part1 : List ℕ := [53147, 53148, 53149, 53150, 53151, 53152, 53153, 53154]
def part2 : List ℕ := [53155, 53156, 53157, 53158, 53159, 53160, 53161, 53162]
def part3 : List ℕ := [53163, 53164, 53165, 53166, 53167, 53168, 53169, 53170]
def part4 : List ℕ := [53171, 53172, 53173, 53174, 53175, 53176, 53177, 53178]
def part5 : List ℕ := [53179, 53180, 53181, 53182, 53183, 53184, 53185, 53186]
def part6 : List ℕ := [53187, 53188, 53189, 53190, 53191, 53192, 53193, 53194]
def part7 : List ℕ := [53195, 53196, 53197, 53198, 53199, 53200, 53201, 53202]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 53139 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 53139 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 53139 53203 := isem_of_all desc 62275 53139 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_53139

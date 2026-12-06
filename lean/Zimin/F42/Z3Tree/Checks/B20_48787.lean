import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_48787`: parents 48787 … 48850

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 48787 48851` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_48787
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,false,true,true,true,true,true,true,false,false,true,false], .live ⟨57054, by decide⟩),
  (.live ⟨57055, by decide⟩, .live ⟨57056, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false,true,true,false,true,false], .live ⟨57057, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,false], .live ⟨57058, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,false,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,true,true,false,true,true,false,false,true,false], .live ⟨57059, by decide⟩),
  (.live ⟨57060, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨57061, by decide⟩, .live ⟨57062, by decide⟩),
  (.live ⟨57063, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨57064, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨57065, by decide⟩),
  (.live ⟨57066, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨57067, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨57068, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨57069, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,true,false], .live ⟨57070, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false,false,true,false], .live ⟨57071, by decide⟩),
  (.live ⟨57072, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,false,true,true,false,false,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true,false], .live ⟨57073, by decide⟩),
  (.live ⟨57074, by decide⟩, .live ⟨57075, by decide⟩),
  (.live ⟨57076, by decide⟩, .live ⟨57077, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨57078, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨57079, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨57080, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨57081, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,true,true,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,true,false], .live ⟨57082, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false], .live ⟨57083, by decide⟩),
  (.live ⟨57084, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,true,false], .live ⟨57085, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨57086, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨57087, by decide⟩, .live ⟨57088, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false,true,true,false,true,false], .live ⟨57089, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,true,true,false,false,false], .live ⟨57090, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,true,false], .live ⟨57091, by decide⟩),
  (.live ⟨57092, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨57093, by decide⟩, .live ⟨57094, by decide⟩),
  (.live ⟨57095, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨57096, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨57097, by decide⟩),
  (.live ⟨57098, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨57099, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨57100, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true]⟩ [false,true,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,false,true,true,false,false,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true,false], .live ⟨57101, by decide⟩),
  (.live ⟨57102, by decide⟩, .live ⟨57103, by decide⟩),
  (.live ⟨57104, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨57105, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨57106, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,true,true,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false], .live ⟨57107, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 48787) (.missing, .missing)
def part0 : List ℕ := [48787, 48788, 48789, 48790, 48791, 48792, 48793, 48794]
def part1 : List ℕ := [48795, 48796, 48797, 48798, 48799, 48800, 48801, 48802]
def part2 : List ℕ := [48803, 48804, 48805, 48806, 48807, 48808, 48809, 48810]
def part3 : List ℕ := [48811, 48812, 48813, 48814, 48815, 48816, 48817, 48818]
def part4 : List ℕ := [48819, 48820, 48821, 48822, 48823, 48824, 48825, 48826]
def part5 : List ℕ := [48827, 48828, 48829, 48830, 48831, 48832, 48833, 48834]
def part6 : List ℕ := [48835, 48836, 48837, 48838, 48839, 48840, 48841, 48842]
def part7 : List ℕ := [48843, 48844, 48845, 48846, 48847, 48848, 48849, 48850]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 48787 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 48787 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 48787 48851 := isem_of_all desc 62275 48787 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_48787

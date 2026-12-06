import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_52051`: parents 52051 … 52114

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 52051 52115` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_52051
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨59805, by decide⟩, .live ⟨59806, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨59807, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨59808, by decide⟩, .live ⟨59809, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨59810, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨59811, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨59812, by decide⟩, .live ⟨59813, by decide⟩),
  (.live ⟨59814, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨59815, by decide⟩),
  (.live ⟨59816, by decide⟩, .live ⟨59817, by decide⟩),
  (.live ⟨59818, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,true,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨59819, by decide⟩, .live ⟨59820, by decide⟩),
  (.live ⟨59821, by decide⟩, .live ⟨59822, by decide⟩),
  (.live ⟨59823, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨59824, by decide⟩, .live ⟨59825, by decide⟩),
  (.live ⟨59826, by decide⟩, .live ⟨59827, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨59828, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨59829, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨59830, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨59831, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨59832, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨59833, by decide⟩, .live ⟨59834, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨59835, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨59836, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨59837, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨59838, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,true,false], .live ⟨59839, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨59840, by decide⟩, .live ⟨59841, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,true,false], .live ⟨59842, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,true,true,true,true,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨59843, by decide⟩, .live ⟨59844, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,true,false], .live ⟨59845, by decide⟩),
  (.live ⟨59846, by decide⟩, .live ⟨59847, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨59848, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨59849, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨59850, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨59851, by decide⟩),
  (.live ⟨59852, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨59853, by decide⟩, .live ⟨59854, by decide⟩),
  (.live ⟨59855, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨59856, by decide⟩, .live ⟨59857, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨59858, by decide⟩),
  (.live ⟨59859, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 52051) (.missing, .missing)
def part0 : List ℕ := [52051, 52052, 52053, 52054, 52055, 52056, 52057, 52058]
def part1 : List ℕ := [52059, 52060, 52061, 52062, 52063, 52064, 52065, 52066]
def part2 : List ℕ := [52067, 52068, 52069, 52070, 52071, 52072, 52073, 52074]
def part3 : List ℕ := [52075, 52076, 52077, 52078, 52079, 52080, 52081, 52082]
def part4 : List ℕ := [52083, 52084, 52085, 52086, 52087, 52088, 52089, 52090]
def part5 : List ℕ := [52091, 52092, 52093, 52094, 52095, 52096, 52097, 52098]
def part6 : List ℕ := [52099, 52100, 52101, 52102, 52103, 52104, 52105, 52106]
def part7 : List ℕ := [52107, 52108, 52109, 52110, 52111, 52112, 52113, 52114]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 52051 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 52051 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 52051 52115 := isem_of_all desc 62275 52051 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_52051

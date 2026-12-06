import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_49811`: parents 49811 … 49874

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 49811 49875` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_49811
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨57904, by decide⟩),
  (.live ⟨57905, by decide⟩, .live ⟨57906, by decide⟩),
  (.live ⟨57907, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨57908, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨57909, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨57910, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨57911, by decide⟩, .live ⟨57912, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨57913, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨57914, by decide⟩),
  (.live ⟨57915, by decide⟩, .live ⟨57916, by decide⟩),
  (.live ⟨57917, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨57918, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨57919, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨57920, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨57921, by decide⟩, .live ⟨57922, by decide⟩),
  (.live ⟨57923, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨57924, by decide⟩),
  (.live ⟨57925, by decide⟩, .live ⟨57926, by decide⟩),
  (.live ⟨57927, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.live ⟨57928, by decide⟩, .live ⟨57929, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨57930, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨57931, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨57932, by decide⟩, .live ⟨57933, by decide⟩),
  (.live ⟨57934, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨57935, by decide⟩),
  (.live ⟨57936, by decide⟩, .live ⟨57937, by decide⟩),
  (.live ⟨57938, by decide⟩, .live ⟨57939, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨57940, by decide⟩),
  (.live ⟨57941, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨57942, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,false,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨57943, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false,false,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨57944, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨57945, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨57946, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨57947, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,true,false,false,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨57948, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨57949, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨57950, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨57951, by decide⟩, .live ⟨57952, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨57953, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,true,false,false,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨57954, by decide⟩, .live ⟨57955, by decide⟩),
  (.live ⟨57956, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨57957, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨57958, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨57959, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 49811) (.missing, .missing)
def part0 : List ℕ := [49811, 49812, 49813, 49814, 49815, 49816, 49817, 49818]
def part1 : List ℕ := [49819, 49820, 49821, 49822, 49823, 49824, 49825, 49826]
def part2 : List ℕ := [49827, 49828, 49829, 49830, 49831, 49832, 49833, 49834]
def part3 : List ℕ := [49835, 49836, 49837, 49838, 49839, 49840, 49841, 49842]
def part4 : List ℕ := [49843, 49844, 49845, 49846, 49847, 49848, 49849, 49850]
def part5 : List ℕ := [49851, 49852, 49853, 49854, 49855, 49856, 49857, 49858]
def part6 : List ℕ := [49859, 49860, 49861, 49862, 49863, 49864, 49865, 49866]
def part7 : List ℕ := [49867, 49868, 49869, 49870, 49871, 49872, 49873, 49874]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 49811 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 49811 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 49811 49875 := isem_of_all desc 62275 49811 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_49811

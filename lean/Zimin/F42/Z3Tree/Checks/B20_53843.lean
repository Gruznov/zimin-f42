import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_53843`: parents 53843 … 53906

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 53843 53907` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_53843
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨61459, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨61460, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨61461, by decide⟩, .live ⟨61462, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,false], .live ⟨61463, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true,false], .live ⟨61464, by decide⟩),
  (.live ⟨61465, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨61466, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨61467, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨61468, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨61469, by decide⟩, .live ⟨61470, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨61471, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true,false], .live ⟨61472, by decide⟩),
  (.live ⟨61473, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨61474, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨61475, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨61476, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨61477, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨61478, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨61479, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true,false], .live ⟨61480, by decide⟩),
  (.live ⟨61481, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨61482, by decide⟩, .live ⟨61483, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨61484, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨61485, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨61486, by decide⟩, .live ⟨61487, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨61488, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨61489, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨61490, by decide⟩, .live ⟨61491, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,false], .live ⟨61492, by decide⟩),
  (.live ⟨61493, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨61494, by decide⟩, .live ⟨61495, by decide⟩),
  (.live ⟨61496, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨61497, by decide⟩, .live ⟨61498, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨61499, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨61500, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨61501, by decide⟩, .live ⟨61502, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,false], .live ⟨61503, by decide⟩),
  (.live ⟨61504, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨61505, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨61506, by decide⟩, .live ⟨61507, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨61508, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨61509, by decide⟩, .live ⟨61510, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,false], .live ⟨61511, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨61512, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false,true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨61513, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨61514, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨61515, by decide⟩, .live ⟨61516, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 53843) (.missing, .missing)
def part0 : List ℕ := [53843, 53844, 53845, 53846, 53847, 53848, 53849, 53850]
def part1 : List ℕ := [53851, 53852, 53853, 53854, 53855, 53856, 53857, 53858]
def part2 : List ℕ := [53859, 53860, 53861, 53862, 53863, 53864, 53865, 53866]
def part3 : List ℕ := [53867, 53868, 53869, 53870, 53871, 53872, 53873, 53874]
def part4 : List ℕ := [53875, 53876, 53877, 53878, 53879, 53880, 53881, 53882]
def part5 : List ℕ := [53883, 53884, 53885, 53886, 53887, 53888, 53889, 53890]
def part6 : List ℕ := [53891, 53892, 53893, 53894, 53895, 53896, 53897, 53898]
def part7 : List ℕ := [53899, 53900, 53901, 53902, 53903, 53904, 53905, 53906]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 53843 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 53843 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 53843 53907 := isem_of_all desc 62275 53843 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_53843

import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_47059`: parents 47059 … 47122

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 47059 47123` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_47059
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,false,false,false,false,false,true,false], .live ⟨55438, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨55439, by decide⟩, .live ⟨55440, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,false,false,false,false,true,false], .live ⟨55441, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨55442, by decide⟩, .live ⟨55443, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,true,false,false,false,true,false], .live ⟨55444, by decide⟩),
  (.live ⟨55445, by decide⟩, .live ⟨55446, by decide⟩),
  (.live ⟨55447, by decide⟩, .live ⟨55448, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,true,true,false,true,false], .live ⟨55449, by decide⟩),
  (.live ⟨55450, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨55451, by decide⟩, .live ⟨55452, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨55453, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨55454, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨55455, by decide⟩, .live ⟨55456, by decide⟩),
  (.live ⟨55457, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨55458, by decide⟩, .live ⟨55459, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,true,true,false,true,false], .live ⟨55460, by decide⟩),
  (.live ⟨55461, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨55462, by decide⟩, .live ⟨55463, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,false,false,false,true,false], .live ⟨55464, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨55465, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨55466, by decide⟩),
  (.live ⟨55467, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨55468, by decide⟩, .live ⟨55469, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,true,false], .live ⟨55470, by decide⟩),
  (.live ⟨55471, by decide⟩, .live ⟨55472, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,true,true,false,false,false,true,false], .live ⟨55473, by decide⟩),
  (.live ⟨55474, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨55475, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨55476, by decide⟩),
  (.live ⟨55477, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨55478, by decide⟩, .live ⟨55479, by decide⟩),
  (.live ⟨55480, by decide⟩, .live ⟨55481, by decide⟩),
  (.live ⟨55482, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨55483, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨55484, by decide⟩, .live ⟨55485, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨55486, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨55487, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨55488, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨55489, by decide⟩),
  (.live ⟨55490, by decide⟩, .live ⟨55491, by decide⟩),
  (.live ⟨55492, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨55493, by decide⟩, .live ⟨55494, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true,false,false,false,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨55495, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨55496, by decide⟩, .live ⟨55497, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨55498, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨55499, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨55500, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨55501, by decide⟩, .live ⟨55502, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨55503, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 47059) (.missing, .missing)
def part0 : List ℕ := [47059, 47060, 47061, 47062, 47063, 47064, 47065, 47066]
def part1 : List ℕ := [47067, 47068, 47069, 47070, 47071, 47072, 47073, 47074]
def part2 : List ℕ := [47075, 47076, 47077, 47078, 47079, 47080, 47081, 47082]
def part3 : List ℕ := [47083, 47084, 47085, 47086, 47087, 47088, 47089, 47090]
def part4 : List ℕ := [47091, 47092, 47093, 47094, 47095, 47096, 47097, 47098]
def part5 : List ℕ := [47099, 47100, 47101, 47102, 47103, 47104, 47105, 47106]
def part6 : List ℕ := [47107, 47108, 47109, 47110, 47111, 47112, 47113, 47114]
def part7 : List ℕ := [47115, 47116, 47117, 47118, 47119, 47120, 47121, 47122]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 47059 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 47059 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 47059 47123 := isem_of_all desc 62275 47059 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_47059

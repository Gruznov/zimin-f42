import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_47635`: parents 47635 … 47698

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 47635 47699` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_47635
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨55950, by decide⟩, .live ⟨55951, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨55952, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨55953, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨55954, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨55955, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,false], .live ⟨55956, by decide⟩),
  (.live ⟨55957, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨55958, by decide⟩, .live ⟨55959, by decide⟩),
  (.live ⟨55960, by decide⟩, .live ⟨55961, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨55962, by decide⟩, .live ⟨55963, by decide⟩),
  (.live ⟨55964, by decide⟩, .live ⟨55965, by decide⟩),
  (.live ⟨55966, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨55967, by decide⟩, .live ⟨55968, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,true,true,true,false,false,true]),
  (.live ⟨55969, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨55970, by decide⟩, .live ⟨55971, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,false,true,false,false,true]),
  (.live ⟨55972, by decide⟩, .live ⟨55973, by decide⟩),
  (.live ⟨55974, by decide⟩, .live ⟨55975, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨55976, by decide⟩, .live ⟨55977, by decide⟩),
  (.live ⟨55978, by decide⟩, .live ⟨55979, by decide⟩),
  (.live ⟨55980, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨55981, by decide⟩, .live ⟨55982, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨55983, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨55984, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨55985, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,false,true]⟩ [false,true,true,false,false,false,false,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,false,true,false,false,true]),
  (.live ⟨55986, by decide⟩, .live ⟨55987, by decide⟩),
  (.live ⟨55988, by decide⟩, .live ⟨55989, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨55990, by decide⟩, .live ⟨55991, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,false,true,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨55992, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨55993, by decide⟩, .live ⟨55994, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨55995, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,false,true,false]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨55996, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,false,true]⟩ [false,true,true,false,false,false,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨55997, by decide⟩, .live ⟨55998, by decide⟩),
  (.live ⟨55999, by decide⟩, .live ⟨56000, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨56001, by decide⟩, .live ⟨56002, by decide⟩),
  (.live ⟨56003, by decide⟩, .live ⟨56004, by decide⟩),
  (.live ⟨56005, by decide⟩, .live ⟨56006, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,false,true,false], .live ⟨56007, by decide⟩),
  (.live ⟨56008, by decide⟩, .live ⟨56009, by decide⟩),
  (.live ⟨56010, by decide⟩, .live ⟨56011, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,true,true,true]⟩ [false,true,true,false,false,true,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true]⟩ [false,true,false,false,false,true,true,true,true,false,true,false], .live ⟨56012, by decide⟩),
  (.live ⟨56013, by decide⟩, .live ⟨56014, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 47635) (.missing, .missing)
def part0 : List ℕ := [47635, 47636, 47637, 47638, 47639, 47640, 47641, 47642]
def part1 : List ℕ := [47643, 47644, 47645, 47646, 47647, 47648, 47649, 47650]
def part2 : List ℕ := [47651, 47652, 47653, 47654, 47655, 47656, 47657, 47658]
def part3 : List ℕ := [47659, 47660, 47661, 47662, 47663, 47664, 47665, 47666]
def part4 : List ℕ := [47667, 47668, 47669, 47670, 47671, 47672, 47673, 47674]
def part5 : List ℕ := [47675, 47676, 47677, 47678, 47679, 47680, 47681, 47682]
def part6 : List ℕ := [47683, 47684, 47685, 47686, 47687, 47688, 47689, 47690]
def part7 : List ℕ := [47691, 47692, 47693, 47694, 47695, 47696, 47697, 47698]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 47635 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 47635 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 47635 47699 := isem_of_all desc 62275 47635 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_47635

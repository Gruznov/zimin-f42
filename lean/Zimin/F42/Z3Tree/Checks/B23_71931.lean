import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B23_71931`: parents 71931 … 71994

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 75037
(`brOkD desc 75037`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 75037 71931 71995` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B23_71931
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨74764, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨74765, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨74766, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨74767, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨74768, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨74769, by decide⟩, .live ⟨74770, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨74771, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨74772, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨74773, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨74774, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨74775, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨74776, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨74777, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨74778, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨74779, by decide⟩, .live ⟨74780, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨74781, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨74782, by decide⟩, .live ⟨74783, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨74784, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨74785, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨74786, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨74787, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨74788, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨74789, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨74790, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨74791, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨74792, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨74793, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨74794, by decide⟩, .live ⟨74795, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨74796, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨74797, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨74798, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨74799, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨74800, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨74801, by decide⟩, .live ⟨74802, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,false], .live ⟨74803, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨74804, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨74805, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨74806, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨74807, by decide⟩, .live ⟨74808, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 71931) (.missing, .missing)
def part0 : List ℕ := [71931, 71932, 71933, 71934, 71935, 71936, 71937, 71938]
def part1 : List ℕ := [71939, 71940, 71941, 71942, 71943, 71944, 71945, 71946]
def part2 : List ℕ := [71947, 71948, 71949, 71950, 71951, 71952, 71953, 71954]
def part3 : List ℕ := [71955, 71956, 71957, 71958, 71959, 71960, 71961, 71962]
def part4 : List ℕ := [71963, 71964, 71965, 71966, 71967, 71968, 71969, 71970]
def part5 : List ℕ := [71971, 71972, 71973, 71974, 71975, 71976, 71977, 71978]
def part6 : List ℕ := [71979, 71980, 71981, 71982, 71983, 71984, 71985, 71986]
def part7 : List ℕ := [71987, 71988, 71989, 71990, 71991, 71992, 71993, 71994]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 71931 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 75037) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 75037) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 75037) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 75037) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 75037) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 75037) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 75037) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 75037) = true := by decide +kernel
theorem chunk_checked : (List.range' 71931 64).all (brOkD desc 75037) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 75037) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 75037) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 75037) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 75037) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 75037) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 75037) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 75037) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 75037 71931 71995 := isem_of_all desc 75037 71931 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B23_71931

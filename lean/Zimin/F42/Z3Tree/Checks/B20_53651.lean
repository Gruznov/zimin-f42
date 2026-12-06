import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_53651`: parents 53651 … 53714

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 53651 53715` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_53651
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨61280, by decide⟩, .live ⟨61281, by decide⟩),
  (.live ⟨61282, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,true,false,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨61283, by decide⟩, .live ⟨61284, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨61285, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false]⟩ [false,true,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨61286, by decide⟩, .live ⟨61287, by decide⟩),
  (.live ⟨61288, by decide⟩, .live ⟨61289, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨61290, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨61291, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨61292, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨61293, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨61294, by decide⟩),
  (.live ⟨61295, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨61296, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨61297, by decide⟩, .live ⟨61298, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨61299, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨61300, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨61301, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨61302, by decide⟩),
  (.live ⟨61303, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨61304, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,false,false,true,true,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨61305, by decide⟩, .live ⟨61306, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨61307, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨61308, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨61309, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨61310, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨61311, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨61312, by decide⟩, .live ⟨61313, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨61314, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨61315, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨61316, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨61317, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨61318, by decide⟩, .live ⟨61319, by decide⟩),
  (.live ⟨61320, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨61321, by decide⟩, .live ⟨61322, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨61323, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨61324, by decide⟩, .live ⟨61325, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨61326, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨61327, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨61328, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨61329, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,true,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨61330, by decide⟩),
  (.live ⟨61331, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨61332, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,true,true,false,false,false,false,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨61333, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨61334, by decide⟩),
  (.live ⟨61335, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨61336, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,true,true,true,false,false,false,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨61337, by decide⟩, .live ⟨61338, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨61339, by decide⟩),
  (.live ⟨61340, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 53651) (.missing, .missing)
def part0 : List ℕ := [53651, 53652, 53653, 53654, 53655, 53656, 53657, 53658]
def part1 : List ℕ := [53659, 53660, 53661, 53662, 53663, 53664, 53665, 53666]
def part2 : List ℕ := [53667, 53668, 53669, 53670, 53671, 53672, 53673, 53674]
def part3 : List ℕ := [53675, 53676, 53677, 53678, 53679, 53680, 53681, 53682]
def part4 : List ℕ := [53683, 53684, 53685, 53686, 53687, 53688, 53689, 53690]
def part5 : List ℕ := [53691, 53692, 53693, 53694, 53695, 53696, 53697, 53698]
def part6 : List ℕ := [53699, 53700, 53701, 53702, 53703, 53704, 53705, 53706]
def part7 : List ℕ := [53707, 53708, 53709, 53710, 53711, 53712, 53713, 53714]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 53651 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 53651 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 53651 53715 := isem_of_all desc 62275 53651 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_53651

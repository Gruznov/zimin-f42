import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_58651`: parents 58651 … 58714

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 58651 58715` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_58651
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,false,true,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨65324, by decide⟩),
  (.live ⟨65325, by decide⟩, .live ⟨65326, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨65327, by decide⟩),
  (.live ⟨65328, by decide⟩, .live ⟨65329, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,true,true,false,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false]⟩ [true,false,false,true,true,false,true,true,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.live ⟨65330, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨65331, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,true,false,true,true,false,false,true,true,false,false,false], .live ⟨65332, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨65333, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨65334, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,true,true,false,true,true,false,false,true,false,false,false], .live ⟨65335, by decide⟩),
  (.live ⟨65336, by decide⟩, .live ⟨65337, by decide⟩),
  (.live ⟨65338, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true]⟩ [true,false,false,true,false,true,false,true,true,false,false,true]),
  (.live ⟨65339, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨65340, by decide⟩, .live ⟨65341, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨65342, by decide⟩, .live ⟨65343, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨65344, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨65345, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true]⟩ [true,false,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨65346, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,false,true,false,false,true,true,false,false,false], .live ⟨65347, by decide⟩),
  (.live ⟨65348, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨65349, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨65350, by decide⟩, .live ⟨65351, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,true,false,false,true,false,false,false], .live ⟨65352, by decide⟩),
  (.live ⟨65353, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨65354, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨65355, by decide⟩),
  (.live ⟨65356, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨65357, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨65358, by decide⟩, .live ⟨65359, by decide⟩),
  (.live ⟨65360, by decide⟩, .live ⟨65361, by decide⟩),
  (.live ⟨65362, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨65363, by decide⟩, .live ⟨65364, by decide⟩),
  (.live ⟨65365, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨65366, by decide⟩),
  (.live ⟨65367, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨65368, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,true]),
  (.live ⟨65369, by decide⟩, .live ⟨65370, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,true,true,false,false,false], .live ⟨65371, by decide⟩),
  (.live ⟨65372, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨65373, by decide⟩, .live ⟨65374, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨65375, by decide⟩),
  (.live ⟨65376, by decide⟩, .live ⟨65377, by decide⟩),
  (.live ⟨65378, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 58651) (.missing, .missing)
def part0 : List ℕ := [58651, 58652, 58653, 58654, 58655, 58656, 58657, 58658]
def part1 : List ℕ := [58659, 58660, 58661, 58662, 58663, 58664, 58665, 58666]
def part2 : List ℕ := [58667, 58668, 58669, 58670, 58671, 58672, 58673, 58674]
def part3 : List ℕ := [58675, 58676, 58677, 58678, 58679, 58680, 58681, 58682]
def part4 : List ℕ := [58683, 58684, 58685, 58686, 58687, 58688, 58689, 58690]
def part5 : List ℕ := [58691, 58692, 58693, 58694, 58695, 58696, 58697, 58698]
def part6 : List ℕ := [58699, 58700, 58701, 58702, 58703, 58704, 58705, 58706]
def part7 : List ℕ := [58707, 58708, 58709, 58710, 58711, 58712, 58713, 58714]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 58651 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 58651 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 58651 58715 := isem_of_all desc 68187 58651 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_58651

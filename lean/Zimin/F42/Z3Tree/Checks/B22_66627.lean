import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B22_66627`: parents 66627 … 66690

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 72391
(`brOkD desc 72391`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 72391 66627 66691` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B22_66627
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨71280, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨71281, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨71282, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨71283, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨71284, by decide⟩, .live ⟨71285, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨71286, by decide⟩, .live ⟨71287, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨71288, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨71289, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨71290, by decide⟩, .live ⟨71291, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,true,false,false,false], .live ⟨71292, by decide⟩),
  (.live ⟨71293, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨71294, by decide⟩, .live ⟨71295, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨71296, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨71297, by decide⟩, .live ⟨71298, by decide⟩),
  (.live ⟨71299, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨71300, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true]⟩ [false,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,false,true,true,false,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨71301, by decide⟩, .live ⟨71302, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨71303, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨71304, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨71305, by decide⟩, .live ⟨71306, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨71307, by decide⟩),
  (.live ⟨71308, by decide⟩, .live ⟨71309, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨71310, by decide⟩),
  (.live ⟨71311, by decide⟩, .live ⟨71312, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false]⟩ [true,false,false,true,true,false,true,true,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,false,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.live ⟨71313, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨71314, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,false,true,true,false,false,true,true,false,false,false], .live ⟨71315, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨71316, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨71317, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,true,false,false,false], .live ⟨71318, by decide⟩),
  (.live ⟨71319, by decide⟩, .live ⟨71320, by decide⟩),
  (.live ⟨71321, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true]⟩ [true,false,false,true,false,true,false,true,true,false,false,true]),
  (.live ⟨71322, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨71323, by decide⟩, .live ⟨71324, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨71325, by decide⟩, .live ⟨71326, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨71327, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨71328, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true]⟩ [true,false,true,false,false,true,false,false,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 66627) (.missing, .missing)
def part0 : List ℕ := [66627, 66628, 66629, 66630, 66631, 66632, 66633, 66634]
def part1 : List ℕ := [66635, 66636, 66637, 66638, 66639, 66640, 66641, 66642]
def part2 : List ℕ := [66643, 66644, 66645, 66646, 66647, 66648, 66649, 66650]
def part3 : List ℕ := [66651, 66652, 66653, 66654, 66655, 66656, 66657, 66658]
def part4 : List ℕ := [66659, 66660, 66661, 66662, 66663, 66664, 66665, 66666]
def part5 : List ℕ := [66667, 66668, 66669, 66670, 66671, 66672, 66673, 66674]
def part6 : List ℕ := [66675, 66676, 66677, 66678, 66679, 66680, 66681, 66682]
def part7 : List ℕ := [66683, 66684, 66685, 66686, 66687, 66688, 66689, 66690]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 66627 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 72391) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 72391) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 72391) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 72391) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 72391) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 72391) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 72391) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 72391) = true := by decide +kernel
theorem chunk_checked : (List.range' 66627 64).all (brOkD desc 72391) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 72391) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 72391) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 72391) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 72391) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 72391) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 72391) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 72391) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 72391 66627 66691 := isem_of_all desc 72391 66627 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B22_66627

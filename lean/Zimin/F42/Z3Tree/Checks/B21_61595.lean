import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_61595`: parents 61595 … 61658

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 61595 61659` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_61595
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,true,false], .live ⟨67671, by decide⟩),
  (.live ⟨67672, by decide⟩, .live ⟨67673, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨67674, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨67675, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨67676, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨67677, by decide⟩),
  (.live ⟨67678, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨67679, by decide⟩, .live ⟨67680, by decide⟩),
  (.live ⟨67681, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨67682, by decide⟩, .live ⟨67683, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨67684, by decide⟩),
  (.live ⟨67685, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,false], .live ⟨67686, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨67687, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨67688, by decide⟩, .live ⟨67689, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨67690, by decide⟩),
  (.live ⟨67691, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨67692, by decide⟩, .live ⟨67693, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨67694, by decide⟩),
  (.live ⟨67695, by decide⟩, .live ⟨67696, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨67697, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨67698, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨67699, by decide⟩, .live ⟨67700, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,false], .live ⟨67701, by decide⟩),
  (.live ⟨67702, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨67703, by decide⟩, .live ⟨67704, by decide⟩),
  (.live ⟨67705, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨67706, by decide⟩, .live ⟨67707, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨67708, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨67709, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨67710, by decide⟩, .live ⟨67711, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,false], .live ⟨67712, by decide⟩),
  (.live ⟨67713, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨67714, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨67715, by decide⟩, .live ⟨67716, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨67717, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨67718, by decide⟩, .live ⟨67719, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨67720, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨67721, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨67722, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨67723, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,false], .live ⟨67724, by decide⟩),
  (.live ⟨67725, by decide⟩, .live ⟨67726, by decide⟩),
  (.live ⟨67727, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨67728, by decide⟩, .live ⟨67729, by decide⟩),
  (.live ⟨67730, by decide⟩, .live ⟨67731, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,true,false], .live ⟨67732, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨67733, by decide⟩, .live ⟨67734, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨67735, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 61595) (.missing, .missing)
def part0 : List ℕ := [61595, 61596, 61597, 61598, 61599, 61600, 61601, 61602]
def part1 : List ℕ := [61603, 61604, 61605, 61606, 61607, 61608, 61609, 61610]
def part2 : List ℕ := [61611, 61612, 61613, 61614, 61615, 61616, 61617, 61618]
def part3 : List ℕ := [61619, 61620, 61621, 61622, 61623, 61624, 61625, 61626]
def part4 : List ℕ := [61627, 61628, 61629, 61630, 61631, 61632, 61633, 61634]
def part5 : List ℕ := [61635, 61636, 61637, 61638, 61639, 61640, 61641, 61642]
def part6 : List ℕ := [61643, 61644, 61645, 61646, 61647, 61648, 61649, 61650]
def part7 : List ℕ := [61651, 61652, 61653, 61654, 61655, 61656, 61657, 61658]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 61595 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 61595 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 61595 61659 := isem_of_all desc 68187 61595 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_61595

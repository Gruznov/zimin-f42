import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B23_71675`: parents 71675 … 71738

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 75037
(`brOkD desc 75037`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 75037 71675 71739` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B23_71675
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨74591, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,false,true,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨74592, by decide⟩, .live ⟨74593, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨74594, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,true,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨74595, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨74596, by decide⟩, .live ⟨74597, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,true,true,true,false,false,true]),
  (.live ⟨74598, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨74599, by decide⟩, .live ⟨74600, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,false,true,false,false,true]),
  (.live ⟨74601, by decide⟩, .live ⟨74602, by decide⟩),
  (.live ⟨74603, by decide⟩, .live ⟨74604, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨74605, by decide⟩, .live ⟨74606, by decide⟩),
  (.live ⟨74607, by decide⟩, .live ⟨74608, by decide⟩),
  (.live ⟨74609, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨74610, by decide⟩, .live ⟨74611, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨74612, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨74613, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨74614, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,false,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,true,false,false,true]),
  (.live ⟨74615, by decide⟩, .live ⟨74616, by decide⟩),
  (.live ⟨74617, by decide⟩, .live ⟨74618, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨74619, by decide⟩, .live ⟨74620, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,false,true,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨74621, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨74622, by decide⟩, .live ⟨74623, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨74624, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨74625, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,false,true]⟩ [false,true,true,false,false,false,false,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨74626, by decide⟩, .live ⟨74627, by decide⟩),
  (.live ⟨74628, by decide⟩, .live ⟨74629, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,true]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,false,true,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨74630, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨74631, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true,false,true,false]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨74632, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,false,true]⟩ [false,true,true,false,false,false,true,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨74633, by decide⟩, .live ⟨74634, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨74635, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨74636, by decide⟩, .live ⟨74637, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨74638, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨74639, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨74640, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨74641, by decide⟩, .live ⟨74642, by decide⟩),
  (.live ⟨74643, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 71675) (.missing, .missing)
def part0 : List ℕ := [71675, 71676, 71677, 71678, 71679, 71680, 71681, 71682]
def part1 : List ℕ := [71683, 71684, 71685, 71686, 71687, 71688, 71689, 71690]
def part2 : List ℕ := [71691, 71692, 71693, 71694, 71695, 71696, 71697, 71698]
def part3 : List ℕ := [71699, 71700, 71701, 71702, 71703, 71704, 71705, 71706]
def part4 : List ℕ := [71707, 71708, 71709, 71710, 71711, 71712, 71713, 71714]
def part5 : List ℕ := [71715, 71716, 71717, 71718, 71719, 71720, 71721, 71722]
def part6 : List ℕ := [71723, 71724, 71725, 71726, 71727, 71728, 71729, 71730]
def part7 : List ℕ := [71731, 71732, 71733, 71734, 71735, 71736, 71737, 71738]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 71675 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 75037) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 75037) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 75037) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 75037) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 75037) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 75037) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 75037) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 75037) = true := by decide +kernel
theorem chunk_checked : (List.range' 71675 64).all (brOkD desc 75037) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 75037) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 75037) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 75037) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 75037) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 75037) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 75037) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 75037) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 75037 71675 71739 := isem_of_all desc 75037 71675 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B23_71675

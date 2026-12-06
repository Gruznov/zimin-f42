import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B22_62723`: parents 62723 … 62786

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 72391
(`brOkD desc 72391`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 72391 62723 62787` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B22_62723
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨68471, by decide⟩, .live ⟨68472, by decide⟩),
  (.live ⟨68473, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨68474, by decide⟩, .live ⟨68475, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨68476, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨68477, by decide⟩, .live ⟨68478, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨68479, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨68480, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨68481, by decide⟩, .live ⟨68482, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,true,true,true,false,false,false,false,true,false], .live ⟨68483, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨68484, by decide⟩, .live ⟨68485, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false,true,false], .live ⟨68486, by decide⟩),
  (.live ⟨68487, by decide⟩, .live ⟨68488, by decide⟩),
  (.live ⟨68489, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨68490, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨68491, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨68492, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨68493, by decide⟩, .live ⟨68494, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨68495, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨68496, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨68497, by decide⟩, .live ⟨68498, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨68499, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨68500, by decide⟩, .live ⟨68501, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,false,true,true,false,true,true,false,false,false,false,true,false], .live ⟨68502, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false,true,false], .live ⟨68503, by decide⟩),
  (.live ⟨68504, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨68505, by decide⟩, .live ⟨68506, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,false,false,true,true,false,true,true,false,true,false], .live ⟨68507, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨68508, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨68509, by decide⟩, .live ⟨68510, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false,true,false], .live ⟨68511, by decide⟩),
  (.live ⟨68512, by decide⟩, .live ⟨68513, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false,true,false], .live ⟨68514, by decide⟩),
  (.live ⟨68515, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨68516, by decide⟩, .live ⟨68517, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨68518, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨68519, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨68520, by decide⟩, .live ⟨68521, by decide⟩),
  (.live ⟨68522, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨68523, by decide⟩, .live ⟨68524, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false,true,false], .live ⟨68525, by decide⟩),
  (.live ⟨68526, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨68527, by decide⟩, .live ⟨68528, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,true,false,false,false,false,true,false], .live ⟨68529, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨68530, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨68531, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 62723) (.missing, .missing)
def part0 : List ℕ := [62723, 62724, 62725, 62726, 62727, 62728, 62729, 62730]
def part1 : List ℕ := [62731, 62732, 62733, 62734, 62735, 62736, 62737, 62738]
def part2 : List ℕ := [62739, 62740, 62741, 62742, 62743, 62744, 62745, 62746]
def part3 : List ℕ := [62747, 62748, 62749, 62750, 62751, 62752, 62753, 62754]
def part4 : List ℕ := [62755, 62756, 62757, 62758, 62759, 62760, 62761, 62762]
def part5 : List ℕ := [62763, 62764, 62765, 62766, 62767, 62768, 62769, 62770]
def part6 : List ℕ := [62771, 62772, 62773, 62774, 62775, 62776, 62777, 62778]
def part7 : List ℕ := [62779, 62780, 62781, 62782, 62783, 62784, 62785, 62786]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 62723 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 72391) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 72391) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 72391) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 72391) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 72391) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 72391) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 72391) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 72391) = true := by decide +kernel
theorem chunk_checked : (List.range' 62723 64).all (brOkD desc 72391) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 72391) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 72391) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 72391) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 72391) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 72391) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 72391) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 72391) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 72391 62723 62787 := isem_of_all desc 72391 62723 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B22_62723

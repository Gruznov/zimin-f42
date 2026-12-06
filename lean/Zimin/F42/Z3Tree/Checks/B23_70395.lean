import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B23_70395`: parents 70395 … 70458

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 75037
(`brOkD desc 75037`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 75037 70395 70459` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B23_70395
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,false,false], .live ⟨73787, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨73788, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨73789, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true,false,false,false], .live ⟨73790, by decide⟩),
  (.live ⟨73791, by decide⟩, .live ⟨73792, by decide⟩),
  (.live ⟨73793, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true]⟩ [true,false,false,true,false,true,false,true,true,false,false,true]),
  (.live ⟨73794, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨73795, by decide⟩, .live ⟨73796, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨73797, by decide⟩, .live ⟨73798, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨73799, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨73800, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true]⟩ [true,false,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨73801, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true,true,false,false,false], .live ⟨73802, by decide⟩),
  (.live ⟨73803, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨73804, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨73805, by decide⟩, .live ⟨73806, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,true,false,false,true,false,false,false], .live ⟨73807, by decide⟩),
  (.live ⟨73808, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,false,true,true,false,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨73809, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨73810, by decide⟩, .live ⟨73811, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨73812, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨73813, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,true,false,true,false], .live ⟨73814, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨73815, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,true,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,false,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨73816, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨73817, by decide⟩, .live ⟨73818, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨73819, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨73820, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨73821, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,false,true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨73822, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨73823, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,false,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,false,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,false,true,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨73824, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨73825, by decide⟩, .live ⟨73826, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨73827, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,true,false]⟩ [true,false,false,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨73828, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,true]⟩ [false,true,true,false,false,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true,true,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false]⟩ [true,false,false,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨73829, by decide⟩, .live ⟨73830, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 70395) (.missing, .missing)
def part0 : List ℕ := [70395, 70396, 70397, 70398, 70399, 70400, 70401, 70402]
def part1 : List ℕ := [70403, 70404, 70405, 70406, 70407, 70408, 70409, 70410]
def part2 : List ℕ := [70411, 70412, 70413, 70414, 70415, 70416, 70417, 70418]
def part3 : List ℕ := [70419, 70420, 70421, 70422, 70423, 70424, 70425, 70426]
def part4 : List ℕ := [70427, 70428, 70429, 70430, 70431, 70432, 70433, 70434]
def part5 : List ℕ := [70435, 70436, 70437, 70438, 70439, 70440, 70441, 70442]
def part6 : List ℕ := [70443, 70444, 70445, 70446, 70447, 70448, 70449, 70450]
def part7 : List ℕ := [70451, 70452, 70453, 70454, 70455, 70456, 70457, 70458]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 70395 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 75037) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 75037) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 75037) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 75037) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 75037) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 75037) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 75037) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 75037) = true := by decide +kernel
theorem chunk_checked : (List.range' 70395 64).all (brOkD desc 75037) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 75037) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 75037) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 75037) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 75037) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 75037) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 75037) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 75037) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 75037 70395 70459 := isem_of_all desc 75037 70395 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B23_70395

import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_52627`: parents 52627 … 52690

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 52627 52691` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_52627
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨60356, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨60357, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨60358, by decide⟩, .live ⟨60359, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,false,true,true,false,true,false,false,true,false,false,false], .live ⟨60360, by decide⟩),
  (.live ⟨60361, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨60362, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨60363, by decide⟩),
  (.live ⟨60364, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨60365, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨60366, by decide⟩, .live ⟨60367, by decide⟩),
  (.live ⟨60368, by decide⟩, .live ⟨60369, by decide⟩),
  (.live ⟨60370, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨60371, by decide⟩, .live ⟨60372, by decide⟩),
  (.live ⟨60373, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨60374, by decide⟩),
  (.live ⟨60375, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨60376, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,true]),
  (.live ⟨60377, by decide⟩, .live ⟨60378, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,true,true,false,false,false], .live ⟨60379, by decide⟩),
  (.live ⟨60380, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨60381, by decide⟩, .live ⟨60382, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨60383, by decide⟩),
  (.live ⟨60384, by decide⟩, .live ⟨60385, by decide⟩),
  (.live ⟨60386, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨60387, by decide⟩),
  (.live ⟨60388, by decide⟩, .live ⟨60389, by decide⟩),
  (.live ⟨60390, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨60391, by decide⟩, .live ⟨60392, by decide⟩),
  (.live ⟨60393, by decide⟩, .live ⟨60394, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨60395, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,true,true,false,false,false], .live ⟨60396, by decide⟩),
  (.live ⟨60397, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨60398, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,true,false,false,false], .live ⟨60399, by decide⟩),
  (.live ⟨60400, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨60401, by decide⟩, .live ⟨60402, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨60403, by decide⟩),
  (.live ⟨60404, by decide⟩, .live ⟨60405, by decide⟩),
  (.live ⟨60406, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨60407, by decide⟩),
  (.live ⟨60408, by decide⟩, .live ⟨60409, by decide⟩),
  (.live ⟨60410, by decide⟩, .live ⟨60411, by decide⟩),
  (.live ⟨60412, by decide⟩, .live ⟨60413, by decide⟩),
  (.live ⟨60414, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,false,true,false,false,false], .live ⟨60415, by decide⟩),
  (.live ⟨60416, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨60417, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,true,true,false,false,false], .live ⟨60418, by decide⟩),
  (.live ⟨60419, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.live ⟨60420, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,true,false,false,false], .live ⟨60421, by decide⟩),
  (.live ⟨60422, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨60423, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 52627) (.missing, .missing)
def part0 : List ℕ := [52627, 52628, 52629, 52630, 52631, 52632, 52633, 52634]
def part1 : List ℕ := [52635, 52636, 52637, 52638, 52639, 52640, 52641, 52642]
def part2 : List ℕ := [52643, 52644, 52645, 52646, 52647, 52648, 52649, 52650]
def part3 : List ℕ := [52651, 52652, 52653, 52654, 52655, 52656, 52657, 52658]
def part4 : List ℕ := [52659, 52660, 52661, 52662, 52663, 52664, 52665, 52666]
def part5 : List ℕ := [52667, 52668, 52669, 52670, 52671, 52672, 52673, 52674]
def part6 : List ℕ := [52675, 52676, 52677, 52678, 52679, 52680, 52681, 52682]
def part7 : List ℕ := [52683, 52684, 52685, 52686, 52687, 52688, 52689, 52690]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 52627 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 52627 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 52627 52691 := isem_of_all desc 62275 52627 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_52627

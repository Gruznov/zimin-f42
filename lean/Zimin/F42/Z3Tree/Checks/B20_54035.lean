import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_54035`: parents 54035 … 54098

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 54035 54099` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_54035
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨61639, by decide⟩, .live ⟨61640, by decide⟩),
  (.live ⟨61641, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨61642, by decide⟩, .live ⟨61643, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨61644, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨61645, by decide⟩, .live ⟨61646, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨61647, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨61648, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨61649, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨61650, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,false,true,true,false], .live ⟨61651, by decide⟩),
  (.live ⟨61652, by decide⟩, .live ⟨61653, by decide⟩),
  (.live ⟨61654, by decide⟩, .live ⟨61655, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,true,false], .live ⟨61656, by decide⟩),
  (.live ⟨61657, by decide⟩, .live ⟨61658, by decide⟩),
  (.live ⟨61659, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨61660, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨61661, by decide⟩, .live ⟨61662, by decide⟩),
  (.live ⟨61663, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨61664, by decide⟩),
  (.live ⟨61665, by decide⟩, .live ⟨61666, by decide⟩),
  (.live ⟨61667, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨61668, by decide⟩, .live ⟨61669, by decide⟩),
  (.live ⟨61670, by decide⟩, .live ⟨61671, by decide⟩),
  (.live ⟨61672, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨61673, by decide⟩, .live ⟨61674, by decide⟩),
  (.live ⟨61675, by decide⟩, .live ⟨61676, by decide⟩),
  (.live ⟨61677, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨61678, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨61679, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨61680, by decide⟩, .live ⟨61681, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨61682, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false,false,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨61683, by decide⟩, .live ⟨61684, by decide⟩),
  (.live ⟨61685, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨61686, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨61687, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨61688, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨61689, by decide⟩, .live ⟨61690, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨61691, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨61692, by decide⟩),
  (.live ⟨61693, by decide⟩, .live ⟨61694, by decide⟩),
  (.live ⟨61695, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨61696, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨61697, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨61698, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨61699, by decide⟩, .live ⟨61700, by decide⟩),
  (.live ⟨61701, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨61702, by decide⟩),
  (.live ⟨61703, by decide⟩, .live ⟨61704, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 54035) (.missing, .missing)
def part0 : List ℕ := [54035, 54036, 54037, 54038, 54039, 54040, 54041, 54042]
def part1 : List ℕ := [54043, 54044, 54045, 54046, 54047, 54048, 54049, 54050]
def part2 : List ℕ := [54051, 54052, 54053, 54054, 54055, 54056, 54057, 54058]
def part3 : List ℕ := [54059, 54060, 54061, 54062, 54063, 54064, 54065, 54066]
def part4 : List ℕ := [54067, 54068, 54069, 54070, 54071, 54072, 54073, 54074]
def part5 : List ℕ := [54075, 54076, 54077, 54078, 54079, 54080, 54081, 54082]
def part6 : List ℕ := [54083, 54084, 54085, 54086, 54087, 54088, 54089, 54090]
def part7 : List ℕ := [54091, 54092, 54093, 54094, 54095, 54096, 54097, 54098]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 54035 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 54035 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 54035 54099 := isem_of_all desc 62275 54035 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_54035

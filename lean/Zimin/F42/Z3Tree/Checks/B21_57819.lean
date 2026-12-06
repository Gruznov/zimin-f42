import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_57819`: parents 57819 … 57882

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 57819 57883` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_57819
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨64669, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨64670, by decide⟩, .live ⟨64671, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨64672, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨64673, by decide⟩, .live ⟨64674, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,false], .live ⟨64675, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨64676, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false,true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨64677, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨64678, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨64679, by decide⟩, .live ⟨64680, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨64681, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨64682, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨64683, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨64684, by decide⟩, .live ⟨64685, by decide⟩),
  (.live ⟨64686, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨64687, by decide⟩, .live ⟨64688, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨64689, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨64690, by decide⟩, .live ⟨64691, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨64692, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨64693, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨64694, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨64695, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨64696, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨64697, by decide⟩, .live ⟨64698, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨64699, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨64700, by decide⟩, .live ⟨64701, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨64702, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨64703, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨64704, by decide⟩, .live ⟨64705, by decide⟩),
  (.live ⟨64706, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false,false,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨64707, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨64708, by decide⟩),
  (.live ⟨64709, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨64710, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨64711, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨64712, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨64713, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨64714, by decide⟩, .live ⟨64715, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨64716, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,true,true,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 57819) (.missing, .missing)
def part0 : List ℕ := [57819, 57820, 57821, 57822, 57823, 57824, 57825, 57826]
def part1 : List ℕ := [57827, 57828, 57829, 57830, 57831, 57832, 57833, 57834]
def part2 : List ℕ := [57835, 57836, 57837, 57838, 57839, 57840, 57841, 57842]
def part3 : List ℕ := [57843, 57844, 57845, 57846, 57847, 57848, 57849, 57850]
def part4 : List ℕ := [57851, 57852, 57853, 57854, 57855, 57856, 57857, 57858]
def part5 : List ℕ := [57859, 57860, 57861, 57862, 57863, 57864, 57865, 57866]
def part6 : List ℕ := [57867, 57868, 57869, 57870, 57871, 57872, 57873, 57874]
def part7 : List ℕ := [57875, 57876, 57877, 57878, 57879, 57880, 57881, 57882]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 57819 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 57819 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 57819 57883 := isem_of_all desc 68187 57819 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_57819

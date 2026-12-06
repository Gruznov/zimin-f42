import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B22_66563`: parents 66563 … 66626

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 72391
(`brOkD desc 72391`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 72391 66563 66627` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B22_66563
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨71231, by decide⟩, .live ⟨71232, by decide⟩),
  (.live ⟨71233, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨71234, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,false,true,true,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨71235, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨71236, by decide⟩, .live ⟨71237, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨71238, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨71239, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨71240, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨71241, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨71242, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨71243, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨71244, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨71245, by decide⟩, .live ⟨71246, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨71247, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨71248, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨71249, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨71250, by decide⟩),
  (.live ⟨71251, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨71252, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨71253, by decide⟩, .live ⟨71254, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨71255, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨71256, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨71257, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨71258, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨71259, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,false,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,false,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨71260, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨71261, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,true,true]⟩ [false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨71262, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨71263, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨71264, by decide⟩, .live ⟨71265, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true]⟩ [true,false,false,true,false,true,true,true,false,false,true]),
  (.live ⟨71266, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨71267, by decide⟩, .live ⟨71268, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false]⟩ [true,false,false,true,true,true,false,true,false,false,true]),
  (.live ⟨71269, by decide⟩, .live ⟨71270, by decide⟩),
  (.live ⟨71271, by decide⟩, .live ⟨71272, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨71273, by decide⟩, .live ⟨71274, by decide⟩),
  (.live ⟨71275, by decide⟩, .live ⟨71276, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,true,true,true]⟩ [true,false,false,true,true,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨71277, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨71278, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨71279, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,true]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 66563) (.missing, .missing)
def part0 : List ℕ := [66563, 66564, 66565, 66566, 66567, 66568, 66569, 66570]
def part1 : List ℕ := [66571, 66572, 66573, 66574, 66575, 66576, 66577, 66578]
def part2 : List ℕ := [66579, 66580, 66581, 66582, 66583, 66584, 66585, 66586]
def part3 : List ℕ := [66587, 66588, 66589, 66590, 66591, 66592, 66593, 66594]
def part4 : List ℕ := [66595, 66596, 66597, 66598, 66599, 66600, 66601, 66602]
def part5 : List ℕ := [66603, 66604, 66605, 66606, 66607, 66608, 66609, 66610]
def part6 : List ℕ := [66611, 66612, 66613, 66614, 66615, 66616, 66617, 66618]
def part7 : List ℕ := [66619, 66620, 66621, 66622, 66623, 66624, 66625, 66626]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 66563 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 72391) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 72391) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 72391) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 72391) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 72391) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 72391) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 72391) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 72391) = true := by decide +kernel
theorem chunk_checked : (List.range' 66563 64).all (brOkD desc 72391) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 72391) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 72391) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 72391) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 72391) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 72391) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 72391) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 72391) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 72391 66563 66627 := isem_of_all desc 72391 66563 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B22_66563

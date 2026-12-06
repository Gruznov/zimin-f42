import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_53587`: parents 53587 … 53650

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 53587 53651` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_53587
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,true,true,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false,true,false,false,true]),
  (.live ⟨61224, by decide⟩, .live ⟨61225, by decide⟩),
  (.live ⟨61226, by decide⟩, .live ⟨61227, by decide⟩),
  (.live ⟨61228, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨61229, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨61230, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨61231, by decide⟩, .live ⟨61232, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,true,false,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,false,true,false,true,true,false,false,true]),
  (.live ⟨61233, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨61234, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨61235, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨61236, by decide⟩),
  (.live ⟨61237, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨61238, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,true,false,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,true,false,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨61239, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,false], .live ⟨61240, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨61241, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,true,true,false,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨61242, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨61243, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨61244, by decide⟩, .live ⟨61245, by decide⟩),
  (.live ⟨61246, by decide⟩, .live ⟨61247, by decide⟩),
  (.live ⟨61248, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨61249, by decide⟩, .live ⟨61250, by decide⟩),
  (.live ⟨61251, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨61252, by decide⟩, .live ⟨61253, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,false,true,false]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨61254, by decide⟩),
  (.live ⟨61255, by decide⟩, .live ⟨61256, by decide⟩),
  (.live ⟨61257, by decide⟩, .live ⟨61258, by decide⟩),
  (.live ⟨61259, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨61260, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,true,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨61261, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,true,true,false]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false,true,false,false,true]),
  (.live ⟨61262, by decide⟩, .live ⟨61263, by decide⟩),
  (.live ⟨61264, by decide⟩, .live ⟨61265, by decide⟩),
  (.live ⟨61266, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨61267, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨61268, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨61269, by decide⟩, .live ⟨61270, by decide⟩),
  (.live ⟨61271, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨61272, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨61273, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨61274, by decide⟩),
  (.live ⟨61275, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨61276, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨61277, by decide⟩, .live ⟨61278, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,true,false], .live ⟨61279, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 53587) (.missing, .missing)
def part0 : List ℕ := [53587, 53588, 53589, 53590, 53591, 53592, 53593, 53594]
def part1 : List ℕ := [53595, 53596, 53597, 53598, 53599, 53600, 53601, 53602]
def part2 : List ℕ := [53603, 53604, 53605, 53606, 53607, 53608, 53609, 53610]
def part3 : List ℕ := [53611, 53612, 53613, 53614, 53615, 53616, 53617, 53618]
def part4 : List ℕ := [53619, 53620, 53621, 53622, 53623, 53624, 53625, 53626]
def part5 : List ℕ := [53627, 53628, 53629, 53630, 53631, 53632, 53633, 53634]
def part6 : List ℕ := [53635, 53636, 53637, 53638, 53639, 53640, 53641, 53642]
def part7 : List ℕ := [53643, 53644, 53645, 53646, 53647, 53648, 53649, 53650]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 53587 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 53587 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 53587 53651 := isem_of_all desc 62275 53587 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_53587

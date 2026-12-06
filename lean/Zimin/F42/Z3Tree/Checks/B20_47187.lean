import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_47187`: parents 47187 … 47250

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 47187 47251` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_47187
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨55561, by decide⟩, .live ⟨55562, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false,true,false], .live ⟨55563, by decide⟩),
  (.live ⟨55564, by decide⟩, .live ⟨55565, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨55566, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨55567, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨55568, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨55569, by decide⟩, .live ⟨55570, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨55571, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨55572, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨55573, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨55574, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨55575, by decide⟩, .live ⟨55576, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨55577, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨55578, by decide⟩, .live ⟨55579, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false,false,true,false], .live ⟨55580, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true,false], .live ⟨55581, by decide⟩),
  (.live ⟨55582, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨55583, by decide⟩, .live ⟨55584, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,true,true,false,true,false], .live ⟨55585, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨55586, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨55587, by decide⟩, .live ⟨55588, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false,true,false], .live ⟨55589, by decide⟩),
  (.live ⟨55590, by decide⟩, .live ⟨55591, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,true,false], .live ⟨55592, by decide⟩),
  (.live ⟨55593, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨55594, by decide⟩, .live ⟨55595, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨55596, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨55597, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨55598, by decide⟩, .live ⟨55599, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨55600, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨55601, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨55602, by decide⟩, .live ⟨55603, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,false], .live ⟨55604, by decide⟩),
  (.live ⟨55605, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨55606, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨55607, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨55608, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨55609, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨55610, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨55611, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨55612, by decide⟩),
  (.live ⟨55613, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨55614, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨55615, by decide⟩, .live ⟨55616, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨55617, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨55618, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 47187) (.missing, .missing)
def part0 : List ℕ := [47187, 47188, 47189, 47190, 47191, 47192, 47193, 47194]
def part1 : List ℕ := [47195, 47196, 47197, 47198, 47199, 47200, 47201, 47202]
def part2 : List ℕ := [47203, 47204, 47205, 47206, 47207, 47208, 47209, 47210]
def part3 : List ℕ := [47211, 47212, 47213, 47214, 47215, 47216, 47217, 47218]
def part4 : List ℕ := [47219, 47220, 47221, 47222, 47223, 47224, 47225, 47226]
def part5 : List ℕ := [47227, 47228, 47229, 47230, 47231, 47232, 47233, 47234]
def part6 : List ℕ := [47235, 47236, 47237, 47238, 47239, 47240, 47241, 47242]
def part7 : List ℕ := [47243, 47244, 47245, 47246, 47247, 47248, 47249, 47250]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 47187 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 47187 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 47187 47251 := isem_of_all desc 62275 47187 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_47187

import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_50579`: parents 50579 … 50642

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 50579 50643` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_50579
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨58571, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨58572, by decide⟩, .live ⟨58573, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨58574, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨58575, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨58576, by decide⟩, .live ⟨58577, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,false,false,true,true,false,false,false], .live ⟨58578, by decide⟩),
  (.live ⟨58579, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨58580, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,false], .live ⟨58581, by decide⟩),
  (.live ⟨58582, by decide⟩, .live ⟨58583, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨58584, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨58585, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨58586, by decide⟩, .live ⟨58587, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,true,true,true,true,true,false,false,true,false], .live ⟨58588, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,true,true,true,true,false,false,false], .live ⟨58589, by decide⟩),
  (.live ⟨58590, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨58591, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨58592, by decide⟩),
  (.live ⟨58593, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨58594, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨58595, by decide⟩, .live ⟨58596, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true]⟩ [false,true,true,false,false,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨58597, by decide⟩),
  (.live ⟨58598, by decide⟩, .live ⟨58599, by decide⟩),
  (.live ⟨58600, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨58601, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨58602, by decide⟩, .live ⟨58603, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨58604, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨58605, by decide⟩),
  (.live ⟨58606, by decide⟩, .live ⟨58607, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨58608, by decide⟩, .live ⟨58609, by decide⟩),
  (.live ⟨58610, by decide⟩, .live ⟨58611, by decide⟩),
  (.live ⟨58612, by decide⟩, .live ⟨58613, by decide⟩),
  (.live ⟨58614, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨58615, by decide⟩, .live ⟨58616, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨58617, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨58618, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,true,false]⟩ [true,false,false,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨58619, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,true]⟩ [false,true,true,false,false,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false]⟩ [true,false,false,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨58620, by decide⟩, .live ⟨58621, by decide⟩),
  (.live ⟨58622, by decide⟩, .live ⟨58623, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨58624, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨58625, by decide⟩, .live ⟨58626, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨58627, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨58628, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨58629, by decide⟩, .live ⟨58630, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,true,false]⟩ [false,true,true,false,true,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,false], .live ⟨58631, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 50579) (.missing, .missing)
def part0 : List ℕ := [50579, 50580, 50581, 50582, 50583, 50584, 50585, 50586]
def part1 : List ℕ := [50587, 50588, 50589, 50590, 50591, 50592, 50593, 50594]
def part2 : List ℕ := [50595, 50596, 50597, 50598, 50599, 50600, 50601, 50602]
def part3 : List ℕ := [50603, 50604, 50605, 50606, 50607, 50608, 50609, 50610]
def part4 : List ℕ := [50611, 50612, 50613, 50614, 50615, 50616, 50617, 50618]
def part5 : List ℕ := [50619, 50620, 50621, 50622, 50623, 50624, 50625, 50626]
def part6 : List ℕ := [50627, 50628, 50629, 50630, 50631, 50632, 50633, 50634]
def part7 : List ℕ := [50635, 50636, 50637, 50638, 50639, 50640, 50641, 50642]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 50579 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 50579 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 50579 50643 := isem_of_all desc 62275 50579 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_50579

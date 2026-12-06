import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_49427`: parents 49427 … 49490

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 49427 49491` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_49427
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false,false,true,true,true,true]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,true,false], .live ⟨57574, by decide⟩),
  (.live ⟨57575, by decide⟩, .live ⟨57576, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false,true,true,true,true,true]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨57577, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨57578, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨57579, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨57580, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨57581, by decide⟩, .live ⟨57582, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨57583, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨57584, by decide⟩, .live ⟨57585, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨57586, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨57587, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨57588, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨57589, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨57590, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨57591, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨57592, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,true,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨57593, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,true,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨57594, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨57595, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,false,true,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨57596, by decide⟩, .live ⟨57597, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨57598, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,true,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨57599, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨57600, by decide⟩, .live ⟨57601, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,true,true,true,false,false,true]),
  (.live ⟨57602, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨57603, by decide⟩, .live ⟨57604, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,false,true,false,false,true]),
  (.live ⟨57605, by decide⟩, .live ⟨57606, by decide⟩),
  (.live ⟨57607, by decide⟩, .live ⟨57608, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨57609, by decide⟩, .live ⟨57610, by decide⟩),
  (.live ⟨57611, by decide⟩, .live ⟨57612, by decide⟩),
  (.live ⟨57613, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨57614, by decide⟩, .live ⟨57615, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨57616, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨57617, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨57618, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,false,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,true,false,false,true]),
  (.live ⟨57619, by decide⟩, .live ⟨57620, by decide⟩),
  (.live ⟨57621, by decide⟩, .live ⟨57622, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 49427) (.missing, .missing)
def part0 : List ℕ := [49427, 49428, 49429, 49430, 49431, 49432, 49433, 49434]
def part1 : List ℕ := [49435, 49436, 49437, 49438, 49439, 49440, 49441, 49442]
def part2 : List ℕ := [49443, 49444, 49445, 49446, 49447, 49448, 49449, 49450]
def part3 : List ℕ := [49451, 49452, 49453, 49454, 49455, 49456, 49457, 49458]
def part4 : List ℕ := [49459, 49460, 49461, 49462, 49463, 49464, 49465, 49466]
def part5 : List ℕ := [49467, 49468, 49469, 49470, 49471, 49472, 49473, 49474]
def part6 : List ℕ := [49475, 49476, 49477, 49478, 49479, 49480, 49481, 49482]
def part7 : List ℕ := [49483, 49484, 49485, 49486, 49487, 49488, 49489, 49490]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 49427 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 49427 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 49427 49491 := isem_of_all desc 62275 49427 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_49427

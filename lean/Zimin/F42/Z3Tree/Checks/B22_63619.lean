import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B22_63619`: parents 63619 … 63682

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 72391
(`brOkD desc 72391`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 72391 63619 63683` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B22_63619
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨69134, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true]⟩ [false,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,false,true,false,true,true,true]),
  (.live ⟨69135, by decide⟩, .live ⟨69136, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨69137, by decide⟩, .live ⟨69138, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨69139, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false]⟩ [false,true,true,false,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,true,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,false,false,false], .live ⟨69140, by decide⟩),
  (.live ⟨69141, by decide⟩, .live ⟨69142, by decide⟩),
  (.live ⟨69143, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,false,true,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,true]),
  (.live ⟨69144, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,false,true,false], .live ⟨69145, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨69146, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨69147, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨69148, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,false,true,true,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,true]⟩ [false,true,true,false,false,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,false,true,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨69149, by decide⟩, .live ⟨69150, by decide⟩),
  (.live ⟨69151, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨69152, by decide⟩, .live ⟨69153, by decide⟩),
  (.live ⟨69154, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,true,true,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨69155, by decide⟩, .live ⟨69156, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,true,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨69157, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false], .live ⟨69158, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨69159, by decide⟩, .live ⟨69160, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,false,true,true,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨69161, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,true,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,true,false,false,false], .live ⟨69162, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨69163, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨69164, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨69165, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨69166, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨69167, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,false,true,false], .live ⟨69168, by decide⟩),
  (.live ⟨69169, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨69170, by decide⟩, .live ⟨69171, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,false,true,true,false,true,false], .live ⟨69172, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨69173, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨69174, by decide⟩, .live ⟨69175, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,true,false], .live ⟨69176, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨69177, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨69178, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,true,true,false,false,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 63619) (.missing, .missing)
def part0 : List ℕ := [63619, 63620, 63621, 63622, 63623, 63624, 63625, 63626]
def part1 : List ℕ := [63627, 63628, 63629, 63630, 63631, 63632, 63633, 63634]
def part2 : List ℕ := [63635, 63636, 63637, 63638, 63639, 63640, 63641, 63642]
def part3 : List ℕ := [63643, 63644, 63645, 63646, 63647, 63648, 63649, 63650]
def part4 : List ℕ := [63651, 63652, 63653, 63654, 63655, 63656, 63657, 63658]
def part5 : List ℕ := [63659, 63660, 63661, 63662, 63663, 63664, 63665, 63666]
def part6 : List ℕ := [63667, 63668, 63669, 63670, 63671, 63672, 63673, 63674]
def part7 : List ℕ := [63675, 63676, 63677, 63678, 63679, 63680, 63681, 63682]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 63619 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 72391) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 72391) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 72391) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 72391) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 72391) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 72391) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 72391) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 72391) = true := by decide +kernel
theorem chunk_checked : (List.range' 63619 64).all (brOkD desc 72391) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 72391) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 72391) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 72391) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 72391) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 72391) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 72391) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 72391) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 72391 63619 63683 := isem_of_all desc 72391 63619 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B22_63619

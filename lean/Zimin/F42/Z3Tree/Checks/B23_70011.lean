import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B23_70011`: parents 70011 … 70074

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 75037
(`brOkD desc 75037`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 75037 70011 70075` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B23_70011
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨73537, by decide⟩, .live ⟨73538, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨73539, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,true,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,true,false,false,false], .live ⟨73540, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨73541, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨73542, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨73543, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨73544, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false,true,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,true,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,true]⟩ [false,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,false,true,true,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,true,true,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨73545, by decide⟩, .live ⟨73546, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨73547, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨73548, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨73549, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false,true,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨73550, by decide⟩, .live ⟨73551, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨73552, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨73553, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨73554, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,true,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨73555, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨73556, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨73557, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨73558, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false,true,true,false,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,true,false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨73559, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨73560, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨73561, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨73562, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨73563, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,false,true,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,true]),
  (.live ⟨73564, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,false,true,false], .live ⟨73565, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨73566, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨73567, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨73568, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,true,true,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,true]⟩ [false,true,true,false,false,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false,true,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨73569, by decide⟩, .live ⟨73570, by decide⟩),
  (.live ⟨73571, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,true,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 70011) (.missing, .missing)
def part0 : List ℕ := [70011, 70012, 70013, 70014, 70015, 70016, 70017, 70018]
def part1 : List ℕ := [70019, 70020, 70021, 70022, 70023, 70024, 70025, 70026]
def part2 : List ℕ := [70027, 70028, 70029, 70030, 70031, 70032, 70033, 70034]
def part3 : List ℕ := [70035, 70036, 70037, 70038, 70039, 70040, 70041, 70042]
def part4 : List ℕ := [70043, 70044, 70045, 70046, 70047, 70048, 70049, 70050]
def part5 : List ℕ := [70051, 70052, 70053, 70054, 70055, 70056, 70057, 70058]
def part6 : List ℕ := [70059, 70060, 70061, 70062, 70063, 70064, 70065, 70066]
def part7 : List ℕ := [70067, 70068, 70069, 70070, 70071, 70072, 70073, 70074]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 70011 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 75037) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 75037) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 75037) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 75037) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 75037) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 75037) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 75037) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 75037) = true := by decide +kernel
theorem chunk_checked : (List.range' 70011 64).all (brOkD desc 75037) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 75037) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 75037) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 75037) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 75037) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 75037) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 75037) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 75037) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 75037 70011 70075 := isem_of_all desc 75037 70011 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B23_70011

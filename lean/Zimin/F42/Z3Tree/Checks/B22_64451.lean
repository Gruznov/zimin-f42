import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B22_64451`: parents 64451 … 64514

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 72391
(`brOkD desc 72391`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 72391 64451 64515` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B22_64451
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨69755, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨69756, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,false,true,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.live ⟨69757, by decide⟩, .live ⟨69758, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨69759, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,false,true,false,false,false], .live ⟨69760, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨69761, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,false,true,false,false,true,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨69762, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,true,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨69763, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,true,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨69764, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,true,false,true,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,false,false,true,false,false,true,true,true,true,true,true]⟩ [false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,true,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false,false,false,false,true,true,true,true]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,false], .live ⟨69765, by decide⟩),
  (.live ⟨69766, by decide⟩, .live ⟨69767, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false,false,false,true,true,true,true,true]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨69768, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false,false,true,true,true,true,true,true]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨69769, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨69770, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨69771, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,true,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨69772, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,false,true,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨69773, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨69774, by decide⟩, .live ⟨69775, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨69776, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨69777, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨69778, by decide⟩, .live ⟨69779, by decide⟩),
  (.live ⟨69780, by decide⟩, .live ⟨69781, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,false,true,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨69782, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨69783, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨69784, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,false,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨69785, by decide⟩, .live ⟨69786, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 64451) (.missing, .missing)
def part0 : List ℕ := [64451, 64452, 64453, 64454, 64455, 64456, 64457, 64458]
def part1 : List ℕ := [64459, 64460, 64461, 64462, 64463, 64464, 64465, 64466]
def part2 : List ℕ := [64467, 64468, 64469, 64470, 64471, 64472, 64473, 64474]
def part3 : List ℕ := [64475, 64476, 64477, 64478, 64479, 64480, 64481, 64482]
def part4 : List ℕ := [64483, 64484, 64485, 64486, 64487, 64488, 64489, 64490]
def part5 : List ℕ := [64491, 64492, 64493, 64494, 64495, 64496, 64497, 64498]
def part6 : List ℕ := [64499, 64500, 64501, 64502, 64503, 64504, 64505, 64506]
def part7 : List ℕ := [64507, 64508, 64509, 64510, 64511, 64512, 64513, 64514]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 64451 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 72391) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 72391) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 72391) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 72391) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 72391) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 72391) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 72391) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 72391) = true := by decide +kernel
theorem chunk_checked : (List.range' 64451 64).all (brOkD desc 72391) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 72391) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 72391) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 72391) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 72391) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 72391) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 72391) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 72391) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 72391 64451 64515 := isem_of_all desc 72391 64451 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B22_64451

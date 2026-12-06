import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B23_72379`: parents 72379 … 72390

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 75037
(`brOkD desc 75037`), in 2 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 75037 72379 72391` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B23_72379
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨75030, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,true,false,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨75031, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨75032, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨75033, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨75034, by decide⟩, .live ⟨75035, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨75036, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,true,false,false,true,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 72379) (.missing, .missing)
def part0 : List ℕ := [72379, 72380, 72381, 72382, 72383, 72384, 72385, 72386]
def part1 : List ℕ := [72387, 72388, 72389, 72390]
def allParts : List ℕ := part0 ++ (part1)
theorem parts_exact : allParts = List.range' 72379 12 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 75037) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 75037) = true := by decide +kernel
theorem chunk_checked : (List.range' 72379 12).all (brOkD desc 75037) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 75037) part0 (part1)).mpr ⟨part0_checked, part1_checked⟩
theorem chunk_sem : ISem 75037 72379 72391 := isem_of_all desc 75037 72379 12 chunk_checked
end Zimin.F42.Z3Tree.Checks.B23_72379

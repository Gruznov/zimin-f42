import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_54803`: parents 54803 … 54810

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 1 explicit part of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` — its
meaning, `ISem 62275 54803 54811` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_54803
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨62267, by decide⟩),
  (.live ⟨62268, by decide⟩, .live ⟨62269, by decide⟩),
  (.live ⟨62270, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,false]⟩ [false,true,true,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,true,false,false,true,true,true]),
  (.live ⟨62271, by decide⟩, .live ⟨62272, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨62273, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false]⟩ [false,true,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,true,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨62274, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 54803) (.missing, .missing)
def part0 : List ℕ := [54803, 54804, 54805, 54806, 54807, 54808, 54809, 54810]
def allParts : List ℕ := part0
theorem parts_exact : allParts = List.range' 54803 8 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 54803 8).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact part0_checked
theorem chunk_sem : ISem 62275 54803 54811 := isem_of_all desc 62275 54803 8 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_54803

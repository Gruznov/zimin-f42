import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B19_42979`: parents 42979 … 43106

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 54811
(`brOkD desc 54811`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 54811 42979 43107` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B19_42979
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨51633, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨51634, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨51635, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨51636, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨51637, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨51638, by decide⟩, .live ⟨51639, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,true,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,false,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨51640, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨51641, by decide⟩, .live ⟨51642, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,true,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,false,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨51643, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨51644, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,true,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨51645, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨51646, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨51647, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨51648, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨51649, by decide⟩, .live ⟨51650, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨51651, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,true,true,true,false,false]⟩ [false,true,true,false,true,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨51652, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨51653, by decide⟩, .live ⟨51654, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨51655, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨51656, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨51657, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨51658, by decide⟩, .live ⟨51659, by decide⟩),
  (.live ⟨51660, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨51661, by decide⟩, .live ⟨51662, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨51663, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨51664, by decide⟩, .live ⟨51665, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨51666, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨51667, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨51668, by decide⟩, .live ⟨51669, by decide⟩),
  (.live ⟨51670, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨51671, by decide⟩),
  (.live ⟨51672, by decide⟩, .live ⟨51673, by decide⟩),
  (.live ⟨51674, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true,true,false,false,false]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨51675, by decide⟩, .live ⟨51676, by decide⟩),
  (.live ⟨51677, by decide⟩, .live ⟨51678, by decide⟩),
  (.live ⟨51679, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨51680, by decide⟩, .live ⟨51681, by decide⟩),
  (.live ⟨51682, by decide⟩, .live ⟨51683, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨51684, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨51685, by decide⟩, .live ⟨51686, by decide⟩),
  (.live ⟨51687, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true,true,true,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨51688, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨51689, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨51690, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨51691, by decide⟩, .live ⟨51692, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,true,false,true,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true]),
  (.live ⟨51693, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,true,true,false,true,false]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨51694, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true,true,false,true,true,false]⟩ [true,false,false,true,true,true,false,false,false,false,true,true,false,true,true,false,true,false,false,true]),
  (.live ⟨51695, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,true,false,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,true,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨51696, by decide⟩, .live ⟨51697, by decide⟩),
  (.live ⟨51698, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,true,true,false,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,false,true,true,false,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨51699, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,false,true,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨51700, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,false,true,true,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false,true,false,false,true]),
  (.live ⟨51701, by decide⟩, .live ⟨51702, by decide⟩),
  (.live ⟨51703, by decide⟩, .live ⟨51704, by decide⟩),
  (.live ⟨51705, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨51706, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨51707, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨51708, by decide⟩, .live ⟨51709, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,true,false,true,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,false,true,false,true,true,false,false,true]),
  (.live ⟨51710, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨51711, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true,true,false,true,true,false]⟩ [true,false,false,true,true,true,true,false,false,false,true,true,false,true,true,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨51712, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨51713, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true,false,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨51714, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨51715, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨51716, by decide⟩),
  (.live ⟨51717, by decide⟩, .live ⟨51718, by decide⟩),
  (.live ⟨51719, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true,true,false,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,false,true,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨51720, by decide⟩),
  (.live ⟨51721, by decide⟩, .live ⟨51722, by decide⟩),
  (.live ⟨51723, by decide⟩, .live ⟨51724, by decide⟩),
  (.live ⟨51725, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨51726, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 42979) (.missing, .missing)
def part0 : List ℕ := [42979, 42980, 42981, 42982, 42983, 42984, 42985, 42986, 42987, 42988, 42989, 42990, 42991, 42992, 42993, 42994]
def part1 : List ℕ := [42995, 42996, 42997, 42998, 42999, 43000, 43001, 43002, 43003, 43004, 43005, 43006, 43007, 43008, 43009, 43010]
def part2 : List ℕ := [43011, 43012, 43013, 43014, 43015, 43016, 43017, 43018, 43019, 43020, 43021, 43022, 43023, 43024, 43025, 43026]
def part3 : List ℕ := [43027, 43028, 43029, 43030, 43031, 43032, 43033, 43034, 43035, 43036, 43037, 43038, 43039, 43040, 43041, 43042]
def part4 : List ℕ := [43043, 43044, 43045, 43046, 43047, 43048, 43049, 43050, 43051, 43052, 43053, 43054, 43055, 43056, 43057, 43058]
def part5 : List ℕ := [43059, 43060, 43061, 43062, 43063, 43064, 43065, 43066, 43067, 43068, 43069, 43070, 43071, 43072, 43073, 43074]
def part6 : List ℕ := [43075, 43076, 43077, 43078, 43079, 43080, 43081, 43082, 43083, 43084, 43085, 43086, 43087, 43088, 43089, 43090]
def part7 : List ℕ := [43091, 43092, 43093, 43094, 43095, 43096, 43097, 43098, 43099, 43100, 43101, 43102, 43103, 43104, 43105, 43106]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 42979 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 54811) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 54811) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 54811) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 54811) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 54811) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 54811) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 54811) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 54811) = true := by decide +kernel
theorem chunk_checked : (List.range' 42979 128).all (brOkD desc 54811) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 54811) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 54811) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 54811) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 54811) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 54811) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 54811) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 54811) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 54811 42979 43107 := isem_of_all desc 54811 42979 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B19_42979

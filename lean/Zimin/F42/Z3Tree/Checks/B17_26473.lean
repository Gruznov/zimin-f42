import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B17_26473`: parents 26473 … 26600

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 37411
(`brOkD desc 37411`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 37411 26473 26601` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B17_26473
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨34651, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨34652, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨34653, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨34654, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨34655, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,true,true,false,false,true,false], .live ⟨34656, by decide⟩),
  (.live ⟨34657, by decide⟩, .live ⟨34658, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,true,false,false,false,true,false], .live ⟨34659, by decide⟩),
  (.live ⟨34660, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨34661, by decide⟩),
  (.live ⟨34662, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨34663, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨34664, by decide⟩),
  (.live ⟨34665, by decide⟩, .live ⟨34666, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨34667, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨34668, by decide⟩),
  (.live ⟨34669, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨34670, by decide⟩, .live ⟨34671, by decide⟩),
  (.live ⟨34672, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨34673, by decide⟩, .live ⟨34674, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨34675, by decide⟩),
  (.live ⟨34676, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,false], .live ⟨34677, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨34678, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨34679, by decide⟩, .live ⟨34680, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨34681, by decide⟩),
  (.live ⟨34682, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨34683, by decide⟩, .live ⟨34684, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨34685, by decide⟩),
  (.live ⟨34686, by decide⟩, .live ⟨34687, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨34688, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨34689, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨34690, by decide⟩, .live ⟨34691, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,false], .live ⟨34692, by decide⟩),
  (.live ⟨34693, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨34694, by decide⟩, .live ⟨34695, by decide⟩),
  (.live ⟨34696, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨34697, by decide⟩, .live ⟨34698, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨34699, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨34700, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨34701, by decide⟩, .live ⟨34702, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,false], .live ⟨34703, by decide⟩),
  (.live ⟨34704, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨34705, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨34706, by decide⟩, .live ⟨34707, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨34708, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨34709, by decide⟩, .live ⟨34710, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨34711, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨34712, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨34713, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨34714, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,false], .live ⟨34715, by decide⟩),
  (.live ⟨34716, by decide⟩, .live ⟨34717, by decide⟩),
  (.live ⟨34718, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨34719, by decide⟩, .live ⟨34720, by decide⟩),
  (.live ⟨34721, by decide⟩, .live ⟨34722, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,true,false], .live ⟨34723, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨34724, by decide⟩, .live ⟨34725, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨34726, by decide⟩),
  (.live ⟨34727, by decide⟩, .live ⟨34728, by decide⟩),
  (.live ⟨34729, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨34730, by decide⟩, .live ⟨34731, by decide⟩),
  (.live ⟨34732, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨34733, by decide⟩, .live ⟨34734, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨34735, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨34736, by decide⟩, .live ⟨34737, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨34738, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨34739, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨34740, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨34741, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,true,true,false], .live ⟨34742, by decide⟩),
  (.live ⟨34743, by decide⟩, .live ⟨34744, by decide⟩),
  (.live ⟨34745, by decide⟩, .live ⟨34746, by decide⟩),
  (.live ⟨34747, by decide⟩, .live ⟨34748, by decide⟩),
  (.live ⟨34749, by decide⟩, .live ⟨34750, by decide⟩),
  (.live ⟨34751, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨34752, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨34753, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨34754, by decide⟩, .live ⟨34755, by decide⟩),
  (.live ⟨34756, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨34757, by decide⟩),
  (.live ⟨34758, by decide⟩, .live ⟨34759, by decide⟩),
  (.live ⟨34760, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨34761, by decide⟩, .live ⟨34762, by decide⟩),
  (.live ⟨34763, by decide⟩, .live ⟨34764, by decide⟩),
  (.live ⟨34765, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨34766, by decide⟩),
  (.live ⟨34767, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨34768, by decide⟩, .live ⟨34769, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨34770, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨34771, by decide⟩),
  (.live ⟨34772, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨34773, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨34774, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨34775, by decide⟩),
  (.live ⟨34776, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨34777, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨34778, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,false,false,false,false,true,true,false], .live ⟨34779, by decide⟩),
  (.live ⟨34780, by decide⟩, .live ⟨34781, by decide⟩),
  (.live ⟨34782, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨34783, by decide⟩, .live ⟨34784, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 26473) (.missing, .missing)
def part0 : List ℕ := [26473, 26474, 26475, 26476, 26477, 26478, 26479, 26480, 26481, 26482, 26483, 26484, 26485, 26486, 26487, 26488]
def part1 : List ℕ := [26489, 26490, 26491, 26492, 26493, 26494, 26495, 26496, 26497, 26498, 26499, 26500, 26501, 26502, 26503, 26504]
def part2 : List ℕ := [26505, 26506, 26507, 26508, 26509, 26510, 26511, 26512, 26513, 26514, 26515, 26516, 26517, 26518, 26519, 26520]
def part3 : List ℕ := [26521, 26522, 26523, 26524, 26525, 26526, 26527, 26528, 26529, 26530, 26531, 26532, 26533, 26534, 26535, 26536]
def part4 : List ℕ := [26537, 26538, 26539, 26540, 26541, 26542, 26543, 26544, 26545, 26546, 26547, 26548, 26549, 26550, 26551, 26552]
def part5 : List ℕ := [26553, 26554, 26555, 26556, 26557, 26558, 26559, 26560, 26561, 26562, 26563, 26564, 26565, 26566, 26567, 26568]
def part6 : List ℕ := [26569, 26570, 26571, 26572, 26573, 26574, 26575, 26576, 26577, 26578, 26579, 26580, 26581, 26582, 26583, 26584]
def part7 : List ℕ := [26585, 26586, 26587, 26588, 26589, 26590, 26591, 26592, 26593, 26594, 26595, 26596, 26597, 26598, 26599, 26600]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 26473 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 37411) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 37411) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 37411) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 37411) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 37411) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 37411) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 37411) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 37411) = true := by decide +kernel
theorem chunk_checked : (List.range' 26473 128).all (brOkD desc 37411) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 37411) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 37411) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 37411) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 37411) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 37411) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 37411) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 37411) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 37411 26473 26601 := isem_of_all desc 37411 26473 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B17_26473

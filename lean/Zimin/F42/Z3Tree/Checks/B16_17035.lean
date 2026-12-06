import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B16_17035`: parents 17035 … 17162

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 28897
(`brOkD desc 28897`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 28897 17035 17163` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B16_17035
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨23685, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨23686, by decide⟩),
  (.live ⟨23687, by decide⟩, .live ⟨23688, by decide⟩),
  (.live ⟨23689, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨23690, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨23691, by decide⟩, .live ⟨23692, by decide⟩),
  (.live ⟨23693, by decide⟩, .live ⟨23694, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,false,false,false,false,true,false], .live ⟨23695, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨23696, by decide⟩, .live ⟨23697, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨23698, by decide⟩),
  (.live ⟨23699, by decide⟩, .live ⟨23700, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨23701, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨23702, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨23703, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨23704, by decide⟩),
  (.live ⟨23705, by decide⟩, .live ⟨23706, by decide⟩),
  (.live ⟨23707, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨23708, by decide⟩, .live ⟨23709, by decide⟩),
  (.live ⟨23710, by decide⟩, .live ⟨23711, by decide⟩),
  (.live ⟨23712, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨23713, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨23714, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨23715, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,false,false,false,false,false,true,false], .live ⟨23716, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨23717, by decide⟩, .live ⟨23718, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,false,false,false,false,true,false], .live ⟨23719, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨23720, by decide⟩, .live ⟨23721, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,true,false,false,false,true,false], .live ⟨23722, by decide⟩),
  (.live ⟨23723, by decide⟩, .live ⟨23724, by decide⟩),
  (.live ⟨23725, by decide⟩, .live ⟨23726, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,true,true,false,true,false], .live ⟨23727, by decide⟩),
  (.live ⟨23728, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨23729, by decide⟩, .live ⟨23730, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨23731, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨23732, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨23733, by decide⟩, .live ⟨23734, by decide⟩),
  (.live ⟨23735, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨23736, by decide⟩, .live ⟨23737, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,true,true,false,true,false], .live ⟨23738, by decide⟩),
  (.live ⟨23739, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨23740, by decide⟩, .live ⟨23741, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,false,false,false,true,false], .live ⟨23742, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨23743, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨23744, by decide⟩),
  (.live ⟨23745, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨23746, by decide⟩, .live ⟨23747, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,true,false], .live ⟨23748, by decide⟩),
  (.live ⟨23749, by decide⟩, .live ⟨23750, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,true,true,false,false,false,true,false], .live ⟨23751, by decide⟩),
  (.live ⟨23752, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨23753, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨23754, by decide⟩),
  (.live ⟨23755, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨23756, by decide⟩, .live ⟨23757, by decide⟩),
  (.live ⟨23758, by decide⟩, .live ⟨23759, by decide⟩),
  (.live ⟨23760, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨23761, by decide⟩, .live ⟨23762, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨23763, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨23764, by decide⟩),
  (.live ⟨23765, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨23766, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨23767, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨23768, by decide⟩, .live ⟨23769, by decide⟩),
  (.live ⟨23770, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨23771, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨23772, by decide⟩),
  (.live ⟨23773, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨23774, by decide⟩),
  (.live ⟨23775, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨23776, by decide⟩, .live ⟨23777, by decide⟩),
  (.live ⟨23778, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,false,true,true,false,true]),
  (.live ⟨23779, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨23780, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨23781, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨23782, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨23783, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨23784, by decide⟩, .live ⟨23785, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,false], .live ⟨23786, by decide⟩),
  (.live ⟨23787, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨23788, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨23789, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨23790, by decide⟩),
  (.live ⟨23791, by decide⟩, .live ⟨23792, by decide⟩),
  (.live ⟨23793, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨23794, by decide⟩, .live ⟨23795, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨23796, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨23797, by decide⟩, .live ⟨23798, by decide⟩),
  (.live ⟨23799, by decide⟩, .live ⟨23800, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,true,false], .live ⟨23801, by decide⟩),
  (.live ⟨23802, by decide⟩, .live ⟨23803, by decide⟩),
  (.live ⟨23804, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨23805, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨23806, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨23807, by decide⟩),
  (.live ⟨23808, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨23809, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨23810, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨23811, by decide⟩),
  (.live ⟨23812, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨23813, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨23814, by decide⟩, .live ⟨23815, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨23816, by decide⟩),
  (.live ⟨23817, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨23818, by decide⟩, .live ⟨23819, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨23820, by decide⟩),
  (.live ⟨23821, by decide⟩, .live ⟨23822, by decide⟩),
  (.live ⟨23823, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨23824, by decide⟩, .live ⟨23825, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨23826, by decide⟩),
  (.live ⟨23827, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨23828, by decide⟩, .live ⟨23829, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,true,true,true,false,false,true,false], .live ⟨23830, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨23831, by decide⟩),
  (.live ⟨23832, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨23833, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨23834, by decide⟩, .live ⟨23835, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 17035) (.missing, .missing)
def part0 : List ℕ := [17035, 17036, 17037, 17038, 17039, 17040, 17041, 17042, 17043, 17044, 17045, 17046, 17047, 17048, 17049, 17050]
def part1 : List ℕ := [17051, 17052, 17053, 17054, 17055, 17056, 17057, 17058, 17059, 17060, 17061, 17062, 17063, 17064, 17065, 17066]
def part2 : List ℕ := [17067, 17068, 17069, 17070, 17071, 17072, 17073, 17074, 17075, 17076, 17077, 17078, 17079, 17080, 17081, 17082]
def part3 : List ℕ := [17083, 17084, 17085, 17086, 17087, 17088, 17089, 17090, 17091, 17092, 17093, 17094, 17095, 17096, 17097, 17098]
def part4 : List ℕ := [17099, 17100, 17101, 17102, 17103, 17104, 17105, 17106, 17107, 17108, 17109, 17110, 17111, 17112, 17113, 17114]
def part5 : List ℕ := [17115, 17116, 17117, 17118, 17119, 17120, 17121, 17122, 17123, 17124, 17125, 17126, 17127, 17128, 17129, 17130]
def part6 : List ℕ := [17131, 17132, 17133, 17134, 17135, 17136, 17137, 17138, 17139, 17140, 17141, 17142, 17143, 17144, 17145, 17146]
def part7 : List ℕ := [17147, 17148, 17149, 17150, 17151, 17152, 17153, 17154, 17155, 17156, 17157, 17158, 17159, 17160, 17161, 17162]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 17035 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 28897) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 28897) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 28897) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 28897) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 28897) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 28897) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 28897) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 28897) = true := by decide +kernel
theorem chunk_checked : (List.range' 17035 128).all (brOkD desc 28897) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 28897) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 28897) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 28897) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 28897) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 28897) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 28897) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 28897) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 28897 17035 17163 := isem_of_all desc 28897 17035 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B16_17035

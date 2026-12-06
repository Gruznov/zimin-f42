import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_29153`: parents 29153 … 29280

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 29153 29281` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_29153
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨37684, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨37685, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨37686, by decide⟩, .live ⟨37687, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,true,false]⟩ [false,true,true,false,true,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,false], .live ⟨37688, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,false,true,true,true,true,true,true,false,false,false], .live ⟨37689, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨37690, by decide⟩, .live ⟨37691, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨37692, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨37693, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨37694, by decide⟩),
  (.live ⟨37695, by decide⟩, .cut ⟨[true], [false], [false,false,true,true]⟩ [true,false,true,false,false,true,true,true,false,true]),
  (.live ⟨37696, by decide⟩, .live ⟨37697, by decide⟩),
  (.live ⟨37698, by decide⟩, .cut ⟨[true], [false], [true,true,false,false]⟩ [true,false,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨37699, by decide⟩, .live ⟨37700, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false], .live ⟨37701, by decide⟩),
  (.live ⟨37702, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨37703, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨37704, by decide⟩, .live ⟨37705, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,false,false,true,false,false,false], .live ⟨37706, by decide⟩),
  (.live ⟨37707, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨37708, by decide⟩, .live ⟨37709, by decide⟩),
  (.live ⟨37710, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,true,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true]⟩ [true,false,false,true,false,true,false,true,true,false,false,true]),
  (.live ⟨37711, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨37712, by decide⟩, .live ⟨37713, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨37714, by decide⟩, .live ⟨37715, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨37716, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨37717, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true]⟩ [true,false,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨37718, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,true,false,true,false,false,true,true,false,false,false], .live ⟨37719, by decide⟩),
  (.live ⟨37720, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨37721, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨37722, by decide⟩, .live ⟨37723, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,false,true,true,false,true,false,false,true,false,false,false], .live ⟨37724, by decide⟩),
  (.live ⟨37725, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨37726, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨37727, by decide⟩),
  (.live ⟨37728, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨37729, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨37730, by decide⟩, .live ⟨37731, by decide⟩),
  (.live ⟨37732, by decide⟩, .live ⟨37733, by decide⟩),
  (.live ⟨37734, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨37735, by decide⟩, .live ⟨37736, by decide⟩),
  (.live ⟨37737, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨37738, by decide⟩),
  (.live ⟨37739, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨37740, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,true]),
  (.live ⟨37741, by decide⟩, .live ⟨37742, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,true,true,false,false,false], .live ⟨37743, by decide⟩),
  (.live ⟨37744, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨37745, by decide⟩, .live ⟨37746, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨37747, by decide⟩),
  (.live ⟨37748, by decide⟩, .live ⟨37749, by decide⟩),
  (.live ⟨37750, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨37751, by decide⟩),
  (.live ⟨37752, by decide⟩, .live ⟨37753, by decide⟩),
  (.live ⟨37754, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨37755, by decide⟩, .live ⟨37756, by decide⟩),
  (.live ⟨37757, by decide⟩, .live ⟨37758, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨37759, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,true,true,false,false,false], .live ⟨37760, by decide⟩),
  (.live ⟨37761, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨37762, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,true,false,false,false], .live ⟨37763, by decide⟩),
  (.live ⟨37764, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨37765, by decide⟩, .live ⟨37766, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨37767, by decide⟩),
  (.live ⟨37768, by decide⟩, .live ⟨37769, by decide⟩),
  (.live ⟨37770, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨37771, by decide⟩),
  (.live ⟨37772, by decide⟩, .live ⟨37773, by decide⟩),
  (.live ⟨37774, by decide⟩, .live ⟨37775, by decide⟩),
  (.live ⟨37776, by decide⟩, .live ⟨37777, by decide⟩),
  (.live ⟨37778, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,false,true,false,false,false], .live ⟨37779, by decide⟩),
  (.live ⟨37780, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨37781, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,true,true,false,false,false], .live ⟨37782, by decide⟩),
  (.live ⟨37783, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.live ⟨37784, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,true,false,false,false], .live ⟨37785, by decide⟩),
  (.live ⟨37786, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨37787, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,false,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨37788, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨37789, by decide⟩, .live ⟨37790, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,true]⟩ [true,false,false,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,false,true,true,false,true,false], .live ⟨37791, by decide⟩),
  (.live ⟨37792, by decide⟩, .live ⟨37793, by decide⟩),
  (.live ⟨37794, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨37795, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨37796, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨37797, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨37798, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨37799, by decide⟩, .live ⟨37800, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,false,true,false], .live ⟨37801, by decide⟩),
  (.live ⟨37802, by decide⟩, .live ⟨37803, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,true,true,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨37804, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨37805, by decide⟩, .live ⟨37806, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,false,true,true,false,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 29153) (.missing, .missing)
def part0 : List ℕ := [29153, 29154, 29155, 29156, 29157, 29158, 29159, 29160, 29161, 29162, 29163, 29164, 29165, 29166, 29167, 29168]
def part1 : List ℕ := [29169, 29170, 29171, 29172, 29173, 29174, 29175, 29176, 29177, 29178, 29179, 29180, 29181, 29182, 29183, 29184]
def part2 : List ℕ := [29185, 29186, 29187, 29188, 29189, 29190, 29191, 29192, 29193, 29194, 29195, 29196, 29197, 29198, 29199, 29200]
def part3 : List ℕ := [29201, 29202, 29203, 29204, 29205, 29206, 29207, 29208, 29209, 29210, 29211, 29212, 29213, 29214, 29215, 29216]
def part4 : List ℕ := [29217, 29218, 29219, 29220, 29221, 29222, 29223, 29224, 29225, 29226, 29227, 29228, 29229, 29230, 29231, 29232]
def part5 : List ℕ := [29233, 29234, 29235, 29236, 29237, 29238, 29239, 29240, 29241, 29242, 29243, 29244, 29245, 29246, 29247, 29248]
def part6 : List ℕ := [29249, 29250, 29251, 29252, 29253, 29254, 29255, 29256, 29257, 29258, 29259, 29260, 29261, 29262, 29263, 29264]
def part7 : List ℕ := [29265, 29266, 29267, 29268, 29269, 29270, 29271, 29272, 29273, 29274, 29275, 29276, 29277, 29278, 29279, 29280]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 29153 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 46291) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 46291) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 29153 128).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 46291) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 46291) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 46291) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 29153 29281 := isem_of_all desc 46291 29153 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_29153

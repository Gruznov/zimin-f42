import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_32097`: parents 32097 … 32224

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 32097 32225` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_32097
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨40751, by decide⟩, .live ⟨40752, by decide⟩),
  (.live ⟨40753, by decide⟩, .live ⟨40754, by decide⟩),
  (.live ⟨40755, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨40756, by decide⟩, .live ⟨40757, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨40758, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨40759, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨40760, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,false,true]⟩ [false,true,true,false,false,false,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,false,true,false,false,true]),
  (.live ⟨40761, by decide⟩, .live ⟨40762, by decide⟩),
  (.live ⟨40763, by decide⟩, .live ⟨40764, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨40765, by decide⟩, .live ⟨40766, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,false,true,true,false], .live ⟨40767, by decide⟩),
  (.live ⟨40768, by decide⟩, .live ⟨40769, by decide⟩),
  (.live ⟨40770, by decide⟩, .live ⟨40771, by decide⟩),
  (.live ⟨40772, by decide⟩, .live ⟨40773, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true]⟩ [false,true,false,false,false,true,true,true,false,true,false], .live ⟨40774, by decide⟩),
  (.live ⟨40775, by decide⟩, .live ⟨40776, by decide⟩),
  (.live ⟨40777, by decide⟩, .live ⟨40778, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨40779, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨40780, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,false,false]⟩ [false,true,true,false,false,true,false,true,false,false,false,false,true,true,false], .live ⟨40781, by decide⟩),
  (.live ⟨40782, by decide⟩, .live ⟨40783, by decide⟩),
  (.live ⟨40784, by decide⟩, .cut ⟨[true], [false,false], [false,true,false,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨40785, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨40786, by decide⟩, .live ⟨40787, by decide⟩),
  (.live ⟨40788, by decide⟩, .live ⟨40789, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,false,true,false], .live ⟨40790, by decide⟩),
  (.live ⟨40791, by decide⟩, .live ⟨40792, by decide⟩),
  (.live ⟨40793, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨40794, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨40795, by decide⟩),
  (.live ⟨40796, by decide⟩, .live ⟨40797, by decide⟩),
  (.live ⟨40798, by decide⟩, .live ⟨40799, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨40800, by decide⟩, .live ⟨40801, by decide⟩),
  (.live ⟨40802, by decide⟩, .live ⟨40803, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨40804, by decide⟩),
  (.live ⟨40805, by decide⟩, .cut ⟨[true], [false,false], [true,true,false,true,false]⟩ [true,false,false,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨40806, by decide⟩, .live ⟨40807, by decide⟩),
  (.live ⟨40808, by decide⟩, .live ⟨40809, by decide⟩),
  (.live ⟨40810, by decide⟩, .live ⟨40811, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨40812, by decide⟩, .live ⟨40813, by decide⟩),
  (.live ⟨40814, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,true]⟩ [false,true,true,false,false,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.live ⟨40815, by decide⟩, .live ⟨40816, by decide⟩),
  (.live ⟨40817, by decide⟩, .live ⟨40818, by decide⟩),
  (.live ⟨40819, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,false]⟩ [true,false,false,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨40820, by decide⟩, .live ⟨40821, by decide⟩),
  (.live ⟨40822, by decide⟩, .live ⟨40823, by decide⟩),
  (.live ⟨40824, by decide⟩, .live ⟨40825, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨40826, by decide⟩, .live ⟨40827, by decide⟩),
  (.live ⟨40828, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨40829, by decide⟩, .live ⟨40830, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨40831, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨40832, by decide⟩, .live ⟨40833, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨40834, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨40835, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨40836, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,false,false,true,true,false], .live ⟨40837, by decide⟩),
  (.live ⟨40838, by decide⟩, .live ⟨40839, by decide⟩),
  (.live ⟨40840, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true]⟩ [true,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨40841, by decide⟩, .live ⟨40842, by decide⟩),
  (.live ⟨40843, by decide⟩, .live ⟨40844, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,true,false], .live ⟨40845, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,false,false]⟩ [false,true,true,false,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨40846, by decide⟩, .live ⟨40847, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,true,false], .live ⟨40848, by decide⟩),
  (.live ⟨40849, by decide⟩, .live ⟨40850, by decide⟩),
  (.live ⟨40851, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨40852, by decide⟩, .live ⟨40853, by decide⟩),
  (.live ⟨40854, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨40855, by decide⟩),
  (.live ⟨40856, by decide⟩, .live ⟨40857, by decide⟩),
  (.live ⟨40858, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true,false,false,false]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨40859, by decide⟩, .live ⟨40860, by decide⟩),
  (.live ⟨40861, by decide⟩, .live ⟨40862, by decide⟩),
  (.live ⟨40863, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨40864, by decide⟩, .live ⟨40865, by decide⟩),
  (.live ⟨40866, by decide⟩, .live ⟨40867, by decide⟩),
  (.live ⟨40868, by decide⟩, .live ⟨40869, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false,false,false,true]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,true,false]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨40870, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false,true,false,true]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨40871, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨40872, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,true,false,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨40873, by decide⟩, .live ⟨40874, by decide⟩),
  (.live ⟨40875, by decide⟩, .live ⟨40876, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false,false,true]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,true,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨40877, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,true,false,true]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨40878, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨40879, by decide⟩, .live ⟨40880, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨40881, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,true,false,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,true,true,true]),
  (.live ⟨40882, by decide⟩, .live ⟨40883, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨40884, by decide⟩, .live ⟨40885, by decide⟩),
  (.live ⟨40886, by decide⟩, .live ⟨40887, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false,false,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,true,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨40888, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨40889, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨40890, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨40891, by decide⟩, .live ⟨40892, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨40893, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 32097) (.missing, .missing)
def part0 : List ℕ := [32097, 32098, 32099, 32100, 32101, 32102, 32103, 32104, 32105, 32106, 32107, 32108, 32109, 32110, 32111, 32112]
def part1 : List ℕ := [32113, 32114, 32115, 32116, 32117, 32118, 32119, 32120, 32121, 32122, 32123, 32124, 32125, 32126, 32127, 32128]
def part2 : List ℕ := [32129, 32130, 32131, 32132, 32133, 32134, 32135, 32136, 32137, 32138, 32139, 32140, 32141, 32142, 32143, 32144]
def part3 : List ℕ := [32145, 32146, 32147, 32148, 32149, 32150, 32151, 32152, 32153, 32154, 32155, 32156, 32157, 32158, 32159, 32160]
def part4 : List ℕ := [32161, 32162, 32163, 32164, 32165, 32166, 32167, 32168, 32169, 32170, 32171, 32172, 32173, 32174, 32175, 32176]
def part5 : List ℕ := [32177, 32178, 32179, 32180, 32181, 32182, 32183, 32184, 32185, 32186, 32187, 32188, 32189, 32190, 32191, 32192]
def part6 : List ℕ := [32193, 32194, 32195, 32196, 32197, 32198, 32199, 32200, 32201, 32202, 32203, 32204, 32205, 32206, 32207, 32208]
def part7 : List ℕ := [32209, 32210, 32211, 32212, 32213, 32214, 32215, 32216, 32217, 32218, 32219, 32220, 32221, 32222, 32223, 32224]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 32097 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 46291) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 46291) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 32097 128).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 46291) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 46291) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 46291) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 32097 32225 := isem_of_all desc 46291 32097 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_32097

import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B19_45155`: parents 45155 … 45282

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 54811
(`brOkD desc 54811`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 54811 45155 45283` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B19_45155
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨53759, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨53760, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨53761, by decide⟩, .live ⟨53762, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,false], .live ⟨53763, by decide⟩),
  (.live ⟨53764, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨53765, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨53766, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨53767, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨53768, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨53769, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨53770, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨53771, by decide⟩),
  (.live ⟨53772, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨53773, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨53774, by decide⟩, .live ⟨53775, by decide⟩),
  (.live ⟨53776, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨53777, by decide⟩, .live ⟨53778, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨53779, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨53780, by decide⟩, .live ⟨53781, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨53782, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨53783, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨53784, by decide⟩, .live ⟨53785, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨53786, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨53787, by decide⟩),
  (.live ⟨53788, by decide⟩, .live ⟨53789, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,false,false,false,true,false], .live ⟨53790, by decide⟩),
  (.live ⟨53791, by decide⟩, .live ⟨53792, by decide⟩),
  (.live ⟨53793, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨53794, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨53795, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨53796, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨53797, by decide⟩),
  (.live ⟨53798, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨53799, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨53800, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨53801, by decide⟩),
  (.live ⟨53802, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨53803, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨53804, by decide⟩, .live ⟨53805, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨53806, by decide⟩),
  (.live ⟨53807, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,false,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨53808, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨53809, by decide⟩),
  (.live ⟨53810, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨53811, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨53812, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨53813, by decide⟩),
  (.live ⟨53814, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨53815, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨53816, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨53817, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨53818, by decide⟩),
  (.live ⟨53819, by decide⟩, .live ⟨53820, by decide⟩),
  (.live ⟨53821, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨53822, by decide⟩, .live ⟨53823, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨53824, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨53825, by decide⟩, .live ⟨53826, by decide⟩),
  (.live ⟨53827, by decide⟩, .live ⟨53828, by decide⟩),
  (.live ⟨53829, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨53830, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨53831, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨53832, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨53833, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨53834, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨53835, by decide⟩, .live ⟨53836, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨53837, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨53838, by decide⟩, .live ⟨53839, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨53840, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,false,true,true,false,false,true,false], .live ⟨53841, by decide⟩),
  (.live ⟨53842, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨53843, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨53844, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨53845, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨53846, by decide⟩, .live ⟨53847, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨53848, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true,false], .live ⟨53849, by decide⟩),
  (.live ⟨53850, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨53851, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨53852, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨53853, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨53854, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨53855, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨53856, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true,false], .live ⟨53857, by decide⟩),
  (.live ⟨53858, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨53859, by decide⟩, .live ⟨53860, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨53861, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨53862, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨53863, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨53864, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨53865, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,true,true,false,false,true,false], .live ⟨53866, by decide⟩),
  (.live ⟨53867, by decide⟩, .live ⟨53868, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,false,true,false], .live ⟨53869, by decide⟩),
  (.live ⟨53870, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false], .live ⟨53871, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨53872, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨53873, by decide⟩, .live ⟨53874, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨53875, by decide⟩),
  (.live ⟨53876, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨53877, by decide⟩, .live ⟨53878, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨53879, by decide⟩),
  (.live ⟨53880, by decide⟩, .live ⟨53881, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨53882, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨53883, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨53884, by decide⟩, .live ⟨53885, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,false], .live ⟨53886, by decide⟩),
  (.live ⟨53887, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 45155) (.missing, .missing)
def part0 : List ℕ := [45155, 45156, 45157, 45158, 45159, 45160, 45161, 45162, 45163, 45164, 45165, 45166, 45167, 45168, 45169, 45170]
def part1 : List ℕ := [45171, 45172, 45173, 45174, 45175, 45176, 45177, 45178, 45179, 45180, 45181, 45182, 45183, 45184, 45185, 45186]
def part2 : List ℕ := [45187, 45188, 45189, 45190, 45191, 45192, 45193, 45194, 45195, 45196, 45197, 45198, 45199, 45200, 45201, 45202]
def part3 : List ℕ := [45203, 45204, 45205, 45206, 45207, 45208, 45209, 45210, 45211, 45212, 45213, 45214, 45215, 45216, 45217, 45218]
def part4 : List ℕ := [45219, 45220, 45221, 45222, 45223, 45224, 45225, 45226, 45227, 45228, 45229, 45230, 45231, 45232, 45233, 45234]
def part5 : List ℕ := [45235, 45236, 45237, 45238, 45239, 45240, 45241, 45242, 45243, 45244, 45245, 45246, 45247, 45248, 45249, 45250]
def part6 : List ℕ := [45251, 45252, 45253, 45254, 45255, 45256, 45257, 45258, 45259, 45260, 45261, 45262, 45263, 45264, 45265, 45266]
def part7 : List ℕ := [45267, 45268, 45269, 45270, 45271, 45272, 45273, 45274, 45275, 45276, 45277, 45278, 45279, 45280, 45281, 45282]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 45155 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 54811) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 54811) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 54811) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 54811) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 54811) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 54811) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 54811) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 54811) = true := by decide +kernel
theorem chunk_checked : (List.range' 45155 128).all (brOkD desc 54811) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 54811) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 54811) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 54811) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 54811) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 54811) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 54811) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 54811) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 54811 45155 45283 := isem_of_all desc 54811 45155 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B19_45155

import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B17_24809`: parents 24809 … 24936

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 37411
(`brOkD desc 37411`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 37411 24809 24937` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B17_24809
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨32776, by decide⟩, .live ⟨32777, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨32778, by decide⟩),
  (.live ⟨32779, by decide⟩, .live ⟨32780, by decide⟩),
  (.live ⟨32781, by decide⟩, .live ⟨32782, by decide⟩),
  (.live ⟨32783, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨32784, by decide⟩, .live ⟨32785, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨32786, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,false], .live ⟨32787, by decide⟩),
  (.live ⟨32788, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨32789, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨32790, by decide⟩),
  (.live ⟨32791, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨32792, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,true]⟩ [true,false,true,false,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,false,true]),
  (.live ⟨32793, by decide⟩, .live ⟨32794, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨32795, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨32796, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨32797, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨32798, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨32799, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨32800, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false]⟩ [false,true,false,false,false,true,true,false,false,true,false], .live ⟨32801, by decide⟩),
  (.live ⟨32802, by decide⟩, .live ⟨32803, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨32804, by decide⟩),
  (.live ⟨32805, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨32806, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨32807, by decide⟩, .live ⟨32808, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨32809, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨32810, by decide⟩),
  (.live ⟨32811, by decide⟩, .live ⟨32812, by decide⟩),
  (.live ⟨32813, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨32814, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨32815, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨32816, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨32817, by decide⟩, .live ⟨32818, by decide⟩),
  (.live ⟨32819, by decide⟩, .live ⟨32820, by decide⟩),
  (.live ⟨32821, by decide⟩, .live ⟨32822, by decide⟩),
  (.live ⟨32823, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨32824, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨32825, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨32826, by decide⟩, .live ⟨32827, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨32828, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨32829, by decide⟩),
  (.live ⟨32830, by decide⟩, .live ⟨32831, by decide⟩),
  (.live ⟨32832, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨32833, by decide⟩),
  (.live ⟨32834, by decide⟩, .live ⟨32835, by decide⟩),
  (.live ⟨32836, by decide⟩, .live ⟨32837, by decide⟩),
  (.live ⟨32838, by decide⟩, .live ⟨32839, by decide⟩),
  (.live ⟨32840, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨32841, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨32842, by decide⟩),
  (.live ⟨32843, by decide⟩, .live ⟨32844, by decide⟩),
  (.live ⟨32845, by decide⟩, .live ⟨32846, by decide⟩),
  (.live ⟨32847, by decide⟩, .live ⟨32848, by decide⟩),
  (.live ⟨32849, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨32850, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨32851, by decide⟩),
  (.live ⟨32852, by decide⟩, .live ⟨32853, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨32854, by decide⟩),
  (.live ⟨32855, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .live ⟨32856, by decide⟩),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨32857, by decide⟩),
  (.live ⟨32858, by decide⟩, .live ⟨32859, by decide⟩),
  (.live ⟨32860, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .live ⟨32861, by decide⟩),
  (.live ⟨32862, by decide⟩, .live ⟨32863, by decide⟩),
  (.live ⟨32864, by decide⟩, .live ⟨32865, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨32866, by decide⟩),
  (.live ⟨32867, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨32868, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨32869, by decide⟩),
  (.live ⟨32870, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,true,false,false,true,true,true]),
  (.live ⟨32871, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨32872, by decide⟩),
  (.live ⟨32873, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨32874, by decide⟩),
  (.live ⟨32875, by decide⟩, .live ⟨32876, by decide⟩),
  (.live ⟨32877, by decide⟩, .live ⟨32878, by decide⟩),
  (.live ⟨32879, by decide⟩, .live ⟨32880, by decide⟩),
  (.live ⟨32881, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨32882, by decide⟩),
  (.live ⟨32883, by decide⟩, .live ⟨32884, by decide⟩),
  (.live ⟨32885, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨32886, by decide⟩, .live ⟨32887, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨32888, by decide⟩),
  (.live ⟨32889, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,false,true,true,true]),
  (.live ⟨32890, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .live ⟨32891, by decide⟩),
  (.live ⟨32892, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,false,true,true,false,false,true,true,true]),
  (.live ⟨32893, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨32894, by decide⟩, .live ⟨32895, by decide⟩),
  (.live ⟨32896, by decide⟩, .live ⟨32897, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨32898, by decide⟩),
  (.live ⟨32899, by decide⟩, .live ⟨32900, by decide⟩),
  (.live ⟨32901, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .live ⟨32902, by decide⟩),
  (.live ⟨32903, by decide⟩, .live ⟨32904, by decide⟩),
  (.live ⟨32905, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨32906, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨32907, by decide⟩, .live ⟨32908, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,false,true,false], .live ⟨32909, by decide⟩),
  (.live ⟨32910, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨32911, by decide⟩, .live ⟨32912, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨32913, by decide⟩),
  (.live ⟨32914, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨32915, by decide⟩, .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨32916, by decide⟩),
  (.live ⟨32917, by decide⟩, .live ⟨32918, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨32919, by decide⟩),
  (.live ⟨32920, by decide⟩, .live ⟨32921, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨32922, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨32923, by decide⟩),
  (.live ⟨32924, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,true,false,false,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 24809) (.missing, .missing)
def part0 : List ℕ := [24809, 24810, 24811, 24812, 24813, 24814, 24815, 24816, 24817, 24818, 24819, 24820, 24821, 24822, 24823, 24824]
def part1 : List ℕ := [24825, 24826, 24827, 24828, 24829, 24830, 24831, 24832, 24833, 24834, 24835, 24836, 24837, 24838, 24839, 24840]
def part2 : List ℕ := [24841, 24842, 24843, 24844, 24845, 24846, 24847, 24848, 24849, 24850, 24851, 24852, 24853, 24854, 24855, 24856]
def part3 : List ℕ := [24857, 24858, 24859, 24860, 24861, 24862, 24863, 24864, 24865, 24866, 24867, 24868, 24869, 24870, 24871, 24872]
def part4 : List ℕ := [24873, 24874, 24875, 24876, 24877, 24878, 24879, 24880, 24881, 24882, 24883, 24884, 24885, 24886, 24887, 24888]
def part5 : List ℕ := [24889, 24890, 24891, 24892, 24893, 24894, 24895, 24896, 24897, 24898, 24899, 24900, 24901, 24902, 24903, 24904]
def part6 : List ℕ := [24905, 24906, 24907, 24908, 24909, 24910, 24911, 24912, 24913, 24914, 24915, 24916, 24917, 24918, 24919, 24920]
def part7 : List ℕ := [24921, 24922, 24923, 24924, 24925, 24926, 24927, 24928, 24929, 24930, 24931, 24932, 24933, 24934, 24935, 24936]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 24809 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 37411) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 37411) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 37411) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 37411) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 37411) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 37411) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 37411) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 37411) = true := by decide +kernel
theorem chunk_checked : (List.range' 24809 128).all (brOkD desc 37411) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 37411) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 37411) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 37411) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 37411) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 37411) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 37411) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 37411) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 37411 24809 24937 := isem_of_all desc 37411 24809 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B17_24809

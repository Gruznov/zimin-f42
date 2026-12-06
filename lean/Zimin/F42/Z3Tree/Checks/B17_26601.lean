import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B17_26601`: parents 26601 … 26728

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 37411
(`brOkD desc 37411`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 37411 26601 26729` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B17_26601
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨34785, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨34786, by decide⟩, .live ⟨34787, by decide⟩),
  (.live ⟨34788, by decide⟩, .live ⟨34789, by decide⟩),
  (.live ⟨34790, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨34791, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨34792, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨34793, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,true,false], .live ⟨34794, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨34795, by decide⟩, .live ⟨34796, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,true,false], .live ⟨34797, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨34798, by decide⟩, .live ⟨34799, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,true,false], .live ⟨34800, by decide⟩),
  (.live ⟨34801, by decide⟩, .live ⟨34802, by decide⟩),
  (.live ⟨34803, by decide⟩, .live ⟨34804, by decide⟩),
  (.live ⟨34805, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨34806, by decide⟩, .live ⟨34807, by decide⟩),
  (.live ⟨34808, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,false,false,true,true,false], .live ⟨34809, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨34810, by decide⟩),
  (.live ⟨34811, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨34812, by decide⟩, .live ⟨34813, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨34814, by decide⟩),
  (.live ⟨34815, by decide⟩, .live ⟨34816, by decide⟩),
  (.live ⟨34817, by decide⟩, .live ⟨34818, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨34819, by decide⟩),
  (.live ⟨34820, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨34821, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨34822, by decide⟩),
  (.live ⟨34823, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨34824, by decide⟩, .live ⟨34825, by decide⟩),
  (.live ⟨34826, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨34827, by decide⟩, .live ⟨34828, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨34829, by decide⟩),
  (.live ⟨34830, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨34831, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,true,true,false], .live ⟨34832, by decide⟩),
  (.live ⟨34833, by decide⟩, .live ⟨34834, by decide⟩),
  (.live ⟨34835, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨34836, by decide⟩, .live ⟨34837, by decide⟩),
  (.live ⟨34838, by decide⟩, .live ⟨34839, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨34840, by decide⟩),
  (.live ⟨34841, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨34842, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨34843, by decide⟩, .live ⟨34844, by decide⟩),
  (.live ⟨34845, by decide⟩, .live ⟨34846, by decide⟩),
  (.live ⟨34847, by decide⟩, .live ⟨34848, by decide⟩),
  (.live ⟨34849, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨34850, by decide⟩, .live ⟨34851, by decide⟩),
  (.live ⟨34852, by decide⟩, .live ⟨34853, by decide⟩),
  (.live ⟨34854, by decide⟩, .live ⟨34855, by decide⟩),
  (.live ⟨34856, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨34857, by decide⟩),
  (.live ⟨34858, by decide⟩, .live ⟨34859, by decide⟩),
  (.live ⟨34860, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨34861, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨34862, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨34863, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨34864, by decide⟩, .live ⟨34865, by decide⟩),
  (.live ⟨34866, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨34867, by decide⟩),
  (.live ⟨34868, by decide⟩, .live ⟨34869, by decide⟩),
  (.live ⟨34870, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.live ⟨34871, by decide⟩, .live ⟨34872, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨34873, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,true,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨34874, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨34875, by decide⟩, .live ⟨34876, by decide⟩),
  (.live ⟨34877, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨34878, by decide⟩),
  (.live ⟨34879, by decide⟩, .live ⟨34880, by decide⟩),
  (.live ⟨34881, by decide⟩, .live ⟨34882, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨34883, by decide⟩),
  (.live ⟨34884, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨34885, by decide⟩),
  (.live ⟨34886, by decide⟩, .live ⟨34887, by decide⟩),
  (.live ⟨34888, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨34889, by decide⟩),
  (.live ⟨34890, by decide⟩, .live ⟨34891, by decide⟩),
  (.live ⟨34892, by decide⟩, .live ⟨34893, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨34894, by decide⟩),
  (.live ⟨34895, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,false,false,true,true,false,true]),
  (.live ⟨34896, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false,true,true,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,true,false,false,true,false,true]),
  (.live ⟨34897, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨34898, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨34899, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨34900, by decide⟩),
  (.live ⟨34901, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨34902, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨34903, by decide⟩),
  (.live ⟨34904, by decide⟩, .live ⟨34905, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨34906, by decide⟩),
  (.live ⟨34907, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true,false,false,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨34908, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨34909, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨34910, by decide⟩, .live ⟨34911, by decide⟩),
  (.live ⟨34912, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨34913, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨34914, by decide⟩),
  (.live ⟨34915, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨34916, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,false,false,true,false,false,false,true]⟩ [true,false,true,true,true,false,false,true,false,false,true,false,false,false,true,true,false,true]),
  (.live ⟨34917, by decide⟩, .live ⟨34918, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,true,false], .live ⟨34919, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨34920, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,false,false,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨34921, by decide⟩, .live ⟨34922, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨34923, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false]⟩ [false,true,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨34924, by decide⟩, .live ⟨34925, by decide⟩),
  (.live ⟨34926, by decide⟩, .live ⟨34927, by decide⟩),
  (.live ⟨34928, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,false,false,true,false,false,true,false,true]),
  (.live ⟨34929, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,false,true,true,true]),
  (.live ⟨34930, by decide⟩, .live ⟨34931, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨34932, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 26601) (.missing, .missing)
def part0 : List ℕ := [26601, 26602, 26603, 26604, 26605, 26606, 26607, 26608, 26609, 26610, 26611, 26612, 26613, 26614, 26615, 26616]
def part1 : List ℕ := [26617, 26618, 26619, 26620, 26621, 26622, 26623, 26624, 26625, 26626, 26627, 26628, 26629, 26630, 26631, 26632]
def part2 : List ℕ := [26633, 26634, 26635, 26636, 26637, 26638, 26639, 26640, 26641, 26642, 26643, 26644, 26645, 26646, 26647, 26648]
def part3 : List ℕ := [26649, 26650, 26651, 26652, 26653, 26654, 26655, 26656, 26657, 26658, 26659, 26660, 26661, 26662, 26663, 26664]
def part4 : List ℕ := [26665, 26666, 26667, 26668, 26669, 26670, 26671, 26672, 26673, 26674, 26675, 26676, 26677, 26678, 26679, 26680]
def part5 : List ℕ := [26681, 26682, 26683, 26684, 26685, 26686, 26687, 26688, 26689, 26690, 26691, 26692, 26693, 26694, 26695, 26696]
def part6 : List ℕ := [26697, 26698, 26699, 26700, 26701, 26702, 26703, 26704, 26705, 26706, 26707, 26708, 26709, 26710, 26711, 26712]
def part7 : List ℕ := [26713, 26714, 26715, 26716, 26717, 26718, 26719, 26720, 26721, 26722, 26723, 26724, 26725, 26726, 26727, 26728]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 26601 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 37411) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 37411) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 37411) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 37411) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 37411) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 37411) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 37411) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 37411) = true := by decide +kernel
theorem chunk_checked : (List.range' 26601 128).all (brOkD desc 37411) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 37411) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 37411) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 37411) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 37411) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 37411) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 37411) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 37411) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 37411 26601 26729 := isem_of_all desc 37411 26601 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B17_26601

import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B19_43235`: parents 43235 … 43362

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 54811
(`brOkD desc 54811`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 54811 43235 43363` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B19_43235
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨51844, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨51845, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨51846, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨51847, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨51848, by decide⟩),
  (.live ⟨51849, by decide⟩, .live ⟨51850, by decide⟩),
  (.live ⟨51851, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨51852, by decide⟩, .live ⟨51853, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨51854, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨51855, by decide⟩, .live ⟨51856, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨51857, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨51858, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨51859, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨51860, by decide⟩, .live ⟨51861, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨51862, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨51863, by decide⟩, .live ⟨51864, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨51865, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨51866, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨51867, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨51868, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true,true,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨51869, by decide⟩),
  (.live ⟨51870, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨51871, by decide⟩, .live ⟨51872, by decide⟩),
  (.live ⟨51873, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false,true]),
  (.live ⟨51874, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨51875, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨51876, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨51877, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨51878, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨51879, by decide⟩, .live ⟨51880, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,false], .live ⟨51881, by decide⟩),
  (.live ⟨51882, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨51883, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨51884, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨51885, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨51886, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨51887, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨51888, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨51889, by decide⟩),
  (.live ⟨51890, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨51891, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨51892, by decide⟩, .live ⟨51893, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨51894, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨51895, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨51896, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨51897, by decide⟩),
  (.live ⟨51898, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨51899, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨51900, by decide⟩, .live ⟨51901, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨51902, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨51903, by decide⟩, .live ⟨51904, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨51905, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨51906, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨51907, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨51908, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨51909, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨51910, by decide⟩),
  (.live ⟨51911, by decide⟩, .live ⟨51912, by decide⟩),
  (.live ⟨51913, by decide⟩, .live ⟨51914, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,false,false,false,false,true,false], .live ⟨51915, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨51916, by decide⟩, .live ⟨51917, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨51918, by decide⟩),
  (.live ⟨51919, by decide⟩, .live ⟨51920, by decide⟩),
  (.live ⟨51921, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨51922, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨51923, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨51924, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨51925, by decide⟩),
  (.live ⟨51926, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨51927, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨51928, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨51929, by decide⟩),
  (.live ⟨51930, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨51931, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true,true,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,false,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨51932, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨51933, by decide⟩),
  (.live ⟨51934, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨51935, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨51936, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨51937, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨51938, by decide⟩, .live ⟨51939, by decide⟩),
  (.live ⟨51940, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨51941, by decide⟩, .live ⟨51942, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨51943, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨51944, by decide⟩, .live ⟨51945, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨51946, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨51947, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨51948, by decide⟩, .live ⟨51949, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false,true,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false,true,false], .live ⟨51950, by decide⟩),
  (.live ⟨51951, by decide⟩, .live ⟨51952, by decide⟩),
  (.live ⟨51953, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨51954, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨51955, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨51956, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨51957, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨51958, by decide⟩, .live ⟨51959, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨51960, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨51961, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 43235) (.missing, .missing)
def part0 : List ℕ := [43235, 43236, 43237, 43238, 43239, 43240, 43241, 43242, 43243, 43244, 43245, 43246, 43247, 43248, 43249, 43250]
def part1 : List ℕ := [43251, 43252, 43253, 43254, 43255, 43256, 43257, 43258, 43259, 43260, 43261, 43262, 43263, 43264, 43265, 43266]
def part2 : List ℕ := [43267, 43268, 43269, 43270, 43271, 43272, 43273, 43274, 43275, 43276, 43277, 43278, 43279, 43280, 43281, 43282]
def part3 : List ℕ := [43283, 43284, 43285, 43286, 43287, 43288, 43289, 43290, 43291, 43292, 43293, 43294, 43295, 43296, 43297, 43298]
def part4 : List ℕ := [43299, 43300, 43301, 43302, 43303, 43304, 43305, 43306, 43307, 43308, 43309, 43310, 43311, 43312, 43313, 43314]
def part5 : List ℕ := [43315, 43316, 43317, 43318, 43319, 43320, 43321, 43322, 43323, 43324, 43325, 43326, 43327, 43328, 43329, 43330]
def part6 : List ℕ := [43331, 43332, 43333, 43334, 43335, 43336, 43337, 43338, 43339, 43340, 43341, 43342, 43343, 43344, 43345, 43346]
def part7 : List ℕ := [43347, 43348, 43349, 43350, 43351, 43352, 43353, 43354, 43355, 43356, 43357, 43358, 43359, 43360, 43361, 43362]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 43235 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 54811) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 54811) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 54811) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 54811) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 54811) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 54811) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 54811) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 54811) = true := by decide +kernel
theorem chunk_checked : (List.range' 43235 128).all (brOkD desc 54811) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 54811) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 54811) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 54811) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 54811) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 54811) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 54811) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 54811) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 54811 43235 43363 := isem_of_all desc 54811 43235 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B19_43235

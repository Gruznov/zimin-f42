import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B16_17163`: parents 17163 … 17290

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 28897
(`brOkD desc 28897`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 28897 17163 17291` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B16_17163
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨23836, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨23837, by decide⟩),
  (.live ⟨23838, by decide⟩, .live ⟨23839, by decide⟩),
  (.live ⟨23840, by decide⟩, .live ⟨23841, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,false,false,false,true,false], .live ⟨23842, by decide⟩),
  (.live ⟨23843, by decide⟩, .live ⟨23844, by decide⟩),
  (.live ⟨23845, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨23846, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨23847, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨23848, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨23849, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,false,true,true,false,false,true,false], .live ⟨23850, by decide⟩),
  (.live ⟨23851, by decide⟩, .live ⟨23852, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,false,true,false], .live ⟨23853, by decide⟩),
  (.live ⟨23854, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨23855, by decide⟩),
  (.live ⟨23856, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨23857, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨23858, by decide⟩),
  (.live ⟨23859, by decide⟩, .live ⟨23860, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨23861, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨23862, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨23863, by decide⟩),
  (.live ⟨23864, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨23865, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨23866, by decide⟩, .live ⟨23867, by decide⟩),
  (.live ⟨23868, by decide⟩, .live ⟨23869, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨23870, by decide⟩),
  (.live ⟨23871, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨23872, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨23873, by decide⟩),
  (.live ⟨23874, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨23875, by decide⟩, .live ⟨23876, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨23877, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨23878, by decide⟩),
  (.live ⟨23879, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨23880, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨23881, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨23882, by decide⟩),
  (.live ⟨23883, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨23884, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨23885, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨23886, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨23887, by decide⟩),
  (.live ⟨23888, by decide⟩, .live ⟨23889, by decide⟩),
  (.live ⟨23890, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨23891, by decide⟩, .live ⟨23892, by decide⟩),
  (.live ⟨23893, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨23894, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨23895, by decide⟩, .live ⟨23896, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨23897, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,false,false,false,false,false,true,false], .live ⟨23898, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨23899, by decide⟩, .live ⟨23900, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,false,false,false,false,true,false], .live ⟨23901, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨23902, by decide⟩, .live ⟨23903, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,true,false,false,false,true,false], .live ⟨23904, by decide⟩),
  (.live ⟨23905, by decide⟩, .live ⟨23906, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨23907, by decide⟩),
  (.live ⟨23908, by decide⟩, .live ⟨23909, by decide⟩),
  (.live ⟨23910, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨23911, by decide⟩, .live ⟨23912, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨23913, by decide⟩),
  (.live ⟨23914, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨23915, by decide⟩, .live ⟨23916, by decide⟩),
  (.live ⟨23917, by decide⟩, .live ⟨23918, by decide⟩),
  (.live ⟨23919, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨23920, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨23921, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨23922, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨23923, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨23924, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨23925, by decide⟩, .live ⟨23926, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨23927, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨23928, by decide⟩, .live ⟨23929, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨23930, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨23931, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,true,true,false,false,true,false], .live ⟨23932, by decide⟩),
  (.live ⟨23933, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨23934, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨23935, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨23936, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨23937, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨23938, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨23939, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,true,true,false,false,true,false], .live ⟨23940, by decide⟩),
  (.live ⟨23941, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨23942, by decide⟩, .live ⟨23943, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨23944, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨23945, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨23946, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨23947, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨23948, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,true,true,false,false,true,false], .live ⟨23949, by decide⟩),
  (.live ⟨23950, by decide⟩, .live ⟨23951, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,true,false,false,false,true,false], .live ⟨23952, by decide⟩),
  (.live ⟨23953, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨23954, by decide⟩),
  (.live ⟨23955, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨23956, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨23957, by decide⟩),
  (.live ⟨23958, by decide⟩, .live ⟨23959, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨23960, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨23961, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,false,false,true,false,true,true,false], .live ⟨23962, by decide⟩),
  (.live ⟨23963, by decide⟩, .live ⟨23964, by decide⟩),
  (.live ⟨23965, by decide⟩, .live ⟨23966, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,false,true,false,false,true,true,false], .live ⟨23967, by decide⟩),
  (.live ⟨23968, by decide⟩, .live ⟨23969, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .live ⟨23970, by decide⟩),
  (.live ⟨23971, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨23972, by decide⟩, .live ⟨23973, by decide⟩),
  (.live ⟨23974, by decide⟩, .live ⟨23975, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .live ⟨23976, by decide⟩),
  (.live ⟨23977, by decide⟩, .live ⟨23978, by decide⟩),
  (.live ⟨23979, by decide⟩, .live ⟨23980, by decide⟩),
  (.live ⟨23981, by decide⟩, .live ⟨23982, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 17163) (.missing, .missing)
def part0 : List ℕ := [17163, 17164, 17165, 17166, 17167, 17168, 17169, 17170, 17171, 17172, 17173, 17174, 17175, 17176, 17177, 17178]
def part1 : List ℕ := [17179, 17180, 17181, 17182, 17183, 17184, 17185, 17186, 17187, 17188, 17189, 17190, 17191, 17192, 17193, 17194]
def part2 : List ℕ := [17195, 17196, 17197, 17198, 17199, 17200, 17201, 17202, 17203, 17204, 17205, 17206, 17207, 17208, 17209, 17210]
def part3 : List ℕ := [17211, 17212, 17213, 17214, 17215, 17216, 17217, 17218, 17219, 17220, 17221, 17222, 17223, 17224, 17225, 17226]
def part4 : List ℕ := [17227, 17228, 17229, 17230, 17231, 17232, 17233, 17234, 17235, 17236, 17237, 17238, 17239, 17240, 17241, 17242]
def part5 : List ℕ := [17243, 17244, 17245, 17246, 17247, 17248, 17249, 17250, 17251, 17252, 17253, 17254, 17255, 17256, 17257, 17258]
def part6 : List ℕ := [17259, 17260, 17261, 17262, 17263, 17264, 17265, 17266, 17267, 17268, 17269, 17270, 17271, 17272, 17273, 17274]
def part7 : List ℕ := [17275, 17276, 17277, 17278, 17279, 17280, 17281, 17282, 17283, 17284, 17285, 17286, 17287, 17288, 17289, 17290]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 17163 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 28897) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 28897) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 28897) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 28897) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 28897) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 28897) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 28897) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 28897) = true := by decide +kernel
theorem chunk_checked : (List.range' 17163 128).all (brOkD desc 28897) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 28897) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 28897) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 28897) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 28897) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 28897) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 28897) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 28897) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 28897 17163 17291 := isem_of_all desc 28897 17163 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B16_17163

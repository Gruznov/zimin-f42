import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B17_22249`: parents 22249 … 22376

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 37411
(`brOkD desc 37411`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 37411 22249 22377` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B17_22249
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨29853, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨29854, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨29855, by decide⟩, .live ⟨29856, by decide⟩),
  (.live ⟨29857, by decide⟩, .live ⟨29858, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,false,false,false,false,true,false], .live ⟨29859, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨29860, by decide⟩, .live ⟨29861, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨29862, by decide⟩),
  (.live ⟨29863, by decide⟩, .live ⟨29864, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨29865, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨29866, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨29867, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨29868, by decide⟩),
  (.live ⟨29869, by decide⟩, .live ⟨29870, by decide⟩),
  (.live ⟨29871, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨29872, by decide⟩, .live ⟨29873, by decide⟩),
  (.live ⟨29874, by decide⟩, .live ⟨29875, by decide⟩),
  (.live ⟨29876, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨29877, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨29878, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨29879, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,false,false,false,false,false,true,false], .live ⟨29880, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨29881, by decide⟩, .live ⟨29882, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,false,false,false,false,true,false], .live ⟨29883, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨29884, by decide⟩, .live ⟨29885, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,true,false,false,false,true,false], .live ⟨29886, by decide⟩),
  (.live ⟨29887, by decide⟩, .live ⟨29888, by decide⟩),
  (.live ⟨29889, by decide⟩, .live ⟨29890, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,true,true,false,true,false], .live ⟨29891, by decide⟩),
  (.live ⟨29892, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨29893, by decide⟩, .live ⟨29894, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨29895, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨29896, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨29897, by decide⟩, .live ⟨29898, by decide⟩),
  (.live ⟨29899, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨29900, by decide⟩, .live ⟨29901, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,true,true,false,true,false], .live ⟨29902, by decide⟩),
  (.live ⟨29903, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨29904, by decide⟩, .live ⟨29905, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,false,false,false,true,false], .live ⟨29906, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨29907, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨29908, by decide⟩),
  (.live ⟨29909, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨29910, by decide⟩, .live ⟨29911, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,true,false], .live ⟨29912, by decide⟩),
  (.live ⟨29913, by decide⟩, .live ⟨29914, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,true,true,false,false,false,true,false], .live ⟨29915, by decide⟩),
  (.live ⟨29916, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨29917, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨29918, by decide⟩),
  (.live ⟨29919, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨29920, by decide⟩, .live ⟨29921, by decide⟩),
  (.live ⟨29922, by decide⟩, .live ⟨29923, by decide⟩),
  (.live ⟨29924, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨29925, by decide⟩, .live ⟨29926, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨29927, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨29928, by decide⟩),
  (.live ⟨29929, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨29930, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨29931, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨29932, by decide⟩, .live ⟨29933, by decide⟩),
  (.live ⟨29934, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨29935, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨29936, by decide⟩),
  (.live ⟨29937, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨29938, by decide⟩),
  (.live ⟨29939, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨29940, by decide⟩, .live ⟨29941, by decide⟩),
  (.live ⟨29942, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,false,true,true,false,true]),
  (.live ⟨29943, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨29944, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨29945, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨29946, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨29947, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨29948, by decide⟩, .live ⟨29949, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,false], .live ⟨29950, by decide⟩),
  (.live ⟨29951, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨29952, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨29953, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨29954, by decide⟩),
  (.live ⟨29955, by decide⟩, .live ⟨29956, by decide⟩),
  (.live ⟨29957, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨29958, by decide⟩, .live ⟨29959, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨29960, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨29961, by decide⟩, .live ⟨29962, by decide⟩),
  (.live ⟨29963, by decide⟩, .live ⟨29964, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,true,false], .live ⟨29965, by decide⟩),
  (.live ⟨29966, by decide⟩, .live ⟨29967, by decide⟩),
  (.live ⟨29968, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨29969, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨29970, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨29971, by decide⟩),
  (.live ⟨29972, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨29973, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨29974, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨29975, by decide⟩),
  (.live ⟨29976, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨29977, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨29978, by decide⟩, .live ⟨29979, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨29980, by decide⟩),
  (.live ⟨29981, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨29982, by decide⟩, .live ⟨29983, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨29984, by decide⟩),
  (.live ⟨29985, by decide⟩, .live ⟨29986, by decide⟩),
  (.live ⟨29987, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨29988, by decide⟩, .live ⟨29989, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨29990, by decide⟩),
  (.live ⟨29991, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨29992, by decide⟩, .live ⟨29993, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,true,true,true,false,false,true,false], .live ⟨29994, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨29995, by decide⟩),
  (.live ⟨29996, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨29997, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨29998, by decide⟩, .live ⟨29999, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨30000, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨30001, by decide⟩),
  (.live ⟨30002, by decide⟩, .live ⟨30003, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 22249) (.missing, .missing)
def part0 : List ℕ := [22249, 22250, 22251, 22252, 22253, 22254, 22255, 22256, 22257, 22258, 22259, 22260, 22261, 22262, 22263, 22264]
def part1 : List ℕ := [22265, 22266, 22267, 22268, 22269, 22270, 22271, 22272, 22273, 22274, 22275, 22276, 22277, 22278, 22279, 22280]
def part2 : List ℕ := [22281, 22282, 22283, 22284, 22285, 22286, 22287, 22288, 22289, 22290, 22291, 22292, 22293, 22294, 22295, 22296]
def part3 : List ℕ := [22297, 22298, 22299, 22300, 22301, 22302, 22303, 22304, 22305, 22306, 22307, 22308, 22309, 22310, 22311, 22312]
def part4 : List ℕ := [22313, 22314, 22315, 22316, 22317, 22318, 22319, 22320, 22321, 22322, 22323, 22324, 22325, 22326, 22327, 22328]
def part5 : List ℕ := [22329, 22330, 22331, 22332, 22333, 22334, 22335, 22336, 22337, 22338, 22339, 22340, 22341, 22342, 22343, 22344]
def part6 : List ℕ := [22345, 22346, 22347, 22348, 22349, 22350, 22351, 22352, 22353, 22354, 22355, 22356, 22357, 22358, 22359, 22360]
def part7 : List ℕ := [22361, 22362, 22363, 22364, 22365, 22366, 22367, 22368, 22369, 22370, 22371, 22372, 22373, 22374, 22375, 22376]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 22249 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 37411) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 37411) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 37411) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 37411) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 37411) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 37411) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 37411) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 37411) = true := by decide +kernel
theorem chunk_checked : (List.range' 22249 128).all (brOkD desc 37411) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 37411) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 37411) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 37411) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 37411) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 37411) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 37411) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 37411) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 37411 22249 22377 := isem_of_all desc 37411 22249 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B17_22249

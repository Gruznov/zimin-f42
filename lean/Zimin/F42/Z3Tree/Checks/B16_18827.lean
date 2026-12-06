import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B16_18827`: parents 18827 … 18954

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 28897
(`brOkD desc 28897`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 28897 18827 18955` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B16_18827
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨25844, by decide⟩, .live ⟨25845, by decide⟩),
  (.live ⟨25846, by decide⟩, .live ⟨25847, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,false,false,false,true,false], .live ⟨25848, by decide⟩),
  (.live ⟨25849, by decide⟩, .live ⟨25850, by decide⟩),
  (.live ⟨25851, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨25852, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨25853, by decide⟩),
  (.live ⟨25854, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨25855, by decide⟩, .live ⟨25856, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,false,false,false,true,true,false,true,false], .live ⟨25857, by decide⟩),
  (.live ⟨25858, by decide⟩, .live ⟨25859, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,true,false,true,true,false,false,false,true,false], .live ⟨25860, by decide⟩),
  (.live ⟨25861, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨25862, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨25863, by decide⟩),
  (.live ⟨25864, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨25865, by decide⟩, .live ⟨25866, by decide⟩),
  (.live ⟨25867, by decide⟩, .live ⟨25868, by decide⟩),
  (.live ⟨25869, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨25870, by decide⟩, .live ⟨25871, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨25872, by decide⟩),
  (.live ⟨25873, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨25874, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,true,true,false,true,false], .live ⟨25875, by decide⟩),
  (.live ⟨25876, by decide⟩, .live ⟨25877, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨25878, by decide⟩),
  (.live ⟨25879, by decide⟩, .live ⟨25880, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,false,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨25881, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨25882, by decide⟩, .live ⟨25883, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨25884, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨25885, by decide⟩, .live ⟨25886, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨25887, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨25888, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨25889, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨25890, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨25891, by decide⟩),
  (.live ⟨25892, by decide⟩, .live ⟨25893, by decide⟩),
  (.live ⟨25894, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨25895, by decide⟩, .live ⟨25896, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨25897, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,true,false], .live ⟨25898, by decide⟩),
  (.live ⟨25899, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨25900, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨25901, by decide⟩, .live ⟨25902, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,true,false], .live ⟨25903, by decide⟩),
  (.live ⟨25904, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨25905, by decide⟩, .live ⟨25906, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,true,false], .live ⟨25907, by decide⟩),
  (.live ⟨25908, by decide⟩, .live ⟨25909, by decide⟩),
  (.live ⟨25910, by decide⟩, .live ⟨25911, by decide⟩),
  (.live ⟨25912, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨25913, by decide⟩, .live ⟨25914, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨25915, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨25916, by decide⟩, .live ⟨25917, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨25918, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨25919, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨25920, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨25921, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨25922, by decide⟩),
  (.live ⟨25923, by decide⟩, .live ⟨25924, by decide⟩),
  (.live ⟨25925, by decide⟩, .live ⟨25926, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,false,false,false,false,true,false], .live ⟨25927, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨25928, by decide⟩, .live ⟨25929, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,false,false,false,true,false], .live ⟨25930, by decide⟩),
  (.live ⟨25931, by decide⟩, .live ⟨25932, by decide⟩),
  (.live ⟨25933, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨25934, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨25935, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,false,false,false,false,true]⟩ [true,false,false,true,false,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨25936, by decide⟩),
  (.live ⟨25937, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨25938, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true,false,false,false,true]⟩ [true,false,false,true,false,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨25939, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨25940, by decide⟩),
  (.live ⟨25941, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨25942, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨25943, by decide⟩, .live ⟨25944, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨25945, by decide⟩),
  (.live ⟨25946, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨25947, by decide⟩),
  (.live ⟨25948, by decide⟩, .live ⟨25949, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨25950, by decide⟩, .live ⟨25951, by decide⟩),
  (.live ⟨25952, by decide⟩, .live ⟨25953, by decide⟩),
  (.live ⟨25954, by decide⟩, .live ⟨25955, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,false,true,false,true,false,true,true,false], .live ⟨25956, by decide⟩),
  (.live ⟨25957, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨25958, by decide⟩, .live ⟨25959, by decide⟩),
  (.live ⟨25960, by decide⟩, .live ⟨25961, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨25962, by decide⟩, .live ⟨25963, by decide⟩),
  (.live ⟨25964, by decide⟩, .live ⟨25965, by decide⟩),
  (.live ⟨25966, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨25967, by decide⟩, .live ⟨25968, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,false,true,true,true,false,false,true]),
  (.live ⟨25969, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨25970, by decide⟩, .live ⟨25971, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,false,true,false,false,true]),
  (.live ⟨25972, by decide⟩, .live ⟨25973, by decide⟩),
  (.live ⟨25974, by decide⟩, .live ⟨25975, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true]⟩ [false,true,true,false,false,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨25976, by decide⟩, .live ⟨25977, by decide⟩),
  (.live ⟨25978, by decide⟩, .live ⟨25979, by decide⟩),
  (.live ⟨25980, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨25981, by decide⟩, .live ⟨25982, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨25983, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨25984, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨25985, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,false,true]⟩ [false,true,true,false,false,false,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,false,true,false,false,true]),
  (.live ⟨25986, by decide⟩, .live ⟨25987, by decide⟩),
  (.live ⟨25988, by decide⟩, .live ⟨25989, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨25990, by decide⟩, .live ⟨25991, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 18827) (.missing, .missing)
def part0 : List ℕ := [18827, 18828, 18829, 18830, 18831, 18832, 18833, 18834, 18835, 18836, 18837, 18838, 18839, 18840, 18841, 18842]
def part1 : List ℕ := [18843, 18844, 18845, 18846, 18847, 18848, 18849, 18850, 18851, 18852, 18853, 18854, 18855, 18856, 18857, 18858]
def part2 : List ℕ := [18859, 18860, 18861, 18862, 18863, 18864, 18865, 18866, 18867, 18868, 18869, 18870, 18871, 18872, 18873, 18874]
def part3 : List ℕ := [18875, 18876, 18877, 18878, 18879, 18880, 18881, 18882, 18883, 18884, 18885, 18886, 18887, 18888, 18889, 18890]
def part4 : List ℕ := [18891, 18892, 18893, 18894, 18895, 18896, 18897, 18898, 18899, 18900, 18901, 18902, 18903, 18904, 18905, 18906]
def part5 : List ℕ := [18907, 18908, 18909, 18910, 18911, 18912, 18913, 18914, 18915, 18916, 18917, 18918, 18919, 18920, 18921, 18922]
def part6 : List ℕ := [18923, 18924, 18925, 18926, 18927, 18928, 18929, 18930, 18931, 18932, 18933, 18934, 18935, 18936, 18937, 18938]
def part7 : List ℕ := [18939, 18940, 18941, 18942, 18943, 18944, 18945, 18946, 18947, 18948, 18949, 18950, 18951, 18952, 18953, 18954]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 18827 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 28897) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 28897) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 28897) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 28897) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 28897) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 28897) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 28897) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 28897) = true := by decide +kernel
theorem chunk_checked : (List.range' 18827 128).all (brOkD desc 28897) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 28897) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 28897) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 28897) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 28897) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 28897) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 28897) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 28897) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 28897 18827 18955 := isem_of_all desc 28897 18827 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B16_18827

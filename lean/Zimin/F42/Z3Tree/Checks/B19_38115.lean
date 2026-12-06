import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B19_38115`: parents 38115 … 38242

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 54811
(`brOkD desc 54811`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 54811 38115 38243` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B19_38115
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [false,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,false,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,true,true,true,true,false,true,false], .live ⟨46906, by decide⟩),
  (.live ⟨46907, by decide⟩, .live ⟨46908, by decide⟩),
  (.live ⟨46909, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨46910, by decide⟩, .live ⟨46911, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,false,false,false], .live ⟨46912, by decide⟩),
  (.live ⟨46913, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨46914, by decide⟩, .live ⟨46915, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,true,true,true,true,true,false,false,true,false], .live ⟨46916, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,true,false,false,false], .live ⟨46917, by decide⟩),
  (.live ⟨46918, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨46919, by decide⟩, .live ⟨46920, by decide⟩),
  (.live ⟨46921, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨46922, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨46923, by decide⟩),
  (.live ⟨46924, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨46925, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨46926, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨46927, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false], .live ⟨46928, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,false,true,true,false,false,true,false], .live ⟨46929, by decide⟩),
  (.live ⟨46930, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨46931, by decide⟩, .live ⟨46932, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,false,false], .live ⟨46933, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false,true,false], .live ⟨46934, by decide⟩),
  (.live ⟨46935, by decide⟩, .live ⟨46936, by decide⟩),
  (.live ⟨46937, by decide⟩, .live ⟨46938, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨46939, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨46940, by decide⟩, .live ⟨46941, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨46942, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨46943, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨46944, by decide⟩, .live ⟨46945, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,true,true,false,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,true,true,false,true,true,true,false,false,true,false], .live ⟨46946, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false], .live ⟨46947, by decide⟩),
  (.live ⟨46948, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨46949, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,true,true,true,true,true,true,false,false,true,false], .live ⟨46950, by decide⟩),
  (.live ⟨46951, by decide⟩, .live ⟨46952, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,false,false,true,true,false,true,true,false,true,false], .live ⟨46953, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,false], .live ⟨46954, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,false,true,true,false,true,true,false,false,true,false], .live ⟨46955, by decide⟩),
  (.live ⟨46956, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨46957, by decide⟩, .live ⟨46958, by decide⟩),
  (.live ⟨46959, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨46960, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨46961, by decide⟩),
  (.live ⟨46962, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨46963, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨46964, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨46965, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,true,false], .live ⟨46966, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,true,false,true,true,false,false,true,false], .live ⟨46967, by decide⟩),
  (.live ⟨46968, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,false,false,true,true,false,false,true,true,true]⟩ [false,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true,false], .live ⟨46969, by decide⟩),
  (.live ⟨46970, by decide⟩, .live ⟨46971, by decide⟩),
  (.live ⟨46972, by decide⟩, .live ⟨46973, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨46974, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨46975, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨46976, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨46977, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,false,true,true,false,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,true,false], .live ⟨46978, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false], .live ⟨46979, by decide⟩),
  (.live ⟨46980, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,true,false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,true,false], .live ⟨46981, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨46982, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨46983, by decide⟩, .live ⟨46984, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,true,true,false,false,true,true,false,true,true,false,true,false], .live ⟨46985, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,true,true,false,false,false], .live ⟨46986, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false,true,true,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,true,false], .live ⟨46987, by decide⟩),
  (.live ⟨46988, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨46989, by decide⟩, .live ⟨46990, by decide⟩),
  (.live ⟨46991, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨46992, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨46993, by decide⟩),
  (.live ⟨46994, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨46995, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨46996, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨46997, by decide⟩),
  (.live ⟨46998, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨46999, by decide⟩, .live ⟨47000, by decide⟩),
  (.live ⟨47001, by decide⟩, .live ⟨47002, by decide⟩),
  (.live ⟨47003, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,false], .live ⟨47004, by decide⟩),
  (.live ⟨47005, by decide⟩, .live ⟨47006, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨47007, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨47008, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨47009, by decide⟩, .live ⟨47010, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,false,true,true,false,true,false], .live ⟨47011, by decide⟩),
  (.live ⟨47012, by decide⟩, .live ⟨47013, by decide⟩),
  (.live ⟨47014, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨47015, by decide⟩),
  (.live ⟨47016, by decide⟩, .live ⟨47017, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨47018, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨47019, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨47020, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨47021, by decide⟩),
  (.live ⟨47022, by decide⟩, .live ⟨47023, by decide⟩),
  (.live ⟨47024, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨47025, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨47026, by decide⟩, .live ⟨47027, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨47028, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨47029, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 38115) (.missing, .missing)
def part0 : List ℕ := [38115, 38116, 38117, 38118, 38119, 38120, 38121, 38122, 38123, 38124, 38125, 38126, 38127, 38128, 38129, 38130]
def part1 : List ℕ := [38131, 38132, 38133, 38134, 38135, 38136, 38137, 38138, 38139, 38140, 38141, 38142, 38143, 38144, 38145, 38146]
def part2 : List ℕ := [38147, 38148, 38149, 38150, 38151, 38152, 38153, 38154, 38155, 38156, 38157, 38158, 38159, 38160, 38161, 38162]
def part3 : List ℕ := [38163, 38164, 38165, 38166, 38167, 38168, 38169, 38170, 38171, 38172, 38173, 38174, 38175, 38176, 38177, 38178]
def part4 : List ℕ := [38179, 38180, 38181, 38182, 38183, 38184, 38185, 38186, 38187, 38188, 38189, 38190, 38191, 38192, 38193, 38194]
def part5 : List ℕ := [38195, 38196, 38197, 38198, 38199, 38200, 38201, 38202, 38203, 38204, 38205, 38206, 38207, 38208, 38209, 38210]
def part6 : List ℕ := [38211, 38212, 38213, 38214, 38215, 38216, 38217, 38218, 38219, 38220, 38221, 38222, 38223, 38224, 38225, 38226]
def part7 : List ℕ := [38227, 38228, 38229, 38230, 38231, 38232, 38233, 38234, 38235, 38236, 38237, 38238, 38239, 38240, 38241, 38242]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 38115 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 54811) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 54811) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 54811) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 54811) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 54811) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 54811) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 54811) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 54811) = true := by decide +kernel
theorem chunk_checked : (List.range' 38115 128).all (brOkD desc 54811) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 54811) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 54811) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 54811) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 54811) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 54811) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 54811) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 54811) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 54811 38115 38243 := isem_of_all desc 54811 38115 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B19_38115

import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B17_25833`: parents 25833 … 25960

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 37411
(`brOkD desc 37411`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 37411 25833 25961` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B17_25833
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨33951, by decide⟩, .live ⟨33952, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,true,true,true,true,false,true,false], .live ⟨33953, by decide⟩),
  (.live ⟨33954, by decide⟩, .live ⟨33955, by decide⟩),
  (.live ⟨33956, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨33957, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨33958, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨33959, by decide⟩),
  (.live ⟨33960, by decide⟩, .live ⟨33961, by decide⟩),
  (.live ⟨33962, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,false,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨33963, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨33964, by decide⟩, .live ⟨33965, by decide⟩),
  (.live ⟨33966, by decide⟩, .live ⟨33967, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,false,false,false,false,true,false], .live ⟨33968, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨33969, by decide⟩, .live ⟨33970, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,false,false,false,true,false], .live ⟨33971, by decide⟩),
  (.live ⟨33972, by decide⟩, .live ⟨33973, by decide⟩),
  (.live ⟨33974, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨33975, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨33976, by decide⟩, .live ⟨33977, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,false,false,false,false,true,true,false,true,false], .live ⟨33978, by decide⟩),
  (.live ⟨33979, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨33980, by decide⟩, .live ⟨33981, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,false,true,true,false,false,false,false,true,false], .live ⟨33982, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨33983, by decide⟩, .cut ⟨[true], [false,false], [true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨33984, by decide⟩),
  (.live ⟨33985, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨33986, by decide⟩, .live ⟨33987, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,false,false,true,true,false,true,false], .live ⟨33988, by decide⟩),
  (.live ⟨33989, by decide⟩, .live ⟨33990, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,false,false,true,false], .live ⟨33991, by decide⟩),
  (.live ⟨33992, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨33993, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨33994, by decide⟩),
  (.live ⟨33995, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨33996, by decide⟩, .live ⟨33997, by decide⟩),
  (.live ⟨33998, by decide⟩, .live ⟨33999, by decide⟩),
  (.live ⟨34000, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨34001, by decide⟩, .live ⟨34002, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨34003, by decide⟩),
  (.live ⟨34004, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨34005, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,true,false,true,false], .live ⟨34006, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨34007, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨34008, by decide⟩, .live ⟨34009, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨34010, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨34011, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨34012, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨34013, by decide⟩),
  (.live ⟨34014, by decide⟩, .live ⟨34015, by decide⟩),
  (.live ⟨34016, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨34017, by decide⟩, .live ⟨34018, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,false,false,false,true,true]⟩ [true,false,false,true,false,true,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨34019, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨34020, by decide⟩, .live ⟨34021, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨34022, by decide⟩),
  (.live ⟨34023, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨34024, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,true,false,false,false,true]⟩ [true,false,false,true,false,true,false,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨34025, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨34026, by decide⟩),
  (.live ⟨34027, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨34028, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨34029, by decide⟩, .live ⟨34030, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨34031, by decide⟩),
  (.live ⟨34032, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨34033, by decide⟩, .live ⟨34034, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨34035, by decide⟩),
  (.live ⟨34036, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨34037, by decide⟩, .live ⟨34038, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨34039, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨34040, by decide⟩, .live ⟨34041, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨34042, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨34043, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨34044, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨34045, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨34046, by decide⟩),
  (.live ⟨34047, by decide⟩, .live ⟨34048, by decide⟩),
  (.live ⟨34049, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨34050, by decide⟩, .live ⟨34051, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨34052, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,false,false,false,false,false,true,false], .live ⟨34053, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨34054, by decide⟩, .live ⟨34055, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,false,false,false,false,true,false], .live ⟨34056, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨34057, by decide⟩, .live ⟨34058, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,true,false,false,false,true,false], .live ⟨34059, by decide⟩),
  (.live ⟨34060, by decide⟩, .live ⟨34061, by decide⟩),
  (.live ⟨34062, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,false,false,false,false,false,true]⟩ [true,false,false,true,false,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨34063, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨34064, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true,false,false,false,false,true]⟩ [true,false,false,true,false,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨34065, by decide⟩),
  (.live ⟨34066, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨34067, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true,true,false,false,false,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨34068, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨34069, by decide⟩),
  (.live ⟨34070, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨34071, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,false], .live ⟨34072, by decide⟩),
  (.live ⟨34073, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨34074, by decide⟩, .live ⟨34075, by decide⟩),
  (.live ⟨34076, by decide⟩, .live ⟨34077, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨34078, by decide⟩, .live ⟨34079, by decide⟩),
  (.live ⟨34080, by decide⟩, .live ⟨34081, by decide⟩),
  (.live ⟨34082, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨34083, by decide⟩, .live ⟨34084, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,true,true,true,false,false,true]),
  (.live ⟨34085, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨34086, by decide⟩, .live ⟨34087, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,false,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 25833) (.missing, .missing)
def part0 : List ℕ := [25833, 25834, 25835, 25836, 25837, 25838, 25839, 25840, 25841, 25842, 25843, 25844, 25845, 25846, 25847, 25848]
def part1 : List ℕ := [25849, 25850, 25851, 25852, 25853, 25854, 25855, 25856, 25857, 25858, 25859, 25860, 25861, 25862, 25863, 25864]
def part2 : List ℕ := [25865, 25866, 25867, 25868, 25869, 25870, 25871, 25872, 25873, 25874, 25875, 25876, 25877, 25878, 25879, 25880]
def part3 : List ℕ := [25881, 25882, 25883, 25884, 25885, 25886, 25887, 25888, 25889, 25890, 25891, 25892, 25893, 25894, 25895, 25896]
def part4 : List ℕ := [25897, 25898, 25899, 25900, 25901, 25902, 25903, 25904, 25905, 25906, 25907, 25908, 25909, 25910, 25911, 25912]
def part5 : List ℕ := [25913, 25914, 25915, 25916, 25917, 25918, 25919, 25920, 25921, 25922, 25923, 25924, 25925, 25926, 25927, 25928]
def part6 : List ℕ := [25929, 25930, 25931, 25932, 25933, 25934, 25935, 25936, 25937, 25938, 25939, 25940, 25941, 25942, 25943, 25944]
def part7 : List ℕ := [25945, 25946, 25947, 25948, 25949, 25950, 25951, 25952, 25953, 25954, 25955, 25956, 25957, 25958, 25959, 25960]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 25833 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 37411) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 37411) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 37411) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 37411) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 37411) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 37411) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 37411) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 37411) = true := by decide +kernel
theorem chunk_checked : (List.range' 25833 128).all (brOkD desc 37411) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 37411) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 37411) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 37411) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 37411) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 37411) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 37411) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 37411) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 37411 25833 25961 := isem_of_all desc 37411 25833 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B17_25833

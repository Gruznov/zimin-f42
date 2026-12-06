import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B17_22377`: parents 22377 … 22504

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 37411
(`brOkD desc 37411`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 37411 22377 22505` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B17_22377
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨30004, by decide⟩, .live ⟨30005, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,false,false,false,true,false], .live ⟨30006, by decide⟩),
  (.live ⟨30007, by decide⟩, .live ⟨30008, by decide⟩),
  (.live ⟨30009, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨30010, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨30011, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨30012, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨30013, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,false,true,true,false,false,true,false], .live ⟨30014, by decide⟩),
  (.live ⟨30015, by decide⟩, .live ⟨30016, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,false,true,false], .live ⟨30017, by decide⟩),
  (.live ⟨30018, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨30019, by decide⟩),
  (.live ⟨30020, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨30021, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨30022, by decide⟩),
  (.live ⟨30023, by decide⟩, .live ⟨30024, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨30025, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨30026, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨30027, by decide⟩),
  (.live ⟨30028, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨30029, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨30030, by decide⟩, .live ⟨30031, by decide⟩),
  (.live ⟨30032, by decide⟩, .live ⟨30033, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨30034, by decide⟩),
  (.live ⟨30035, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨30036, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨30037, by decide⟩),
  (.live ⟨30038, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨30039, by decide⟩, .live ⟨30040, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨30041, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨30042, by decide⟩),
  (.live ⟨30043, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨30044, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨30045, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨30046, by decide⟩),
  (.live ⟨30047, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨30048, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨30049, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨30050, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨30051, by decide⟩),
  (.live ⟨30052, by decide⟩, .live ⟨30053, by decide⟩),
  (.live ⟨30054, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨30055, by decide⟩, .live ⟨30056, by decide⟩),
  (.live ⟨30057, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨30058, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨30059, by decide⟩, .live ⟨30060, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨30061, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,false,false,false,false,false,true,false], .live ⟨30062, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨30063, by decide⟩, .live ⟨30064, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,false,false,false,false,true,false], .live ⟨30065, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨30066, by decide⟩, .live ⟨30067, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,true,false,false,false,true,false], .live ⟨30068, by decide⟩),
  (.live ⟨30069, by decide⟩, .live ⟨30070, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨30071, by decide⟩),
  (.live ⟨30072, by decide⟩, .live ⟨30073, by decide⟩),
  (.live ⟨30074, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨30075, by decide⟩, .live ⟨30076, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨30077, by decide⟩),
  (.live ⟨30078, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨30079, by decide⟩, .live ⟨30080, by decide⟩),
  (.live ⟨30081, by decide⟩, .live ⟨30082, by decide⟩),
  (.live ⟨30083, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨30084, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨30085, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨30086, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨30087, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨30088, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨30089, by decide⟩, .live ⟨30090, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨30091, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨30092, by decide⟩, .live ⟨30093, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨30094, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨30095, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,true,true,false,false,true,false], .live ⟨30096, by decide⟩),
  (.live ⟨30097, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨30098, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨30099, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨30100, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨30101, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨30102, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨30103, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,true,true,false,false,true,false], .live ⟨30104, by decide⟩),
  (.live ⟨30105, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨30106, by decide⟩, .live ⟨30107, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨30108, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨30109, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨30110, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨30111, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨30112, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,true,true,false,false,true,false], .live ⟨30113, by decide⟩),
  (.live ⟨30114, by decide⟩, .live ⟨30115, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,true,false,false,false,true,false], .live ⟨30116, by decide⟩),
  (.live ⟨30117, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨30118, by decide⟩),
  (.live ⟨30119, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨30120, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨30121, by decide⟩),
  (.live ⟨30122, by decide⟩, .live ⟨30123, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨30124, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨30125, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,false,false,true,false,true,true,false], .live ⟨30126, by decide⟩),
  (.live ⟨30127, by decide⟩, .live ⟨30128, by decide⟩),
  (.live ⟨30129, by decide⟩, .live ⟨30130, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,false,true,false,false,true,true,false], .live ⟨30131, by decide⟩),
  (.live ⟨30132, by decide⟩, .live ⟨30133, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .live ⟨30134, by decide⟩),
  (.live ⟨30135, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨30136, by decide⟩, .live ⟨30137, by decide⟩),
  (.live ⟨30138, by decide⟩, .live ⟨30139, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .live ⟨30140, by decide⟩),
  (.live ⟨30141, by decide⟩, .live ⟨30142, by decide⟩),
  (.live ⟨30143, by decide⟩, .live ⟨30144, by decide⟩),
  (.live ⟨30145, by decide⟩, .live ⟨30146, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨30147, by decide⟩),
  (.live ⟨30148, by decide⟩, .live ⟨30149, by decide⟩),
  (.live ⟨30150, by decide⟩, .live ⟨30151, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 22377) (.missing, .missing)
def part0 : List ℕ := [22377, 22378, 22379, 22380, 22381, 22382, 22383, 22384, 22385, 22386, 22387, 22388, 22389, 22390, 22391, 22392]
def part1 : List ℕ := [22393, 22394, 22395, 22396, 22397, 22398, 22399, 22400, 22401, 22402, 22403, 22404, 22405, 22406, 22407, 22408]
def part2 : List ℕ := [22409, 22410, 22411, 22412, 22413, 22414, 22415, 22416, 22417, 22418, 22419, 22420, 22421, 22422, 22423, 22424]
def part3 : List ℕ := [22425, 22426, 22427, 22428, 22429, 22430, 22431, 22432, 22433, 22434, 22435, 22436, 22437, 22438, 22439, 22440]
def part4 : List ℕ := [22441, 22442, 22443, 22444, 22445, 22446, 22447, 22448, 22449, 22450, 22451, 22452, 22453, 22454, 22455, 22456]
def part5 : List ℕ := [22457, 22458, 22459, 22460, 22461, 22462, 22463, 22464, 22465, 22466, 22467, 22468, 22469, 22470, 22471, 22472]
def part6 : List ℕ := [22473, 22474, 22475, 22476, 22477, 22478, 22479, 22480, 22481, 22482, 22483, 22484, 22485, 22486, 22487, 22488]
def part7 : List ℕ := [22489, 22490, 22491, 22492, 22493, 22494, 22495, 22496, 22497, 22498, 22499, 22500, 22501, 22502, 22503, 22504]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 22377 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 37411) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 37411) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 37411) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 37411) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 37411) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 37411) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 37411) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 37411) = true := by decide +kernel
theorem chunk_checked : (List.range' 22377 128).all (brOkD desc 37411) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 37411) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 37411) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 37411) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 37411) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 37411) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 37411) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 37411) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 37411 22377 22505 := isem_of_all desc 37411 22377 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B17_22377

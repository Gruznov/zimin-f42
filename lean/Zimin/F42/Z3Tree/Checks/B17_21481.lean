import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B17_21481`: parents 21481 … 21608

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 37411
(`brOkD desc 37411`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 37411 21481 21609` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B17_21481
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨29045, by decide⟩),
  (.live ⟨29046, by decide⟩, .live ⟨29047, by decide⟩),
  (.live ⟨29048, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.live ⟨29049, by decide⟩, .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,true,false,false,false], .live ⟨29050, by decide⟩),
  (.live ⟨29051, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨29052, by decide⟩, .live ⟨29053, by decide⟩),
  (.live ⟨29054, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨29055, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,false], .live ⟨29056, by decide⟩),
  (.live ⟨29057, by decide⟩, .live ⟨29058, by decide⟩),
  (.live ⟨29059, by decide⟩, .live ⟨29060, by decide⟩),
  (.live ⟨29061, by decide⟩, .live ⟨29062, by decide⟩),
  (.live ⟨29063, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨29064, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,false,false], .live ⟨29065, by decide⟩),
  (.live ⟨29066, by decide⟩, .live ⟨29067, by decide⟩),
  (.live ⟨29068, by decide⟩, .live ⟨29069, by decide⟩),
  (.live ⟨29070, by decide⟩, .live ⟨29071, by decide⟩),
  (.live ⟨29072, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨29073, by decide⟩),
  (.live ⟨29074, by decide⟩, .live ⟨29075, by decide⟩),
  (.live ⟨29076, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨29077, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨29078, by decide⟩, .live ⟨29079, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨29080, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .live ⟨29081, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,true,false,true,false], .live ⟨29082, by decide⟩),
  (.live ⟨29083, by decide⟩, .live ⟨29084, by decide⟩),
  (.live ⟨29085, by decide⟩, .live ⟨29086, by decide⟩),
  (.live ⟨29087, by decide⟩, .live ⟨29088, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨29089, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨29090, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨29091, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨29092, by decide⟩),
  (.live ⟨29093, by decide⟩, .live ⟨29094, by decide⟩),
  (.live ⟨29095, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨29096, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨29097, by decide⟩, .live ⟨29098, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨29099, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false], .live ⟨29100, by decide⟩),
  (.live ⟨29101, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨29102, by decide⟩, .live ⟨29103, by decide⟩),
  (.live ⟨29104, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true]⟩ [true,false,true,true,true,false,false,true,true,false,true]),
  (.live ⟨29105, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,false], .live ⟨29106, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false], .live ⟨29107, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨29108, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨29109, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨29110, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨29111, by decide⟩, .live ⟨29112, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,false]⟩ [false,true,false,true,true,false,true,true,true,true,false,false,true,false], .live ⟨29113, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,true,true,true,false,false,false], .live ⟨29114, by decide⟩),
  (.live ⟨29115, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨29116, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨29117, by decide⟩),
  (.live ⟨29118, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨29119, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨29120, by decide⟩, .live ⟨29121, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨29122, by decide⟩),
  (.live ⟨29123, by decide⟩, .live ⟨29124, by decide⟩),
  (.live ⟨29125, by decide⟩, .live ⟨29126, by decide⟩),
  (.live ⟨29127, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨29128, by decide⟩, .live ⟨29129, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨29130, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨29131, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨29132, by decide⟩, .live ⟨29133, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .live ⟨29134, by decide⟩),
  (.live ⟨29135, by decide⟩, .live ⟨29136, by decide⟩),
  (.live ⟨29137, by decide⟩, .live ⟨29138, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨29139, by decide⟩, .live ⟨29140, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨29141, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨29142, by decide⟩, .live ⟨29143, by decide⟩),
  (.live ⟨29144, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,true]⟩ [false,true,true,false,false,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false]⟩ [true,false,false,true,true,true,true,false,true,false,false,true]),
  (.live ⟨29145, by decide⟩, .live ⟨29146, by decide⟩),
  (.live ⟨29147, by decide⟩, .live ⟨29148, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨29149, by decide⟩, .live ⟨29150, by decide⟩),
  (.live ⟨29151, by decide⟩, .live ⟨29152, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨29153, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨29154, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨29155, by decide⟩, .cut ⟨[true], [false], [false,false,true,true]⟩ [true,false,true,false,false,true,true,true,false,true]),
  (.live ⟨29156, by decide⟩, .live ⟨29157, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,false]⟩ [false,true,true,false,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,false], .live ⟨29158, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,false,true,true,true,true,true,false,false,false], .live ⟨29159, by decide⟩),
  (.live ⟨29160, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨29161, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .live ⟨29162, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨29163, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨29164, by decide⟩, .live ⟨29165, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,true,false,false,false], .live ⟨29166, by decide⟩),
  (.live ⟨29167, by decide⟩, .live ⟨29168, by decide⟩),
  (.live ⟨29169, by decide⟩, .live ⟨29170, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false], .live ⟨29171, by decide⟩),
  (.live ⟨29172, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨29173, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨29174, by decide⟩, .live ⟨29175, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,true,false,false,false], .live ⟨29176, by decide⟩),
  (.live ⟨29177, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨29178, by decide⟩, .live ⟨29179, by decide⟩),
  (.live ⟨29180, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨29181, by decide⟩),
  (.live ⟨29182, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨29183, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨29184, by decide⟩, .live ⟨29185, by decide⟩),
  (.live ⟨29186, by decide⟩, .live ⟨29187, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 21481) (.missing, .missing)
def part0 : List ℕ := [21481, 21482, 21483, 21484, 21485, 21486, 21487, 21488, 21489, 21490, 21491, 21492, 21493, 21494, 21495, 21496]
def part1 : List ℕ := [21497, 21498, 21499, 21500, 21501, 21502, 21503, 21504, 21505, 21506, 21507, 21508, 21509, 21510, 21511, 21512]
def part2 : List ℕ := [21513, 21514, 21515, 21516, 21517, 21518, 21519, 21520, 21521, 21522, 21523, 21524, 21525, 21526, 21527, 21528]
def part3 : List ℕ := [21529, 21530, 21531, 21532, 21533, 21534, 21535, 21536, 21537, 21538, 21539, 21540, 21541, 21542, 21543, 21544]
def part4 : List ℕ := [21545, 21546, 21547, 21548, 21549, 21550, 21551, 21552, 21553, 21554, 21555, 21556, 21557, 21558, 21559, 21560]
def part5 : List ℕ := [21561, 21562, 21563, 21564, 21565, 21566, 21567, 21568, 21569, 21570, 21571, 21572, 21573, 21574, 21575, 21576]
def part6 : List ℕ := [21577, 21578, 21579, 21580, 21581, 21582, 21583, 21584, 21585, 21586, 21587, 21588, 21589, 21590, 21591, 21592]
def part7 : List ℕ := [21593, 21594, 21595, 21596, 21597, 21598, 21599, 21600, 21601, 21602, 21603, 21604, 21605, 21606, 21607, 21608]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 21481 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 37411) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 37411) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 37411) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 37411) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 37411) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 37411) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 37411) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 37411) = true := by decide +kernel
theorem chunk_checked : (List.range' 21481 128).all (brOkD desc 37411) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 37411) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 37411) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 37411) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 37411) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 37411) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 37411) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 37411) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 37411 21481 21609 := isem_of_all desc 37411 21481 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B17_21481

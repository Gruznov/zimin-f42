import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_32353`: parents 32353 … 32480

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 32353 32481` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_32353
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨41024, by decide⟩),
  (.live ⟨41025, by decide⟩, .live ⟨41026, by decide⟩),
  (.live ⟨41027, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨41028, by decide⟩, .live ⟨41029, by decide⟩),
  (.live ⟨41030, by decide⟩, .live ⟨41031, by decide⟩),
  (.live ⟨41032, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨41033, by decide⟩, .live ⟨41034, by decide⟩),
  (.live ⟨41035, by decide⟩, .live ⟨41036, by decide⟩),
  (.live ⟨41037, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨41038, by decide⟩, .live ⟨41039, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨41040, by decide⟩),
  (.live ⟨41041, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨41042, by decide⟩, .live ⟨41043, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,false,false,true,false], .live ⟨41044, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨41045, by decide⟩),
  (.live ⟨41046, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨41047, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,false,false,true,false], .live ⟨41048, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨41049, by decide⟩),
  (.live ⟨41050, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨41051, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,false,false,false,true,true,false], .live ⟨41052, by decide⟩),
  (.live ⟨41053, by decide⟩, .live ⟨41054, by decide⟩),
  (.live ⟨41055, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,true,true]⟩ [true,false,true,false,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨41056, by decide⟩, .live ⟨41057, by decide⟩),
  (.live ⟨41058, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨41059, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨41060, by decide⟩, .live ⟨41061, by decide⟩),
  (.live ⟨41062, by decide⟩, .live ⟨41063, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,true,false], .live ⟨41064, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨41065, by decide⟩, .live ⟨41066, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨41067, by decide⟩),
  (.live ⟨41068, by decide⟩, .live ⟨41069, by decide⟩),
  (.live ⟨41070, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨41071, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨41072, by decide⟩),
  (.live ⟨41073, by decide⟩, .live ⟨41074, by decide⟩),
  (.live ⟨41075, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.live ⟨41076, by decide⟩, .live ⟨41077, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨41078, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨41079, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨41080, by decide⟩, .live ⟨41081, by decide⟩),
  (.live ⟨41082, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨41083, by decide⟩),
  (.live ⟨41084, by decide⟩, .live ⟨41085, by decide⟩),
  (.live ⟨41086, by decide⟩, .live ⟨41087, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨41088, by decide⟩),
  (.live ⟨41089, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨41090, by decide⟩),
  (.live ⟨41091, by decide⟩, .live ⟨41092, by decide⟩),
  (.live ⟨41093, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨41094, by decide⟩),
  (.live ⟨41095, by decide⟩, .live ⟨41096, by decide⟩),
  (.live ⟨41097, by decide⟩, .live ⟨41098, by decide⟩),
  (.live ⟨41099, by decide⟩, .live ⟨41100, by decide⟩),
  (.live ⟨41101, by decide⟩, .live ⟨41102, by decide⟩),
  (.live ⟨41103, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨41104, by decide⟩, .live ⟨41105, by decide⟩),
  (.live ⟨41106, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨41107, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨41108, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨41109, by decide⟩, .live ⟨41110, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨41111, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false,false,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨41112, by decide⟩, .live ⟨41113, by decide⟩),
  (.live ⟨41114, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨41115, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨41116, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨41117, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨41118, by decide⟩, .live ⟨41119, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨41120, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨41121, by decide⟩),
  (.live ⟨41122, by decide⟩, .live ⟨41123, by decide⟩),
  (.live ⟨41124, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨41125, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨41126, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨41127, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨41128, by decide⟩, .live ⟨41129, by decide⟩),
  (.live ⟨41130, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨41131, by decide⟩),
  (.live ⟨41132, by decide⟩, .live ⟨41133, by decide⟩),
  (.live ⟨41134, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.live ⟨41135, by decide⟩, .live ⟨41136, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨41137, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨41138, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨41139, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨41140, by decide⟩, .live ⟨41141, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨41142, by decide⟩),
  (.live ⟨41143, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,false,true,true,false,true,true,true]),
  (.live ⟨41144, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .live ⟨41145, by decide⟩),
  (.live ⟨41146, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,true,false,false,true,true,true]),
  (.live ⟨41147, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨41148, by decide⟩, .live ⟨41149, by decide⟩),
  (.live ⟨41150, by decide⟩, .live ⟨41151, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨41152, by decide⟩),
  (.live ⟨41153, by decide⟩, .live ⟨41154, by decide⟩),
  (.live ⟨41155, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .live ⟨41156, by decide⟩),
  (.live ⟨41157, by decide⟩, .live ⟨41158, by decide⟩),
  (.live ⟨41159, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,true,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 32353) (.missing, .missing)
def part0 : List ℕ := [32353, 32354, 32355, 32356, 32357, 32358, 32359, 32360, 32361, 32362, 32363, 32364, 32365, 32366, 32367, 32368]
def part1 : List ℕ := [32369, 32370, 32371, 32372, 32373, 32374, 32375, 32376, 32377, 32378, 32379, 32380, 32381, 32382, 32383, 32384]
def part2 : List ℕ := [32385, 32386, 32387, 32388, 32389, 32390, 32391, 32392, 32393, 32394, 32395, 32396, 32397, 32398, 32399, 32400]
def part3 : List ℕ := [32401, 32402, 32403, 32404, 32405, 32406, 32407, 32408, 32409, 32410, 32411, 32412, 32413, 32414, 32415, 32416]
def part4 : List ℕ := [32417, 32418, 32419, 32420, 32421, 32422, 32423, 32424, 32425, 32426, 32427, 32428, 32429, 32430, 32431, 32432]
def part5 : List ℕ := [32433, 32434, 32435, 32436, 32437, 32438, 32439, 32440, 32441, 32442, 32443, 32444, 32445, 32446, 32447, 32448]
def part6 : List ℕ := [32449, 32450, 32451, 32452, 32453, 32454, 32455, 32456, 32457, 32458, 32459, 32460, 32461, 32462, 32463, 32464]
def part7 : List ℕ := [32465, 32466, 32467, 32468, 32469, 32470, 32471, 32472, 32473, 32474, 32475, 32476, 32477, 32478, 32479, 32480]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 32353 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 46291) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 46291) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 32353 128).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 46291) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 46291) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 46291) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 32353 32481 := isem_of_all desc 46291 32353 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_32353

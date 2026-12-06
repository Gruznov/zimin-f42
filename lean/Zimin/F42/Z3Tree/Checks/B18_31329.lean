import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_31329`: parents 31329 … 31456

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 31329 31457` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_31329
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,true,true,true,true,true,false,false,true,false], .live ⟨39995, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,true,false,false,false], .live ⟨39996, by decide⟩),
  (.live ⟨39997, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨39998, by decide⟩, .live ⟨39999, by decide⟩),
  (.live ⟨40000, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨40001, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨40002, by decide⟩),
  (.live ⟨40003, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨40004, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨40005, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨40006, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false], .live ⟨40007, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,false,true,true,false,false,true,false], .live ⟨40008, by decide⟩),
  (.live ⟨40009, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨40010, by decide⟩, .live ⟨40011, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,false,false], .live ⟨40012, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,true,false,true,true,false,true,false], .live ⟨40013, by decide⟩),
  (.live ⟨40014, by decide⟩, .live ⟨40015, by decide⟩),
  (.live ⟨40016, by decide⟩, .live ⟨40017, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨40018, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨40019, by decide⟩, .live ⟨40020, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨40021, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨40022, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨40023, by decide⟩, .live ⟨40024, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,true,true,false,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,true,true,false,true,true,true,false,false,true,false], .live ⟨40025, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false], .live ⟨40026, by decide⟩),
  (.live ⟨40027, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨40028, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,true,true,true,true,true,true,false,false,true,false], .live ⟨40029, by decide⟩),
  (.live ⟨40030, by decide⟩, .live ⟨40031, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,false,false,true,true,false,true,true,false,true,false], .live ⟨40032, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,false], .live ⟨40033, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,false,true,true,false,true,true,false,false,true,false], .live ⟨40034, by decide⟩),
  (.live ⟨40035, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨40036, by decide⟩, .live ⟨40037, by decide⟩),
  (.live ⟨40038, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨40039, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨40040, by decide⟩),
  (.live ⟨40041, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨40042, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨40043, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨40044, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,true,false], .live ⟨40045, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,true,false,true,true,false,false,true,false], .live ⟨40046, by decide⟩),
  (.live ⟨40047, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,false,false,true,true,false,false,true,true,true]⟩ [false,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true,false], .live ⟨40048, by decide⟩),
  (.live ⟨40049, by decide⟩, .live ⟨40050, by decide⟩),
  (.live ⟨40051, by decide⟩, .live ⟨40052, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨40053, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨40054, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨40055, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨40056, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,false,true,true,false,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,true,false], .live ⟨40057, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false], .live ⟨40058, by decide⟩),
  (.live ⟨40059, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,true,false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,true,false], .live ⟨40060, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨40061, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨40062, by decide⟩, .live ⟨40063, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,true,true,false,false,true,true,false,true,true,false,true,false], .live ⟨40064, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,true,true,false,false,false], .live ⟨40065, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false,true,true,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,true,false], .live ⟨40066, by decide⟩),
  (.live ⟨40067, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨40068, by decide⟩, .live ⟨40069, by decide⟩),
  (.live ⟨40070, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨40071, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨40072, by decide⟩),
  (.live ⟨40073, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨40074, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨40075, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨40076, by decide⟩),
  (.live ⟨40077, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨40078, by decide⟩, .live ⟨40079, by decide⟩),
  (.live ⟨40080, by decide⟩, .live ⟨40081, by decide⟩),
  (.live ⟨40082, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,false], .live ⟨40083, by decide⟩),
  (.live ⟨40084, by decide⟩, .live ⟨40085, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨40086, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨40087, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨40088, by decide⟩, .live ⟨40089, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,false,true,true,false,true,false], .live ⟨40090, by decide⟩),
  (.live ⟨40091, by decide⟩, .live ⟨40092, by decide⟩),
  (.live ⟨40093, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨40094, by decide⟩),
  (.live ⟨40095, by decide⟩, .live ⟨40096, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨40097, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨40098, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨40099, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨40100, by decide⟩),
  (.live ⟨40101, by decide⟩, .live ⟨40102, by decide⟩),
  (.live ⟨40103, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨40104, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨40105, by decide⟩, .live ⟨40106, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨40107, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨40108, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨40109, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,true,true,true,false,true,true,false,true,false], .live ⟨40110, by decide⟩),
  (.live ⟨40111, by decide⟩, .live ⟨40112, by decide⟩),
  (.live ⟨40113, by decide⟩, .live ⟨40114, by decide⟩),
  (.live ⟨40115, by decide⟩, .live ⟨40116, by decide⟩),
  (.live ⟨40117, by decide⟩, .live ⟨40118, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,false,true,true,true,false,true,false], .live ⟨40119, by decide⟩),
  (.live ⟨40120, by decide⟩, .live ⟨40121, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 31329) (.missing, .missing)
def part0 : List ℕ := [31329, 31330, 31331, 31332, 31333, 31334, 31335, 31336, 31337, 31338, 31339, 31340, 31341, 31342, 31343, 31344]
def part1 : List ℕ := [31345, 31346, 31347, 31348, 31349, 31350, 31351, 31352, 31353, 31354, 31355, 31356, 31357, 31358, 31359, 31360]
def part2 : List ℕ := [31361, 31362, 31363, 31364, 31365, 31366, 31367, 31368, 31369, 31370, 31371, 31372, 31373, 31374, 31375, 31376]
def part3 : List ℕ := [31377, 31378, 31379, 31380, 31381, 31382, 31383, 31384, 31385, 31386, 31387, 31388, 31389, 31390, 31391, 31392]
def part4 : List ℕ := [31393, 31394, 31395, 31396, 31397, 31398, 31399, 31400, 31401, 31402, 31403, 31404, 31405, 31406, 31407, 31408]
def part5 : List ℕ := [31409, 31410, 31411, 31412, 31413, 31414, 31415, 31416, 31417, 31418, 31419, 31420, 31421, 31422, 31423, 31424]
def part6 : List ℕ := [31425, 31426, 31427, 31428, 31429, 31430, 31431, 31432, 31433, 31434, 31435, 31436, 31437, 31438, 31439, 31440]
def part7 : List ℕ := [31441, 31442, 31443, 31444, 31445, 31446, 31447, 31448, 31449, 31450, 31451, 31452, 31453, 31454, 31455, 31456]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 31329 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 46291) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 46291) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 31329 128).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 46291) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 46291) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 46291) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 31329 31457 := isem_of_all desc 46291 31329 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_31329

import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_36193`: parents 36193 … 36320

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 36193 36321` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_36193
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨45063, by decide⟩, .live ⟨45064, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,false], .live ⟨45065, by decide⟩),
  (.live ⟨45066, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨45067, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨45068, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨45069, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨45070, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨45071, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨45072, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨45073, by decide⟩),
  (.live ⟨45074, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨45075, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨45076, by decide⟩, .live ⟨45077, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨45078, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨45079, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨45080, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨45081, by decide⟩),
  (.live ⟨45082, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨45083, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨45084, by decide⟩, .live ⟨45085, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨45086, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨45087, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨45088, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨45089, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨45090, by decide⟩),
  (.live ⟨45091, by decide⟩, .live ⟨45092, by decide⟩),
  (.live ⟨45093, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,false,false,false,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨45094, by decide⟩, .live ⟨45095, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨45096, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,true,false], .live ⟨45097, by decide⟩),
  (.live ⟨45098, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨45099, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,true,false,false,false,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨45100, by decide⟩, .live ⟨45101, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,true,false], .live ⟨45102, by decide⟩),
  (.live ⟨45103, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨45104, by decide⟩, .live ⟨45105, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,true,false], .live ⟨45106, by decide⟩),
  (.live ⟨45107, by decide⟩, .live ⟨45108, by decide⟩),
  (.live ⟨45109, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨45110, by decide⟩, .live ⟨45111, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨45112, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨45113, by decide⟩, .live ⟨45114, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨45115, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨45116, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨45117, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨45118, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨45119, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨45120, by decide⟩),
  (.live ⟨45121, by decide⟩, .live ⟨45122, by decide⟩),
  (.live ⟨45123, by decide⟩, .live ⟨45124, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,false,false,false,false,true,false], .live ⟨45125, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨45126, by decide⟩, .live ⟨45127, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨45128, by decide⟩),
  (.live ⟨45129, by decide⟩, .live ⟨45130, by decide⟩),
  (.live ⟨45131, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨45132, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨45133, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨45134, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨45135, by decide⟩),
  (.live ⟨45136, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨45137, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨45138, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨45139, by decide⟩),
  (.live ⟨45140, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨45141, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true,true,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨45142, by decide⟩, .live ⟨45143, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨45144, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨45145, by decide⟩),
  (.live ⟨45146, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨45147, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨45148, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨45149, by decide⟩, .live ⟨45150, by decide⟩),
  (.live ⟨45151, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨45152, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨45153, by decide⟩),
  (.live ⟨45154, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨45155, by decide⟩),
  (.live ⟨45156, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨45157, by decide⟩, .live ⟨45158, by decide⟩),
  (.live ⟨45159, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,false,true,true,false,true]),
  (.live ⟨45160, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨45161, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨45162, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨45163, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨45164, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨45165, by decide⟩, .live ⟨45166, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,false], .live ⟨45167, by decide⟩),
  (.live ⟨45168, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨45169, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨45170, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨45171, by decide⟩),
  (.live ⟨45172, by decide⟩, .live ⟨45173, by decide⟩),
  (.live ⟨45174, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨45175, by decide⟩, .live ⟨45176, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨45177, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨45178, by decide⟩, .live ⟨45179, by decide⟩),
  (.live ⟨45180, by decide⟩, .live ⟨45181, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,true,false], .live ⟨45182, by decide⟩),
  (.live ⟨45183, by decide⟩, .live ⟨45184, by decide⟩),
  (.live ⟨45185, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨45186, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨45187, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨45188, by decide⟩),
  (.live ⟨45189, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨45190, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨45191, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨45192, by decide⟩),
  (.live ⟨45193, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨45194, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨45195, by decide⟩, .live ⟨45196, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨45197, by decide⟩),
  (.live ⟨45198, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 36193) (.missing, .missing)
def part0 : List ℕ := [36193, 36194, 36195, 36196, 36197, 36198, 36199, 36200, 36201, 36202, 36203, 36204, 36205, 36206, 36207, 36208]
def part1 : List ℕ := [36209, 36210, 36211, 36212, 36213, 36214, 36215, 36216, 36217, 36218, 36219, 36220, 36221, 36222, 36223, 36224]
def part2 : List ℕ := [36225, 36226, 36227, 36228, 36229, 36230, 36231, 36232, 36233, 36234, 36235, 36236, 36237, 36238, 36239, 36240]
def part3 : List ℕ := [36241, 36242, 36243, 36244, 36245, 36246, 36247, 36248, 36249, 36250, 36251, 36252, 36253, 36254, 36255, 36256]
def part4 : List ℕ := [36257, 36258, 36259, 36260, 36261, 36262, 36263, 36264, 36265, 36266, 36267, 36268, 36269, 36270, 36271, 36272]
def part5 : List ℕ := [36273, 36274, 36275, 36276, 36277, 36278, 36279, 36280, 36281, 36282, 36283, 36284, 36285, 36286, 36287, 36288]
def part6 : List ℕ := [36289, 36290, 36291, 36292, 36293, 36294, 36295, 36296, 36297, 36298, 36299, 36300, 36301, 36302, 36303, 36304]
def part7 : List ℕ := [36305, 36306, 36307, 36308, 36309, 36310, 36311, 36312, 36313, 36314, 36315, 36316, 36317, 36318, 36319, 36320]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 36193 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 46291) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 46291) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 36193 128).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 46291) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 46291) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 46291) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 36193 36321 := isem_of_all desc 46291 36193 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_36193

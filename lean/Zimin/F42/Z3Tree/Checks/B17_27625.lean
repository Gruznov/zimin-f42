import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B17_27625`: parents 27625 … 27752

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 37411
(`brOkD desc 37411`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 37411 27625 27753` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B17_27625
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨36020, by decide⟩, .live ⟨36021, by decide⟩),
  (.live ⟨36022, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨36023, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨36024, by decide⟩, .live ⟨36025, by decide⟩),
  (.live ⟨36026, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨36027, by decide⟩),
  (.live ⟨36028, by decide⟩, .live ⟨36029, by decide⟩),
  (.live ⟨36030, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true,false,false,false]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨36031, by decide⟩, .live ⟨36032, by decide⟩),
  (.live ⟨36033, by decide⟩, .live ⟨36034, by decide⟩),
  (.live ⟨36035, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨36036, by decide⟩, .live ⟨36037, by decide⟩),
  (.live ⟨36038, by decide⟩, .live ⟨36039, by decide⟩),
  (.live ⟨36040, by decide⟩, .live ⟨36041, by decide⟩),
  (.live ⟨36042, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨36043, by decide⟩, .live ⟨36044, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,true,false]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨36045, by decide⟩),
  (.live ⟨36046, by decide⟩, .live ⟨36047, by decide⟩),
  (.live ⟨36048, by decide⟩, .live ⟨36049, by decide⟩),
  (.live ⟨36050, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨36051, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨36052, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true,true,false]⟩ [true,false,false,true,true,true,false,false,false,false,true,true,false,true,false,false,true]),
  (.live ⟨36053, by decide⟩, .live ⟨36054, by decide⟩),
  (.live ⟨36055, by decide⟩, .live ⟨36056, by decide⟩),
  (.live ⟨36057, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨36058, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨36059, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,false,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨36060, by decide⟩, .live ⟨36061, by decide⟩),
  (.live ⟨36062, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨36063, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨36064, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨36065, by decide⟩),
  (.live ⟨36066, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨36067, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨36068, by decide⟩, .live ⟨36069, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,true,false], .live ⟨36070, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨36071, by decide⟩, .live ⟨36072, by decide⟩),
  (.live ⟨36073, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,false,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨36074, by decide⟩, .live ⟨36075, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨36076, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false]⟩ [false,true,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨36077, by decide⟩, .live ⟨36078, by decide⟩),
  (.live ⟨36079, by decide⟩, .live ⟨36080, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨36081, by decide⟩, .live ⟨36082, by decide⟩),
  (.live ⟨36083, by decide⟩, .live ⟨36084, by decide⟩),
  (.live ⟨36085, by decide⟩, .live ⟨36086, by decide⟩),
  (.live ⟨36087, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨36088, by decide⟩, .live ⟨36089, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,true,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨36090, by decide⟩),
  (.live ⟨36091, by decide⟩, .live ⟨36092, by decide⟩),
  (.live ⟨36093, by decide⟩, .live ⟨36094, by decide⟩),
  (.live ⟨36095, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨36096, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨36097, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true,true,false]⟩ [true,false,false,true,true,true,true,false,false,false,true,true,false,true,false,false,true]),
  (.live ⟨36098, by decide⟩, .live ⟨36099, by decide⟩),
  (.live ⟨36100, by decide⟩, .live ⟨36101, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨36102, by decide⟩),
  (.live ⟨36103, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨36104, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,true,false,false,false,true,true,false,false,true]),
  (.live ⟨36105, by decide⟩, .live ⟨36106, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨36107, by decide⟩),
  (.live ⟨36108, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,true,true,true]),
  (.live ⟨36109, by decide⟩, .live ⟨36110, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨36111, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨36112, by decide⟩),
  (.live ⟨36113, by decide⟩, .live ⟨36114, by decide⟩),
  (.live ⟨36115, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,false,true,true,false,false,false,true,false,false,true]),
  (.live ⟨36116, by decide⟩, .live ⟨36117, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨36118, by decide⟩),
  (.live ⟨36119, by decide⟩, .live ⟨36120, by decide⟩),
  (.live ⟨36121, by decide⟩, .live ⟨36122, by decide⟩),
  (.live ⟨36123, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨36124, by decide⟩, .live ⟨36125, by decide⟩),
  (.live ⟨36126, by decide⟩, .live ⟨36127, by decide⟩),
  (.live ⟨36128, by decide⟩, .live ⟨36129, by decide⟩),
  (.live ⟨36130, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.live ⟨36131, by decide⟩, .live ⟨36132, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,true,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨36133, by decide⟩),
  (.live ⟨36134, by decide⟩, .live ⟨36135, by decide⟩),
  (.live ⟨36136, by decide⟩, .live ⟨36137, by decide⟩),
  (.live ⟨36138, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨36139, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨36140, by decide⟩),
  (.live ⟨36141, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨36142, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨36143, by decide⟩, .live ⟨36144, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨36145, by decide⟩),
  (.live ⟨36146, by decide⟩, .live ⟨36147, by decide⟩),
  (.live ⟨36148, by decide⟩, .live ⟨36149, by decide⟩),
  (.live ⟨36150, by decide⟩, .live ⟨36151, by decide⟩),
  (.live ⟨36152, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨36153, by decide⟩, .live ⟨36154, by decide⟩),
  (.live ⟨36155, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨36156, by decide⟩, .live ⟨36157, by decide⟩),
  (.live ⟨36158, by decide⟩, .live ⟨36159, by decide⟩),
  (.live ⟨36160, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨36161, by decide⟩, .live ⟨36162, by decide⟩),
  (.live ⟨36163, by decide⟩, .live ⟨36164, by decide⟩),
  (.live ⟨36165, by decide⟩, .live ⟨36166, by decide⟩),
  (.live ⟨36167, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 27625) (.missing, .missing)
def part0 : List ℕ := [27625, 27626, 27627, 27628, 27629, 27630, 27631, 27632, 27633, 27634, 27635, 27636, 27637, 27638, 27639, 27640]
def part1 : List ℕ := [27641, 27642, 27643, 27644, 27645, 27646, 27647, 27648, 27649, 27650, 27651, 27652, 27653, 27654, 27655, 27656]
def part2 : List ℕ := [27657, 27658, 27659, 27660, 27661, 27662, 27663, 27664, 27665, 27666, 27667, 27668, 27669, 27670, 27671, 27672]
def part3 : List ℕ := [27673, 27674, 27675, 27676, 27677, 27678, 27679, 27680, 27681, 27682, 27683, 27684, 27685, 27686, 27687, 27688]
def part4 : List ℕ := [27689, 27690, 27691, 27692, 27693, 27694, 27695, 27696, 27697, 27698, 27699, 27700, 27701, 27702, 27703, 27704]
def part5 : List ℕ := [27705, 27706, 27707, 27708, 27709, 27710, 27711, 27712, 27713, 27714, 27715, 27716, 27717, 27718, 27719, 27720]
def part6 : List ℕ := [27721, 27722, 27723, 27724, 27725, 27726, 27727, 27728, 27729, 27730, 27731, 27732, 27733, 27734, 27735, 27736]
def part7 : List ℕ := [27737, 27738, 27739, 27740, 27741, 27742, 27743, 27744, 27745, 27746, 27747, 27748, 27749, 27750, 27751, 27752]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 27625 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 37411) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 37411) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 37411) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 37411) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 37411) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 37411) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 37411) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 37411) = true := by decide +kernel
theorem chunk_checked : (List.range' 27625 128).all (brOkD desc 37411) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 37411) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 37411) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 37411) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 37411) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 37411) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 37411) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 37411) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 37411 27625 27753 := isem_of_all desc 37411 27625 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B17_27625

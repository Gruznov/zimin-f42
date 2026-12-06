import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B19_40803`: parents 40803 … 40930

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 54811
(`brOkD desc 54811`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 54811 40803 40931` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B19_40803
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨49559, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨49560, by decide⟩, .live ⟨49561, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨49562, by decide⟩),
  (.live ⟨49563, by decide⟩, .live ⟨49564, by decide⟩),
  (.live ⟨49565, by decide⟩, .live ⟨49566, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨49567, by decide⟩, .live ⟨49568, by decide⟩),
  (.live ⟨49569, by decide⟩, .live ⟨49570, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨49571, by decide⟩),
  (.live ⟨49572, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨49573, by decide⟩, .live ⟨49574, by decide⟩),
  (.live ⟨49575, by decide⟩, .live ⟨49576, by decide⟩),
  (.live ⟨49577, by decide⟩, .live ⟨49578, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨49579, by decide⟩, .live ⟨49580, by decide⟩),
  (.live ⟨49581, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.live ⟨49582, by decide⟩, .live ⟨49583, by decide⟩),
  (.live ⟨49584, by decide⟩, .live ⟨49585, by decide⟩),
  (.live ⟨49586, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,true,false]⟩ [true,false,false,true,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨49587, by decide⟩, .live ⟨49588, by decide⟩),
  (.live ⟨49589, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨49590, by decide⟩, .live ⟨49591, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨49592, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨49593, by decide⟩, .live ⟨49594, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨49595, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨49596, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨49597, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,false,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,false,false,false,true,true,false], .live ⟨49598, by decide⟩),
  (.live ⟨49599, by decide⟩, .live ⟨49600, by decide⟩),
  (.live ⟨49601, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨49602, by decide⟩, .live ⟨49603, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,true,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,false,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨49604, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨49605, by decide⟩, .live ⟨49606, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨49607, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,true,false], .live ⟨49608, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨49609, by decide⟩, .live ⟨49610, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,true,false], .live ⟨49611, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,true,false,false]⟩ [false,true,true,false,true,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨49612, by decide⟩, .live ⟨49613, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,true,false], .live ⟨49614, by decide⟩),
  (.live ⟨49615, by decide⟩, .live ⟨49616, by decide⟩),
  (.live ⟨49617, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨49618, by decide⟩, .live ⟨49619, by decide⟩),
  (.live ⟨49620, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨49621, by decide⟩),
  (.live ⟨49622, by decide⟩, .live ⟨49623, by decide⟩),
  (.live ⟨49624, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true,true,false,false,false]⟩ [true,false,false,true,true,false,true,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨49625, by decide⟩, .live ⟨49626, by decide⟩),
  (.live ⟨49627, by decide⟩, .live ⟨49628, by decide⟩),
  (.live ⟨49629, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,false,true,false]⟩ [true,false,false,true,true,true,false,false,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨49630, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false,false,true,false,true]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨49631, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,true,false,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,true,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨49632, by decide⟩, .live ⟨49633, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false,false,false,true]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,true,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨49634, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false,true,false,true]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨49635, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨49636, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,true,false,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨49637, by decide⟩, .live ⟨49638, by decide⟩),
  (.live ⟨49639, by decide⟩, .live ⟨49640, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false,false,false,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,true,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨49641, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false,true,false,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨49642, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨49643, by decide⟩, .live ⟨49644, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨49645, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,true,false,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,true,true,true]),
  (.live ⟨49646, by decide⟩, .live ⟨49647, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨49648, by decide⟩, .live ⟨49649, by decide⟩),
  (.live ⟨49650, by decide⟩, .live ⟨49651, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false,false,false,true]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,true,false]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨49652, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨49653, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨49654, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨49655, by decide⟩, .live ⟨49656, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨49657, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨49658, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨49659, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨49660, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨49661, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨49662, by decide⟩, .live ⟨49663, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨49664, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨49665, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨49666, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨49667, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,true,false], .live ⟨49668, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨49669, by decide⟩, .live ⟨49670, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,true,false], .live ⟨49671, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,true,true,true,true,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨49672, by decide⟩, .live ⟨49673, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,true,false], .live ⟨49674, by decide⟩),
  (.live ⟨49675, by decide⟩, .live ⟨49676, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 40803) (.missing, .missing)
def part0 : List ℕ := [40803, 40804, 40805, 40806, 40807, 40808, 40809, 40810, 40811, 40812, 40813, 40814, 40815, 40816, 40817, 40818]
def part1 : List ℕ := [40819, 40820, 40821, 40822, 40823, 40824, 40825, 40826, 40827, 40828, 40829, 40830, 40831, 40832, 40833, 40834]
def part2 : List ℕ := [40835, 40836, 40837, 40838, 40839, 40840, 40841, 40842, 40843, 40844, 40845, 40846, 40847, 40848, 40849, 40850]
def part3 : List ℕ := [40851, 40852, 40853, 40854, 40855, 40856, 40857, 40858, 40859, 40860, 40861, 40862, 40863, 40864, 40865, 40866]
def part4 : List ℕ := [40867, 40868, 40869, 40870, 40871, 40872, 40873, 40874, 40875, 40876, 40877, 40878, 40879, 40880, 40881, 40882]
def part5 : List ℕ := [40883, 40884, 40885, 40886, 40887, 40888, 40889, 40890, 40891, 40892, 40893, 40894, 40895, 40896, 40897, 40898]
def part6 : List ℕ := [40899, 40900, 40901, 40902, 40903, 40904, 40905, 40906, 40907, 40908, 40909, 40910, 40911, 40912, 40913, 40914]
def part7 : List ℕ := [40915, 40916, 40917, 40918, 40919, 40920, 40921, 40922, 40923, 40924, 40925, 40926, 40927, 40928, 40929, 40930]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 40803 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 54811) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 54811) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 54811) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 54811) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 54811) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 54811) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 54811) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 54811) = true := by decide +kernel
theorem chunk_checked : (List.range' 40803 128).all (brOkD desc 54811) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 54811) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 54811) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 54811) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 54811) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 54811) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 54811) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 54811) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 54811 40803 40931 := isem_of_all desc 54811 40803 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B19_40803

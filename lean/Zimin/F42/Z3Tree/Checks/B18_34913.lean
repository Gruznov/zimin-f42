import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_34913`: parents 34913 … 35040

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 34913 35041` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_34913
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨43642, by decide⟩),
  (.live ⟨43643, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨43644, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,false,false,true,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨43645, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨43646, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨43647, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨43648, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨43649, by decide⟩, .live ⟨43650, by decide⟩),
  (.live ⟨43651, by decide⟩, .live ⟨43652, by decide⟩),
  (.live ⟨43653, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,true,false,false,true,true,false,false,false]⟩ [true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨43654, by decide⟩),
  (.live ⟨43655, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,false,false,true,false,false,true,true,false,true]),
  (.live ⟨43656, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,false,true,true,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true,false,true]),
  (.live ⟨43657, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨43658, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨43659, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨43660, by decide⟩),
  (.live ⟨43661, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨43662, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨43663, by decide⟩),
  (.live ⟨43664, by decide⟩, .live ⟨43665, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨43666, by decide⟩),
  (.live ⟨43667, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,true,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨43668, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨43669, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨43670, by decide⟩, .live ⟨43671, by decide⟩),
  (.live ⟨43672, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨43673, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨43674, by decide⟩),
  (.live ⟨43675, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨43676, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,false,false,true,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,false,false,true,false,false,false,true,true,false,true]),
  (.live ⟨43677, by decide⟩, .live ⟨43678, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,true,false], .live ⟨43679, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨43680, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,true,false,false,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨43681, by decide⟩, .live ⟨43682, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨43683, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false]⟩ [false,true,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨43684, by decide⟩, .live ⟨43685, by decide⟩),
  (.live ⟨43686, by decide⟩, .live ⟨43687, by decide⟩),
  (.live ⟨43688, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,false,true,false,false,true,false,true]),
  (.live ⟨43689, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,false,true,true,true]),
  (.live ⟨43690, by decide⟩, .live ⟨43691, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨43692, by decide⟩),
  (.live ⟨43693, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,true,false,false,true,true,false,true]),
  (.live ⟨43694, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,true,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true,false,true]),
  (.live ⟨43695, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨43696, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨43697, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨43698, by decide⟩),
  (.live ⟨43699, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨43700, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨43701, by decide⟩),
  (.live ⟨43702, by decide⟩, .live ⟨43703, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨43704, by decide⟩),
  (.live ⟨43705, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨43706, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,false,true]),
  (.live ⟨43707, by decide⟩, .live ⟨43708, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨43709, by decide⟩),
  (.live ⟨43710, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨43711, by decide⟩, .live ⟨43712, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨43713, by decide⟩),
  (.live ⟨43714, by decide⟩, .live ⟨43715, by decide⟩),
  (.live ⟨43716, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨43717, by decide⟩, .live ⟨43718, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨43719, by decide⟩),
  (.live ⟨43720, by decide⟩, .live ⟨43721, by decide⟩),
  (.live ⟨43722, by decide⟩, .live ⟨43723, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨43724, by decide⟩),
  (.live ⟨43725, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,true,false,false,true,false,true]),
  (.live ⟨43726, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,true,true]),
  (.live ⟨43727, by decide⟩, .live ⟨43728, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨43729, by decide⟩),
  (.live ⟨43730, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,true,false,false,true,true,false,true]),
  (.live ⟨43731, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,true,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true,false,true]),
  (.live ⟨43732, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨43733, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨43734, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨43735, by decide⟩),
  (.live ⟨43736, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨43737, by decide⟩),
  (.live ⟨43738, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨43739, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,false,true]),
  (.live ⟨43740, by decide⟩, .live ⟨43741, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨43742, by decide⟩),
  (.live ⟨43743, by decide⟩, .live ⟨43744, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨43745, by decide⟩),
  (.live ⟨43746, by decide⟩, .live ⟨43747, by decide⟩),
  (.live ⟨43748, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false]⟩ [true,false,false,true,true,false,false,false,true,false,false,true]),
  (.live ⟨43749, by decide⟩, .live ⟨43750, by decide⟩),
  (.live ⟨43751, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨43752, by decide⟩),
  (.live ⟨43753, by decide⟩, .live ⟨43754, by decide⟩),
  (.live ⟨43755, by decide⟩, .live ⟨43756, by decide⟩),
  (.live ⟨43757, by decide⟩, .live ⟨43758, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true]⟩ [true,false,false,true,false,true,true,true,false,false,true]),
  (.live ⟨43759, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨43760, by decide⟩, .live ⟨43761, by decide⟩),
  (.live ⟨43762, by decide⟩, .live ⟨43763, by decide⟩),
  (.live ⟨43764, by decide⟩, .live ⟨43765, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨43766, by decide⟩),
  (.live ⟨43767, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨43768, by decide⟩, .live ⟨43769, by decide⟩),
  (.live ⟨43770, by decide⟩, .live ⟨43771, by decide⟩),
  (.live ⟨43772, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,true,false], .live ⟨43773, by decide⟩),
  (.live ⟨43774, by decide⟩, .live ⟨43775, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨43776, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨43777, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 34913) (.missing, .missing)
def part0 : List ℕ := [34913, 34914, 34915, 34916, 34917, 34918, 34919, 34920, 34921, 34922, 34923, 34924, 34925, 34926, 34927, 34928]
def part1 : List ℕ := [34929, 34930, 34931, 34932, 34933, 34934, 34935, 34936, 34937, 34938, 34939, 34940, 34941, 34942, 34943, 34944]
def part2 : List ℕ := [34945, 34946, 34947, 34948, 34949, 34950, 34951, 34952, 34953, 34954, 34955, 34956, 34957, 34958, 34959, 34960]
def part3 : List ℕ := [34961, 34962, 34963, 34964, 34965, 34966, 34967, 34968, 34969, 34970, 34971, 34972, 34973, 34974, 34975, 34976]
def part4 : List ℕ := [34977, 34978, 34979, 34980, 34981, 34982, 34983, 34984, 34985, 34986, 34987, 34988, 34989, 34990, 34991, 34992]
def part5 : List ℕ := [34993, 34994, 34995, 34996, 34997, 34998, 34999, 35000, 35001, 35002, 35003, 35004, 35005, 35006, 35007, 35008]
def part6 : List ℕ := [35009, 35010, 35011, 35012, 35013, 35014, 35015, 35016, 35017, 35018, 35019, 35020, 35021, 35022, 35023, 35024]
def part7 : List ℕ := [35025, 35026, 35027, 35028, 35029, 35030, 35031, 35032, 35033, 35034, 35035, 35036, 35037, 35038, 35039, 35040]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 34913 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 46291) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 46291) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 34913 128).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 46291) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 46291) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 46291) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 34913 35041 := isem_of_all desc 46291 34913 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_34913

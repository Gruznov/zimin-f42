import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B17_21993`: parents 21993 … 22120

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 37411
(`brOkD desc 37411`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 37411 21993 22121` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B17_21993
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨29557, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨29558, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true]⟩ [true,false,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨29559, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,false,true,false,false,true,true,false,false,false], .live ⟨29560, by decide⟩),
  (.live ⟨29561, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨29562, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨29563, by decide⟩, .live ⟨29564, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,true,false,false,true,false,false,false], .live ⟨29565, by decide⟩),
  (.live ⟨29566, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨29567, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨29568, by decide⟩),
  (.live ⟨29569, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨29570, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨29571, by decide⟩, .live ⟨29572, by decide⟩),
  (.live ⟨29573, by decide⟩, .live ⟨29574, by decide⟩),
  (.live ⟨29575, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨29576, by decide⟩, .live ⟨29577, by decide⟩),
  (.live ⟨29578, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨29579, by decide⟩),
  (.live ⟨29580, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨29581, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,true]),
  (.live ⟨29582, by decide⟩, .live ⟨29583, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,true,true,false,false,false], .live ⟨29584, by decide⟩),
  (.live ⟨29585, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨29586, by decide⟩, .live ⟨29587, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨29588, by decide⟩),
  (.live ⟨29589, by decide⟩, .live ⟨29590, by decide⟩),
  (.live ⟨29591, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨29592, by decide⟩),
  (.live ⟨29593, by decide⟩, .live ⟨29594, by decide⟩),
  (.live ⟨29595, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨29596, by decide⟩, .live ⟨29597, by decide⟩),
  (.live ⟨29598, by decide⟩, .live ⟨29599, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨29600, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,false,true,true,false,false,false], .live ⟨29601, by decide⟩),
  (.live ⟨29602, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨29603, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,false,true,false,false,false], .live ⟨29604, by decide⟩),
  (.live ⟨29605, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨29606, by decide⟩, .live ⟨29607, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨29608, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨29609, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,true,false], .live ⟨29610, by decide⟩),
  (.live ⟨29611, by decide⟩, .live ⟨29612, by decide⟩),
  (.live ⟨29613, by decide⟩, .live ⟨29614, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,false,true,true,false,false,true,false], .live ⟨29615, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨29616, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .live ⟨29617, by decide⟩),
  (.live ⟨29618, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨29619, by decide⟩, .live ⟨29620, by decide⟩),
  (.live ⟨29621, by decide⟩, .live ⟨29622, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .live ⟨29623, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,true,true,false,true,false], .live ⟨29624, by decide⟩),
  (.live ⟨29625, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨29626, by decide⟩, .live ⟨29627, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨29628, by decide⟩),
  (.live ⟨29629, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨29630, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨29631, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨29632, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .live ⟨29633, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,false,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,true,true,false,true,false], .live ⟨29634, by decide⟩),
  (.live ⟨29635, by decide⟩, .live ⟨29636, by decide⟩),
  (.live ⟨29637, by decide⟩, .live ⟨29638, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .live ⟨29639, by decide⟩),
  (.live ⟨29640, by decide⟩, .live ⟨29641, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,true,true,true,false,false,true,false], .live ⟨29642, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,false], .live ⟨29643, by decide⟩),
  (.live ⟨29644, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨29645, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,false], .live ⟨29646, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,false,false,true,true,false,true,false], .live ⟨29647, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,false,true,true,false,false,true,false], .live ⟨29648, by decide⟩),
  (.live ⟨29649, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨29650, by decide⟩, .live ⟨29651, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,false], .live ⟨29652, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨29653, by decide⟩),
  (.live ⟨29654, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨29655, by decide⟩, .live ⟨29656, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨29657, by decide⟩),
  (.live ⟨29658, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨29659, by decide⟩),
  (.live ⟨29660, by decide⟩, .live ⟨29661, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true]⟩ [false,true,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,false,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,false,false,true,true,true,true,false,true,false], .live ⟨29662, by decide⟩),
  (.live ⟨29663, by decide⟩, .live ⟨29664, by decide⟩),
  (.live ⟨29665, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨29666, by decide⟩, .live ⟨29667, by decide⟩),
  (.live ⟨29668, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨29669, by decide⟩, .live ⟨29670, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,true,true,true,true,false,false,true,false], .live ⟨29671, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,false,false,false], .live ⟨29672, by decide⟩),
  (.live ⟨29673, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨29674, by decide⟩),
  (.live ⟨29675, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨29676, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨29677, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨29678, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,false,false,true,true,false,true,false], .live ⟨29679, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,false,true,true,false,false,true,false], .live ⟨29680, by decide⟩),
  (.live ⟨29681, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨29682, by decide⟩, .live ⟨29683, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,false], .live ⟨29684, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,true,true,false,true,false], .live ⟨29685, by decide⟩),
  (.live ⟨29686, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨29687, by decide⟩, .live ⟨29688, by decide⟩),
  (.live ⟨29689, by decide⟩, .live ⟨29690, by decide⟩),
  (.live ⟨29691, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨29692, by decide⟩, .live ⟨29693, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,false,false,true,true,true,true,true]⟩ [false,true,false,false,false,true,true,false,false,true,true,true,true,true,false,true,false], .live ⟨29694, by decide⟩),
  (.live ⟨29695, by decide⟩, .live ⟨29696, by decide⟩),
  (.live ⟨29697, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 21993) (.missing, .missing)
def part0 : List ℕ := [21993, 21994, 21995, 21996, 21997, 21998, 21999, 22000, 22001, 22002, 22003, 22004, 22005, 22006, 22007, 22008]
def part1 : List ℕ := [22009, 22010, 22011, 22012, 22013, 22014, 22015, 22016, 22017, 22018, 22019, 22020, 22021, 22022, 22023, 22024]
def part2 : List ℕ := [22025, 22026, 22027, 22028, 22029, 22030, 22031, 22032, 22033, 22034, 22035, 22036, 22037, 22038, 22039, 22040]
def part3 : List ℕ := [22041, 22042, 22043, 22044, 22045, 22046, 22047, 22048, 22049, 22050, 22051, 22052, 22053, 22054, 22055, 22056]
def part4 : List ℕ := [22057, 22058, 22059, 22060, 22061, 22062, 22063, 22064, 22065, 22066, 22067, 22068, 22069, 22070, 22071, 22072]
def part5 : List ℕ := [22073, 22074, 22075, 22076, 22077, 22078, 22079, 22080, 22081, 22082, 22083, 22084, 22085, 22086, 22087, 22088]
def part6 : List ℕ := [22089, 22090, 22091, 22092, 22093, 22094, 22095, 22096, 22097, 22098, 22099, 22100, 22101, 22102, 22103, 22104]
def part7 : List ℕ := [22105, 22106, 22107, 22108, 22109, 22110, 22111, 22112, 22113, 22114, 22115, 22116, 22117, 22118, 22119, 22120]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 21993 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 37411) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 37411) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 37411) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 37411) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 37411) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 37411) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 37411) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 37411) = true := by decide +kernel
theorem chunk_checked : (List.range' 21993 128).all (brOkD desc 37411) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 37411) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 37411) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 37411) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 37411) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 37411) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 37411) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 37411) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 37411 21993 22121 := isem_of_all desc 37411 21993 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B17_21993

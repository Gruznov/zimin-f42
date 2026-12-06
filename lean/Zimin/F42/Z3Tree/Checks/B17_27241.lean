import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B17_27241`: parents 27241 … 27368

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 37411
(`brOkD desc 37411`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 37411 27241 27369` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B17_27241
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨35550, by decide⟩, .live ⟨35551, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false], .live ⟨35552, by decide⟩),
  (.live ⟨35553, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨35554, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨35555, by decide⟩, .live ⟨35556, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,true,false,false,false], .live ⟨35557, by decide⟩),
  (.live ⟨35558, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨35559, by decide⟩, .live ⟨35560, by decide⟩),
  (.live ⟨35561, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨35562, by decide⟩),
  (.live ⟨35563, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨35564, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨35565, by decide⟩, .live ⟨35566, by decide⟩),
  (.live ⟨35567, by decide⟩, .live ⟨35568, by decide⟩),
  (.live ⟨35569, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨35570, by decide⟩, .live ⟨35571, by decide⟩),
  (.live ⟨35572, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨35573, by decide⟩),
  (.live ⟨35574, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨35575, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,true]),
  (.live ⟨35576, by decide⟩, .live ⟨35577, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,false], .live ⟨35578, by decide⟩),
  (.live ⟨35579, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨35580, by decide⟩, .live ⟨35581, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨35582, by decide⟩),
  (.live ⟨35583, by decide⟩, .live ⟨35584, by decide⟩),
  (.live ⟨35585, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨35586, by decide⟩),
  (.live ⟨35587, by decide⟩, .live ⟨35588, by decide⟩),
  (.live ⟨35589, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨35590, by decide⟩, .live ⟨35591, by decide⟩),
  (.live ⟨35592, by decide⟩, .live ⟨35593, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨35594, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,true,true,false,false,false], .live ⟨35595, by decide⟩),
  (.live ⟨35596, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨35597, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,true,false,false,false], .live ⟨35598, by decide⟩),
  (.live ⟨35599, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨35600, by decide⟩, .live ⟨35601, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨35602, by decide⟩),
  (.live ⟨35603, by decide⟩, .live ⟨35604, by decide⟩),
  (.live ⟨35605, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨35606, by decide⟩),
  (.live ⟨35607, by decide⟩, .live ⟨35608, by decide⟩),
  (.live ⟨35609, by decide⟩, .live ⟨35610, by decide⟩),
  (.live ⟨35611, by decide⟩, .live ⟨35612, by decide⟩),
  (.live ⟨35613, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,true,false,false,false], .live ⟨35614, by decide⟩),
  (.live ⟨35615, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨35616, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,true,true,false,false,false], .live ⟨35617, by decide⟩),
  (.live ⟨35618, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.live ⟨35619, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,true,false,false,false], .live ⟨35620, by decide⟩),
  (.live ⟨35621, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨35622, by decide⟩, .live ⟨35623, by decide⟩),
  (.live ⟨35624, by decide⟩, .live ⟨35625, by decide⟩),
  (.live ⟨35626, by decide⟩, .cut ⟨[true], [true], [false,false,true,false]⟩ [true,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨35627, by decide⟩),
  (.live ⟨35628, by decide⟩, .live ⟨35629, by decide⟩),
  (.live ⟨35630, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.live ⟨35631, by decide⟩, .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,false], .live ⟨35632, by decide⟩),
  (.live ⟨35633, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨35634, by decide⟩, .live ⟨35635, by decide⟩),
  (.live ⟨35636, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨35637, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨35638, by decide⟩, .live ⟨35639, by decide⟩),
  (.live ⟨35640, by decide⟩, .live ⟨35641, by decide⟩),
  (.live ⟨35642, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,false,true,false], .live ⟨35643, by decide⟩),
  (.live ⟨35644, by decide⟩, .live ⟨35645, by decide⟩),
  (.live ⟨35646, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨35647, by decide⟩),
  (.live ⟨35648, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨35649, by decide⟩, .live ⟨35650, by decide⟩),
  (.live ⟨35651, by decide⟩, .live ⟨35652, by decide⟩),
  (.live ⟨35653, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,false,true,false], .live ⟨35654, by decide⟩),
  (.live ⟨35655, by decide⟩, .live ⟨35656, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨35657, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,false,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨35658, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨35659, by decide⟩, .live ⟨35660, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,false,true,true,false,true,false], .live ⟨35661, by decide⟩),
  (.live ⟨35662, by decide⟩, .live ⟨35663, by decide⟩),
  (.live ⟨35664, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨35665, by decide⟩),
  (.live ⟨35666, by decide⟩, .live ⟨35667, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,false,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨35668, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨35669, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨35670, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨35671, by decide⟩),
  (.live ⟨35672, by decide⟩, .live ⟨35673, by decide⟩),
  (.live ⟨35674, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨35675, by decide⟩, .live ⟨35676, by decide⟩),
  (.live ⟨35677, by decide⟩, .live ⟨35678, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,true,false], .live ⟨35679, by decide⟩),
  (.live ⟨35680, by decide⟩, .live ⟨35681, by decide⟩),
  (.live ⟨35682, by decide⟩, .live ⟨35683, by decide⟩),
  (.live ⟨35684, by decide⟩, .live ⟨35685, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,false,true,false], .live ⟨35686, by decide⟩),
  (.live ⟨35687, by decide⟩, .live ⟨35688, by decide⟩),
  (.live ⟨35689, by decide⟩, .live ⟨35690, by decide⟩),
  (.live ⟨35691, by decide⟩, .live ⟨35692, by decide⟩),
  (.live ⟨35693, by decide⟩, .live ⟨35694, by decide⟩),
  (.live ⟨35695, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true]⟩ [false,true,false,false,false,true,true,true,true,false,true,false], .live ⟨35696, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 27241) (.missing, .missing)
def part0 : List ℕ := [27241, 27242, 27243, 27244, 27245, 27246, 27247, 27248, 27249, 27250, 27251, 27252, 27253, 27254, 27255, 27256]
def part1 : List ℕ := [27257, 27258, 27259, 27260, 27261, 27262, 27263, 27264, 27265, 27266, 27267, 27268, 27269, 27270, 27271, 27272]
def part2 : List ℕ := [27273, 27274, 27275, 27276, 27277, 27278, 27279, 27280, 27281, 27282, 27283, 27284, 27285, 27286, 27287, 27288]
def part3 : List ℕ := [27289, 27290, 27291, 27292, 27293, 27294, 27295, 27296, 27297, 27298, 27299, 27300, 27301, 27302, 27303, 27304]
def part4 : List ℕ := [27305, 27306, 27307, 27308, 27309, 27310, 27311, 27312, 27313, 27314, 27315, 27316, 27317, 27318, 27319, 27320]
def part5 : List ℕ := [27321, 27322, 27323, 27324, 27325, 27326, 27327, 27328, 27329, 27330, 27331, 27332, 27333, 27334, 27335, 27336]
def part6 : List ℕ := [27337, 27338, 27339, 27340, 27341, 27342, 27343, 27344, 27345, 27346, 27347, 27348, 27349, 27350, 27351, 27352]
def part7 : List ℕ := [27353, 27354, 27355, 27356, 27357, 27358, 27359, 27360, 27361, 27362, 27363, 27364, 27365, 27366, 27367, 27368]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 27241 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 37411) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 37411) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 37411) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 37411) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 37411) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 37411) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 37411) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 37411) = true := by decide +kernel
theorem chunk_checked : (List.range' 27241 128).all (brOkD desc 37411) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 37411) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 37411) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 37411) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 37411) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 37411) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 37411) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 37411) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 37411 27241 27369 := isem_of_all desc 37411 27241 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B17_27241

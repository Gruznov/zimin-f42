import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B17_23785`: parents 23785 … 23912

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 37411
(`brOkD desc 37411`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 37411 23785 23913` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B17_23785
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨31665, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨31666, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨31667, by decide⟩),
  (.live ⟨31668, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨31669, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨31670, by decide⟩, .live ⟨31671, by decide⟩),
  (.live ⟨31672, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨31673, by decide⟩, .live ⟨31674, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨31675, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨31676, by decide⟩, .live ⟨31677, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨31678, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨31679, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨31680, by decide⟩, .live ⟨31681, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨31682, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨31683, by decide⟩),
  (.live ⟨31684, by decide⟩, .live ⟨31685, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,false,false,false,true,false], .live ⟨31686, by decide⟩),
  (.live ⟨31687, by decide⟩, .live ⟨31688, by decide⟩),
  (.live ⟨31689, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨31690, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨31691, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨31692, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨31693, by decide⟩),
  (.live ⟨31694, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨31695, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨31696, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨31697, by decide⟩),
  (.live ⟨31698, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨31699, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨31700, by decide⟩, .live ⟨31701, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨31702, by decide⟩),
  (.live ⟨31703, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨31704, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨31705, by decide⟩, .live ⟨31706, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨31707, by decide⟩),
  (.live ⟨31708, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨31709, by decide⟩, .live ⟨31710, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,true,true,true,false,false,true,false], .live ⟨31711, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨31712, by decide⟩),
  (.live ⟨31713, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨31714, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,true,true,true,true,false,false,true,false], .live ⟨31715, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨31716, by decide⟩),
  (.live ⟨31717, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨31718, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨31719, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨31720, by decide⟩),
  (.live ⟨31721, by decide⟩, .live ⟨31722, by decide⟩),
  (.live ⟨31723, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨31724, by decide⟩, .live ⟨31725, by decide⟩),
  (.live ⟨31726, by decide⟩, .live ⟨31727, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,false,false,false,false,true,false], .live ⟨31728, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨31729, by decide⟩, .live ⟨31730, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨31731, by decide⟩),
  (.live ⟨31732, by decide⟩, .live ⟨31733, by decide⟩),
  (.live ⟨31734, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨31735, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨31736, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,false,false,true,true,false,false,true,false], .live ⟨31737, by decide⟩),
  (.live ⟨31738, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨31739, by decide⟩, .live ⟨31740, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨31741, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨31742, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨31743, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨31744, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨31745, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,false,true,true,false,false,true,false], .live ⟨31746, by decide⟩),
  (.live ⟨31747, by decide⟩, .live ⟨31748, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,false,true,false], .live ⟨31749, by decide⟩),
  (.live ⟨31750, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨31751, by decide⟩),
  (.live ⟨31752, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨31753, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨31754, by decide⟩),
  (.live ⟨31755, by decide⟩, .live ⟨31756, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨31757, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨31758, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨31759, by decide⟩),
  (.live ⟨31760, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨31761, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨31762, by decide⟩, .live ⟨31763, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,false,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨31764, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨31765, by decide⟩),
  (.live ⟨31766, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨31767, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨31768, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨31769, by decide⟩),
  (.live ⟨31770, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨31771, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨31772, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨31773, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨31774, by decide⟩),
  (.live ⟨31775, by decide⟩, .live ⟨31776, by decide⟩),
  (.live ⟨31777, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨31778, by decide⟩, .live ⟨31779, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨31780, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨31781, by decide⟩, .live ⟨31782, by decide⟩),
  (.live ⟨31783, by decide⟩, .live ⟨31784, by decide⟩),
  (.live ⟨31785, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨31786, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨31787, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨31788, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨31789, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨31790, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨31791, by decide⟩, .live ⟨31792, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨31793, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨31794, by decide⟩, .live ⟨31795, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨31796, by decide⟩),
  (.live ⟨31797, by decide⟩, .live ⟨31798, by decide⟩),
  (.live ⟨31799, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨31800, by decide⟩, .live ⟨31801, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨31802, by decide⟩),
  (.live ⟨31803, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨31804, by decide⟩, .live ⟨31805, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 23785) (.missing, .missing)
def part0 : List ℕ := [23785, 23786, 23787, 23788, 23789, 23790, 23791, 23792, 23793, 23794, 23795, 23796, 23797, 23798, 23799, 23800]
def part1 : List ℕ := [23801, 23802, 23803, 23804, 23805, 23806, 23807, 23808, 23809, 23810, 23811, 23812, 23813, 23814, 23815, 23816]
def part2 : List ℕ := [23817, 23818, 23819, 23820, 23821, 23822, 23823, 23824, 23825, 23826, 23827, 23828, 23829, 23830, 23831, 23832]
def part3 : List ℕ := [23833, 23834, 23835, 23836, 23837, 23838, 23839, 23840, 23841, 23842, 23843, 23844, 23845, 23846, 23847, 23848]
def part4 : List ℕ := [23849, 23850, 23851, 23852, 23853, 23854, 23855, 23856, 23857, 23858, 23859, 23860, 23861, 23862, 23863, 23864]
def part5 : List ℕ := [23865, 23866, 23867, 23868, 23869, 23870, 23871, 23872, 23873, 23874, 23875, 23876, 23877, 23878, 23879, 23880]
def part6 : List ℕ := [23881, 23882, 23883, 23884, 23885, 23886, 23887, 23888, 23889, 23890, 23891, 23892, 23893, 23894, 23895, 23896]
def part7 : List ℕ := [23897, 23898, 23899, 23900, 23901, 23902, 23903, 23904, 23905, 23906, 23907, 23908, 23909, 23910, 23911, 23912]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 23785 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 37411) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 37411) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 37411) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 37411) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 37411) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 37411) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 37411) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 37411) = true := by decide +kernel
theorem chunk_checked : (List.range' 23785 128).all (brOkD desc 37411) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 37411) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 37411) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 37411) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 37411) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 37411) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 37411) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 37411) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 37411 23785 23913 := isem_of_all desc 37411 23785 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B17_23785

import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B17_27369`: parents 27369 … 27496

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 37411
(`brOkD desc 37411`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 37411 27369 27497` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B17_27369
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨35697, by decide⟩, .live ⟨35698, by decide⟩),
  (.live ⟨35699, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨35700, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,false], .live ⟨35701, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨35702, by decide⟩),
  (.live ⟨35703, by decide⟩, .live ⟨35704, by decide⟩),
  (.live ⟨35705, by decide⟩, .live ⟨35706, by decide⟩),
  (.live ⟨35707, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨35708, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨35709, by decide⟩, .live ⟨35710, by decide⟩),
  (.live ⟨35711, by decide⟩, .live ⟨35712, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,true,false], .live ⟨35713, by decide⟩),
  (.live ⟨35714, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨35715, by decide⟩, .live ⟨35716, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,true,false], .live ⟨35717, by decide⟩),
  (.live ⟨35718, by decide⟩, .live ⟨35719, by decide⟩),
  (.live ⟨35720, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨35721, by decide⟩),
  (.live ⟨35722, by decide⟩, .live ⟨35723, by decide⟩),
  (.live ⟨35724, by decide⟩, .live ⟨35725, by decide⟩),
  (.live ⟨35726, by decide⟩, .live ⟨35727, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,true,true,true,false,true,false], .live ⟨35728, by decide⟩),
  (.live ⟨35729, by decide⟩, .live ⟨35730, by decide⟩),
  (.live ⟨35731, by decide⟩, .live ⟨35732, by decide⟩),
  (.live ⟨35733, by decide⟩, .live ⟨35734, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,false,false,false,true,false], .live ⟨35735, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨35736, by decide⟩),
  (.live ⟨35737, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨35738, by decide⟩, .live ⟨35739, by decide⟩),
  (.live ⟨35740, by decide⟩, .live ⟨35741, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,false,false,false,true,false], .live ⟨35742, by decide⟩),
  (.live ⟨35743, by decide⟩, .live ⟨35744, by decide⟩),
  (.live ⟨35745, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨35746, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨35747, by decide⟩),
  (.live ⟨35748, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨35749, by decide⟩, .live ⟨35750, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,false,false,false,true,true,false,true,false], .live ⟨35751, by decide⟩),
  (.live ⟨35752, by decide⟩, .live ⟨35753, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,true,false,true,true,false,false,false,true,false], .live ⟨35754, by decide⟩),
  (.live ⟨35755, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨35756, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨35757, by decide⟩),
  (.live ⟨35758, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨35759, by decide⟩, .live ⟨35760, by decide⟩),
  (.live ⟨35761, by decide⟩, .live ⟨35762, by decide⟩),
  (.live ⟨35763, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨35764, by decide⟩, .live ⟨35765, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨35766, by decide⟩),
  (.live ⟨35767, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨35768, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,true,true,false,true,false], .live ⟨35769, by decide⟩),
  (.live ⟨35770, by decide⟩, .live ⟨35771, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨35772, by decide⟩),
  (.live ⟨35773, by decide⟩, .live ⟨35774, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,false,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨35775, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨35776, by decide⟩, .live ⟨35777, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨35778, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨35779, by decide⟩, .live ⟨35780, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨35781, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨35782, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨35783, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨35784, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨35785, by decide⟩),
  (.live ⟨35786, by decide⟩, .live ⟨35787, by decide⟩),
  (.live ⟨35788, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨35789, by decide⟩, .live ⟨35790, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨35791, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,true,false], .live ⟨35792, by decide⟩),
  (.live ⟨35793, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨35794, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨35795, by decide⟩, .live ⟨35796, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,true,false], .live ⟨35797, by decide⟩),
  (.live ⟨35798, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨35799, by decide⟩, .live ⟨35800, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,true,false], .live ⟨35801, by decide⟩),
  (.live ⟨35802, by decide⟩, .live ⟨35803, by decide⟩),
  (.live ⟨35804, by decide⟩, .live ⟨35805, by decide⟩),
  (.live ⟨35806, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨35807, by decide⟩, .live ⟨35808, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨35809, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨35810, by decide⟩, .live ⟨35811, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨35812, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨35813, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨35814, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨35815, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨35816, by decide⟩),
  (.live ⟨35817, by decide⟩, .live ⟨35818, by decide⟩),
  (.live ⟨35819, by decide⟩, .live ⟨35820, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,false,false,false,false,true,false], .live ⟨35821, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨35822, by decide⟩, .live ⟨35823, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,false,false,false,true,false], .live ⟨35824, by decide⟩),
  (.live ⟨35825, by decide⟩, .live ⟨35826, by decide⟩),
  (.live ⟨35827, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨35828, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨35829, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,false,false,false,false,true]⟩ [true,false,false,true,false,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨35830, by decide⟩),
  (.live ⟨35831, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨35832, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true,false,false,false,true]⟩ [true,false,false,true,false,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨35833, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨35834, by decide⟩),
  (.live ⟨35835, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨35836, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨35837, by decide⟩, .live ⟨35838, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨35839, by decide⟩),
  (.live ⟨35840, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨35841, by decide⟩),
  (.live ⟨35842, by decide⟩, .live ⟨35843, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨35844, by decide⟩, .live ⟨35845, by decide⟩),
  (.live ⟨35846, by decide⟩, .live ⟨35847, by decide⟩),
  (.live ⟨35848, by decide⟩, .live ⟨35849, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,false,true,false,true,false,true,true,false], .live ⟨35850, by decide⟩),
  (.live ⟨35851, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨35852, by decide⟩, .live ⟨35853, by decide⟩),
  (.live ⟨35854, by decide⟩, .live ⟨35855, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 27369) (.missing, .missing)
def part0 : List ℕ := [27369, 27370, 27371, 27372, 27373, 27374, 27375, 27376, 27377, 27378, 27379, 27380, 27381, 27382, 27383, 27384]
def part1 : List ℕ := [27385, 27386, 27387, 27388, 27389, 27390, 27391, 27392, 27393, 27394, 27395, 27396, 27397, 27398, 27399, 27400]
def part2 : List ℕ := [27401, 27402, 27403, 27404, 27405, 27406, 27407, 27408, 27409, 27410, 27411, 27412, 27413, 27414, 27415, 27416]
def part3 : List ℕ := [27417, 27418, 27419, 27420, 27421, 27422, 27423, 27424, 27425, 27426, 27427, 27428, 27429, 27430, 27431, 27432]
def part4 : List ℕ := [27433, 27434, 27435, 27436, 27437, 27438, 27439, 27440, 27441, 27442, 27443, 27444, 27445, 27446, 27447, 27448]
def part5 : List ℕ := [27449, 27450, 27451, 27452, 27453, 27454, 27455, 27456, 27457, 27458, 27459, 27460, 27461, 27462, 27463, 27464]
def part6 : List ℕ := [27465, 27466, 27467, 27468, 27469, 27470, 27471, 27472, 27473, 27474, 27475, 27476, 27477, 27478, 27479, 27480]
def part7 : List ℕ := [27481, 27482, 27483, 27484, 27485, 27486, 27487, 27488, 27489, 27490, 27491, 27492, 27493, 27494, 27495, 27496]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 27369 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 37411) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 37411) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 37411) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 37411) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 37411) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 37411) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 37411) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 37411) = true := by decide +kernel
theorem chunk_checked : (List.range' 27369 128).all (brOkD desc 37411) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 37411) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 37411) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 37411) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 37411) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 37411) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 37411) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 37411) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 37411 27369 27497 := isem_of_all desc 37411 27369 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B17_27369

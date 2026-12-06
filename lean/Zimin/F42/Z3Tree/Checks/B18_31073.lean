import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_31073`: parents 31073 … 31200

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 31073 31201` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_31073
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨39689, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨39690, by decide⟩, .live ⟨39691, by decide⟩),
  (.live ⟨39692, by decide⟩, .live ⟨39693, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨39694, by decide⟩),
  (.live ⟨39695, by decide⟩, .live ⟨39696, by decide⟩),
  (.live ⟨39697, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .live ⟨39698, by decide⟩),
  (.live ⟨39699, by decide⟩, .live ⟨39700, by decide⟩),
  (.live ⟨39701, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨39702, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨39703, by decide⟩, .live ⟨39704, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,false,true,false], .live ⟨39705, by decide⟩),
  (.live ⟨39706, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨39707, by decide⟩, .live ⟨39708, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨39709, by decide⟩),
  (.live ⟨39710, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨39711, by decide⟩, .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨39712, by decide⟩),
  (.live ⟨39713, by decide⟩, .live ⟨39714, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨39715, by decide⟩),
  (.live ⟨39716, by decide⟩, .live ⟨39717, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨39718, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨39719, by decide⟩),
  (.live ⟨39720, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨39721, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨39722, by decide⟩, .live ⟨39723, by decide⟩),
  (.live ⟨39724, by decide⟩, .live ⟨39725, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,true,false], .live ⟨39726, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨39727, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨39728, by decide⟩, .live ⟨39729, by decide⟩),
  (.live ⟨39730, by decide⟩, .live ⟨39731, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨39732, by decide⟩, .live ⟨39733, by decide⟩),
  (.live ⟨39734, by decide⟩, .live ⟨39735, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true]⟩ [false,true,true,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,false,true,true,true]),
  (.live ⟨39736, by decide⟩, .live ⟨39737, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨39738, by decide⟩),
  (.live ⟨39739, by decide⟩, .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨39740, by decide⟩),
  (.live ⟨39741, by decide⟩, .live ⟨39742, by decide⟩),
  (.live ⟨39743, by decide⟩, .live ⟨39744, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨39745, by decide⟩, .live ⟨39746, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨39747, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false]⟩ [false,true,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨39748, by decide⟩, .live ⟨39749, by decide⟩),
  (.live ⟨39750, by decide⟩, .live ⟨39751, by decide⟩),
  (.live ⟨39752, by decide⟩, .live ⟨39753, by decide⟩),
  (.live ⟨39754, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,false]⟩ [true,false,false,true,true,false,true,true,false,true,false,false,true]),
  (.live ⟨39755, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨39756, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,false,true,false], .live ⟨39757, by decide⟩),
  (.live ⟨39758, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨39759, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨39760, by decide⟩),
  (.live ⟨39761, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨39762, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,true]⟩ [true,false,true,false,false,true,false,false,false,true,true,false,true]),
  (.live ⟨39763, by decide⟩, .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.live ⟨39764, by decide⟩, .live ⟨39765, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,true,false], .live ⟨39766, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨39767, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨39768, by decide⟩),
  (.live ⟨39769, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨39770, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨39771, by decide⟩),
  (.live ⟨39772, by decide⟩, .live ⟨39773, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨39774, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨39775, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,false], .live ⟨39776, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨39777, by decide⟩, .live ⟨39778, by decide⟩),
  (.live ⟨39779, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨39780, by decide⟩),
  (.live ⟨39781, by decide⟩, .live ⟨39782, by decide⟩),
  (.live ⟨39783, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,false]⟩ [false,true,true,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,false,false,true,true,true]),
  (.live ⟨39784, by decide⟩, .live ⟨39785, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨39786, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false]⟩ [false,true,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨39787, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨39788, by decide⟩, .live ⟨39789, by decide⟩),
  (.live ⟨39790, by decide⟩, .live ⟨39791, by decide⟩),
  (.live ⟨39792, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨39793, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨39794, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨39795, by decide⟩, .live ⟨39796, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨39797, by decide⟩),
  (.live ⟨39798, by decide⟩, .live ⟨39799, by decide⟩),
  (.live ⟨39800, by decide⟩, .live ⟨39801, by decide⟩),
  (.live ⟨39802, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨39803, by decide⟩, .live ⟨39804, by decide⟩),
  (.live ⟨39805, by decide⟩, .live ⟨39806, by decide⟩),
  (.live ⟨39807, by decide⟩, .live ⟨39808, by decide⟩),
  (.live ⟨39809, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨39810, by decide⟩),
  (.live ⟨39811, by decide⟩, .live ⟨39812, by decide⟩),
  (.live ⟨39813, by decide⟩, .live ⟨39814, by decide⟩),
  (.live ⟨39815, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨39816, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨39817, by decide⟩),
  (.live ⟨39818, by decide⟩, .live ⟨39819, by decide⟩),
  (.live ⟨39820, by decide⟩, .live ⟨39821, by decide⟩),
  (.live ⟨39822, by decide⟩, .live ⟨39823, by decide⟩),
  (.live ⟨39824, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨39825, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨39826, by decide⟩),
  (.live ⟨39827, by decide⟩, .live ⟨39828, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨39829, by decide⟩),
  (.live ⟨39830, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .live ⟨39831, by decide⟩),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨39832, by decide⟩),
  (.live ⟨39833, by decide⟩, .live ⟨39834, by decide⟩),
  (.live ⟨39835, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .live ⟨39836, by decide⟩),
  (.live ⟨39837, by decide⟩, .live ⟨39838, by decide⟩),
  (.live ⟨39839, by decide⟩, .live ⟨39840, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨39841, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 31073) (.missing, .missing)
def part0 : List ℕ := [31073, 31074, 31075, 31076, 31077, 31078, 31079, 31080, 31081, 31082, 31083, 31084, 31085, 31086, 31087, 31088]
def part1 : List ℕ := [31089, 31090, 31091, 31092, 31093, 31094, 31095, 31096, 31097, 31098, 31099, 31100, 31101, 31102, 31103, 31104]
def part2 : List ℕ := [31105, 31106, 31107, 31108, 31109, 31110, 31111, 31112, 31113, 31114, 31115, 31116, 31117, 31118, 31119, 31120]
def part3 : List ℕ := [31121, 31122, 31123, 31124, 31125, 31126, 31127, 31128, 31129, 31130, 31131, 31132, 31133, 31134, 31135, 31136]
def part4 : List ℕ := [31137, 31138, 31139, 31140, 31141, 31142, 31143, 31144, 31145, 31146, 31147, 31148, 31149, 31150, 31151, 31152]
def part5 : List ℕ := [31153, 31154, 31155, 31156, 31157, 31158, 31159, 31160, 31161, 31162, 31163, 31164, 31165, 31166, 31167, 31168]
def part6 : List ℕ := [31169, 31170, 31171, 31172, 31173, 31174, 31175, 31176, 31177, 31178, 31179, 31180, 31181, 31182, 31183, 31184]
def part7 : List ℕ := [31185, 31186, 31187, 31188, 31189, 31190, 31191, 31192, 31193, 31194, 31195, 31196, 31197, 31198, 31199, 31200]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 31073 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 46291) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 46291) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 31073 128).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 46291) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 46291) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 46291) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 31073 31201 := isem_of_all desc 46291 31073 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_31073

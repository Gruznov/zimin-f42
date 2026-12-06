import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B14_07727`: parents 7727 … 7854

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 15115
(`brOkD desc 15115`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 15115 7727 7855` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B14_07727
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,false], .live ⟨11663, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨11664, by decide⟩),
  (.live ⟨11665, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨11666, by decide⟩, .live ⟨11667, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨11668, by decide⟩),
  (.live ⟨11669, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨11670, by decide⟩, .live ⟨11671, by decide⟩),
  (.live ⟨11672, by decide⟩, .live ⟨11673, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,true,false], .live ⟨11674, by decide⟩),
  (.live ⟨11675, by decide⟩, .live ⟨11676, by decide⟩),
  (.live ⟨11677, by decide⟩, .live ⟨11678, by decide⟩),
  (.live ⟨11679, by decide⟩, .live ⟨11680, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,false,true,false], .live ⟨11681, by decide⟩),
  (.live ⟨11682, by decide⟩, .live ⟨11683, by decide⟩),
  (.live ⟨11684, by decide⟩, .live ⟨11685, by decide⟩),
  (.live ⟨11686, by decide⟩, .live ⟨11687, by decide⟩),
  (.live ⟨11688, by decide⟩, .live ⟨11689, by decide⟩),
  (.live ⟨11690, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true]⟩ [false,true,false,false,false,true,true,true,true,false,true,false], .live ⟨11691, by decide⟩),
  (.live ⟨11692, by decide⟩, .live ⟨11693, by decide⟩),
  (.live ⟨11694, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨11695, by decide⟩, .live ⟨11696, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,true,false], .live ⟨11697, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨11698, by decide⟩),
  (.live ⟨11699, by decide⟩, .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨11700, by decide⟩),
  (.live ⟨11701, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨11702, by decide⟩, .live ⟨11703, by decide⟩),
  (.live ⟨11704, by decide⟩, .live ⟨11705, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,true,false], .live ⟨11706, by decide⟩),
  (.live ⟨11707, by decide⟩, .live ⟨11708, by decide⟩),
  (.live ⟨11709, by decide⟩, .live ⟨11710, by decide⟩),
  (.live ⟨11711, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨11712, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,true,false], .live ⟨11713, by decide⟩),
  (.live ⟨11714, by decide⟩, .live ⟨11715, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨11716, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,false], .live ⟨11717, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨11718, by decide⟩),
  (.live ⟨11719, by decide⟩, .live ⟨11720, by decide⟩),
  (.live ⟨11721, by decide⟩, .live ⟨11722, by decide⟩),
  (.live ⟨11723, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨11724, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨11725, by decide⟩, .live ⟨11726, by decide⟩),
  (.live ⟨11727, by decide⟩, .live ⟨11728, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,true,false], .live ⟨11729, by decide⟩),
  (.live ⟨11730, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨11731, by decide⟩, .live ⟨11732, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,true,false], .live ⟨11733, by decide⟩),
  (.live ⟨11734, by decide⟩, .live ⟨11735, by decide⟩),
  (.live ⟨11736, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨11737, by decide⟩),
  (.live ⟨11738, by decide⟩, .live ⟨11739, by decide⟩),
  (.live ⟨11740, by decide⟩, .live ⟨11741, by decide⟩),
  (.live ⟨11742, by decide⟩, .live ⟨11743, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,true,true,true,false,true,false], .live ⟨11744, by decide⟩),
  (.live ⟨11745, by decide⟩, .live ⟨11746, by decide⟩),
  (.live ⟨11747, by decide⟩, .live ⟨11748, by decide⟩),
  (.live ⟨11749, by decide⟩, .live ⟨11750, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,true,false], .live ⟨11751, by decide⟩),
  (.live ⟨11752, by decide⟩, .live ⟨11753, by decide⟩),
  (.live ⟨11754, by decide⟩, .live ⟨11755, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true]⟩ [false,true,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨11756, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,false,true,false], .live ⟨11757, by decide⟩),
  (.live ⟨11758, by decide⟩, .live ⟨11759, by decide⟩),
  (.live ⟨11760, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨11761, by decide⟩, .live ⟨11762, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,false,false,false,true,false], .live ⟨11763, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨11764, by decide⟩),
  (.live ⟨11765, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨11766, by decide⟩, .live ⟨11767, by decide⟩),
  (.live ⟨11768, by decide⟩, .live ⟨11769, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,false,false,false,true,false], .live ⟨11770, by decide⟩),
  (.live ⟨11771, by decide⟩, .live ⟨11772, by decide⟩),
  (.live ⟨11773, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨11774, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨11775, by decide⟩),
  (.live ⟨11776, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨11777, by decide⟩, .live ⟨11778, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,false,false,false,true,true,false,true,false], .live ⟨11779, by decide⟩),
  (.live ⟨11780, by decide⟩, .live ⟨11781, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,true,false,true,true,false,false,false,true,false], .live ⟨11782, by decide⟩),
  (.live ⟨11783, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨11784, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨11785, by decide⟩),
  (.live ⟨11786, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨11787, by decide⟩, .live ⟨11788, by decide⟩),
  (.live ⟨11789, by decide⟩, .live ⟨11790, by decide⟩),
  (.live ⟨11791, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨11792, by decide⟩, .live ⟨11793, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨11794, by decide⟩),
  (.live ⟨11795, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨11796, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,true,true,false,true,false], .live ⟨11797, by decide⟩),
  (.live ⟨11798, by decide⟩, .live ⟨11799, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨11800, by decide⟩),
  (.live ⟨11801, by decide⟩, .live ⟨11802, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨11803, by decide⟩),
  (.live ⟨11804, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨11805, by decide⟩, .live ⟨11806, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,false], .live ⟨11807, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨11808, by decide⟩),
  (.live ⟨11809, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨11810, by decide⟩, .live ⟨11811, by decide⟩),
  (.live ⟨11812, by decide⟩, .live ⟨11813, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,false,false,true,false], .live ⟨11814, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨11815, by decide⟩),
  (.live ⟨11816, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨11817, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨11818, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨11819, by decide⟩, .live ⟨11820, by decide⟩),
  (.live ⟨11821, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,false,false,true,false], .live ⟨11822, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨11823, by decide⟩),
  (.live ⟨11824, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨11825, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨11826, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨11827, by decide⟩),
  (.live ⟨11828, by decide⟩, .live ⟨11829, by decide⟩),
  (.live ⟨11830, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨11831, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨11832, by decide⟩, .live ⟨11833, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 7727 < data.size then data[k - 7727]'h else (.missing, .missing)
def part0 : List ℕ := [7727, 7728, 7729, 7730, 7731, 7732, 7733, 7734, 7735, 7736, 7737, 7738, 7739, 7740, 7741, 7742]
def part1 : List ℕ := [7743, 7744, 7745, 7746, 7747, 7748, 7749, 7750, 7751, 7752, 7753, 7754, 7755, 7756, 7757, 7758]
def part2 : List ℕ := [7759, 7760, 7761, 7762, 7763, 7764, 7765, 7766, 7767, 7768, 7769, 7770, 7771, 7772, 7773, 7774]
def part3 : List ℕ := [7775, 7776, 7777, 7778, 7779, 7780, 7781, 7782, 7783, 7784, 7785, 7786, 7787, 7788, 7789, 7790]
def part4 : List ℕ := [7791, 7792, 7793, 7794, 7795, 7796, 7797, 7798, 7799, 7800, 7801, 7802, 7803, 7804, 7805, 7806]
def part5 : List ℕ := [7807, 7808, 7809, 7810, 7811, 7812, 7813, 7814, 7815, 7816, 7817, 7818, 7819, 7820, 7821, 7822]
def part6 : List ℕ := [7823, 7824, 7825, 7826, 7827, 7828, 7829, 7830, 7831, 7832, 7833, 7834, 7835, 7836, 7837, 7838]
def part7 : List ℕ := [7839, 7840, 7841, 7842, 7843, 7844, 7845, 7846, 7847, 7848, 7849, 7850, 7851, 7852, 7853, 7854]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 7727 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 15115) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 15115) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 15115) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 15115) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 15115) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 15115) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 15115) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 15115) = true := by decide +kernel
theorem chunk_checked : (List.range' 7727 128).all (brOkD desc 15115) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 15115) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 15115) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 15115) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 15115) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 15115) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 15115) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 15115) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 15115 7727 7855 := isem_of_all desc 15115 7727 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B14_07727

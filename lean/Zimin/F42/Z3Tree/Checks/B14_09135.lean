import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B14_09135`: parents 9135 … 9262

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 15115
(`brOkD desc 15115`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 15115 9135 9263` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B14_09135
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨13574, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨13575, by decide⟩, .live ⟨13576, by decide⟩),
  (.live ⟨13577, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨13578, by decide⟩, .live ⟨13579, by decide⟩),
  (.live ⟨13580, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,false,false,true,true,false], .live ⟨13581, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨13582, by decide⟩),
  (.live ⟨13583, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨13584, by decide⟩, .live ⟨13585, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨13586, by decide⟩),
  (.live ⟨13587, by decide⟩, .live ⟨13588, by decide⟩),
  (.live ⟨13589, by decide⟩, .live ⟨13590, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨13591, by decide⟩),
  (.live ⟨13592, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨13593, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨13594, by decide⟩),
  (.live ⟨13595, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨13596, by decide⟩, .live ⟨13597, by decide⟩),
  (.live ⟨13598, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨13599, by decide⟩, .live ⟨13600, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨13601, by decide⟩),
  (.live ⟨13602, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨13603, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,true,true,false], .live ⟨13604, by decide⟩),
  (.live ⟨13605, by decide⟩, .live ⟨13606, by decide⟩),
  (.live ⟨13607, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨13608, by decide⟩, .live ⟨13609, by decide⟩),
  (.live ⟨13610, by decide⟩, .live ⟨13611, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨13612, by decide⟩),
  (.live ⟨13613, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨13614, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨13615, by decide⟩, .live ⟨13616, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨13617, by decide⟩),
  (.live ⟨13618, by decide⟩, .live ⟨13619, by decide⟩),
  (.live ⟨13620, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨13621, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false]⟩ [true,false,false,true,true,false,false,false,true,false,false,true]),
  (.live ⟨13622, by decide⟩, .live ⟨13623, by decide⟩),
  (.live ⟨13624, by decide⟩, .live ⟨13625, by decide⟩),
  (.live ⟨13626, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨13627, by decide⟩, .live ⟨13628, by decide⟩),
  (.live ⟨13629, by decide⟩, .live ⟨13630, by decide⟩),
  (.live ⟨13631, by decide⟩, .live ⟨13632, by decide⟩),
  (.live ⟨13633, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨13634, by decide⟩, .live ⟨13635, by decide⟩),
  (.live ⟨13636, by decide⟩, .live ⟨13637, by decide⟩),
  (.live ⟨13638, by decide⟩, .live ⟨13639, by decide⟩),
  (.live ⟨13640, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,false], .live ⟨13641, by decide⟩),
  (.live ⟨13642, by decide⟩, .live ⟨13643, by decide⟩),
  (.live ⟨13644, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨13645, by decide⟩, .live ⟨13646, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨13647, by decide⟩),
  (.live ⟨13648, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨13649, by decide⟩, .live ⟨13650, by decide⟩),
  (.live ⟨13651, by decide⟩, .live ⟨13652, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨13653, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,false,true,true,false], .live ⟨13654, by decide⟩),
  (.live ⟨13655, by decide⟩, .live ⟨13656, by decide⟩),
  (.live ⟨13657, by decide⟩, .live ⟨13658, by decide⟩),
  (.live ⟨13659, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨13660, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨13661, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨13662, by decide⟩, .live ⟨13663, by decide⟩),
  (.live ⟨13664, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨13665, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨13666, by decide⟩),
  (.live ⟨13667, by decide⟩, .live ⟨13668, by decide⟩),
  (.live ⟨13669, by decide⟩, .live ⟨13670, by decide⟩),
  (.live ⟨13671, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨13672, by decide⟩, .live ⟨13673, by decide⟩),
  (.live ⟨13674, by decide⟩, .live ⟨13675, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨13676, by decide⟩),
  (.live ⟨13677, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .live ⟨13678, by decide⟩),
  (.live ⟨13679, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨13680, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨13681, by decide⟩, .live ⟨13682, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨13683, by decide⟩),
  (.live ⟨13684, by decide⟩, .live ⟨13685, by decide⟩),
  (.live ⟨13686, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false]⟩ [true,false,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨13687, by decide⟩),
  (.live ⟨13688, by decide⟩, .live ⟨13689, by decide⟩),
  (.live ⟨13690, by decide⟩, .live ⟨13691, by decide⟩),
  (.live ⟨13692, by decide⟩, .live ⟨13693, by decide⟩),
  (.live ⟨13694, by decide⟩, .live ⟨13695, by decide⟩),
  (.live ⟨13696, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨13697, by decide⟩, .live ⟨13698, by decide⟩),
  (.live ⟨13699, by decide⟩, .live ⟨13700, by decide⟩),
  (.live ⟨13701, by decide⟩, .live ⟨13702, by decide⟩),
  (.live ⟨13703, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨13704, by decide⟩, .live ⟨13705, by decide⟩),
  (.live ⟨13706, by decide⟩, .live ⟨13707, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨13708, by decide⟩),
  (.live ⟨13709, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.live ⟨13710, by decide⟩, .live ⟨13711, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨13712, by decide⟩),
  (.live ⟨13713, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,false,false,true,false,false,true,false,true]),
  (.live ⟨13714, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.live ⟨13715, by decide⟩, .live ⟨13716, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨13717, by decide⟩),
  (.live ⟨13718, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,true,false,false,true,true,false,true]),
  (.live ⟨13719, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true,true,false,false]⟩ [true,false,true,true,true,false,false,false,true,true,false,false,true,false,true]),
  (.live ⟨13720, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨13721, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨13722, by decide⟩),
  (.live ⟨13723, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨13724, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,false,false,false,true]⟩ [true,false,true,true,true,false,false,true,false,false,false,true,true,false,true]),
  (.live ⟨13725, by decide⟩, .live ⟨13726, by decide⟩),
  (.live ⟨13727, by decide⟩, .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.live ⟨13728, by decide⟩, .live ⟨13729, by decide⟩),
  (.live ⟨13730, by decide⟩, .live ⟨13731, by decide⟩),
  (.live ⟨13732, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,true,false,false,false]⟩ [true,false,true,true,true,false,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨13733, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨13734, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨13735, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.live ⟨13736, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨13737, by decide⟩),
  (.live ⟨13738, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.live ⟨13739, by decide⟩, .live ⟨13740, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨13741, by decide⟩),
  (.live ⟨13742, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,false,true,false,false,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 9135 < data.size then data[k - 9135]'h else (.missing, .missing)
def part0 : List ℕ := [9135, 9136, 9137, 9138, 9139, 9140, 9141, 9142, 9143, 9144, 9145, 9146, 9147, 9148, 9149, 9150]
def part1 : List ℕ := [9151, 9152, 9153, 9154, 9155, 9156, 9157, 9158, 9159, 9160, 9161, 9162, 9163, 9164, 9165, 9166]
def part2 : List ℕ := [9167, 9168, 9169, 9170, 9171, 9172, 9173, 9174, 9175, 9176, 9177, 9178, 9179, 9180, 9181, 9182]
def part3 : List ℕ := [9183, 9184, 9185, 9186, 9187, 9188, 9189, 9190, 9191, 9192, 9193, 9194, 9195, 9196, 9197, 9198]
def part4 : List ℕ := [9199, 9200, 9201, 9202, 9203, 9204, 9205, 9206, 9207, 9208, 9209, 9210, 9211, 9212, 9213, 9214]
def part5 : List ℕ := [9215, 9216, 9217, 9218, 9219, 9220, 9221, 9222, 9223, 9224, 9225, 9226, 9227, 9228, 9229, 9230]
def part6 : List ℕ := [9231, 9232, 9233, 9234, 9235, 9236, 9237, 9238, 9239, 9240, 9241, 9242, 9243, 9244, 9245, 9246]
def part7 : List ℕ := [9247, 9248, 9249, 9250, 9251, 9252, 9253, 9254, 9255, 9256, 9257, 9258, 9259, 9260, 9261, 9262]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 9135 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 15115) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 15115) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 15115) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 15115) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 15115) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 15115) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 15115) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 15115) = true := by decide +kernel
theorem chunk_checked : (List.range' 9135 128).all (brOkD desc 15115) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 15115) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 15115) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 15115) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 15115) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 15115) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 15115) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 15115) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 15115 9135 9263 := isem_of_all desc 15115 9135 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B14_09135

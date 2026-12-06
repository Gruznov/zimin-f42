import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B15_14487`: parents 14487 … 14614

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 21353
(`brOkD desc 21353`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 21353 14487 14615` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B15_14487
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨20579, by decide⟩, .live ⟨20580, by decide⟩),
  (.live ⟨20581, by decide⟩, .live ⟨20582, by decide⟩),
  (.live ⟨20583, by decide⟩, .live ⟨20584, by decide⟩),
  (.live ⟨20585, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,false], .live ⟨20586, by decide⟩),
  (.live ⟨20587, by decide⟩, .live ⟨20588, by decide⟩),
  (.live ⟨20589, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨20590, by decide⟩, .live ⟨20591, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨20592, by decide⟩),
  (.live ⟨20593, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨20594, by decide⟩, .live ⟨20595, by decide⟩),
  (.live ⟨20596, by decide⟩, .live ⟨20597, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨20598, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,false,true,true,false], .live ⟨20599, by decide⟩),
  (.live ⟨20600, by decide⟩, .live ⟨20601, by decide⟩),
  (.live ⟨20602, by decide⟩, .live ⟨20603, by decide⟩),
  (.live ⟨20604, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨20605, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨20606, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨20607, by decide⟩, .live ⟨20608, by decide⟩),
  (.live ⟨20609, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨20610, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨20611, by decide⟩),
  (.live ⟨20612, by decide⟩, .live ⟨20613, by decide⟩),
  (.live ⟨20614, by decide⟩, .live ⟨20615, by decide⟩),
  (.live ⟨20616, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨20617, by decide⟩, .live ⟨20618, by decide⟩),
  (.live ⟨20619, by decide⟩, .live ⟨20620, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨20621, by decide⟩),
  (.live ⟨20622, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .live ⟨20623, by decide⟩),
  (.live ⟨20624, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨20625, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨20626, by decide⟩, .live ⟨20627, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨20628, by decide⟩),
  (.live ⟨20629, by decide⟩, .live ⟨20630, by decide⟩),
  (.live ⟨20631, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false]⟩ [true,false,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨20632, by decide⟩),
  (.live ⟨20633, by decide⟩, .live ⟨20634, by decide⟩),
  (.live ⟨20635, by decide⟩, .live ⟨20636, by decide⟩),
  (.live ⟨20637, by decide⟩, .live ⟨20638, by decide⟩),
  (.live ⟨20639, by decide⟩, .live ⟨20640, by decide⟩),
  (.live ⟨20641, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨20642, by decide⟩, .live ⟨20643, by decide⟩),
  (.live ⟨20644, by decide⟩, .live ⟨20645, by decide⟩),
  (.live ⟨20646, by decide⟩, .live ⟨20647, by decide⟩),
  (.live ⟨20648, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨20649, by decide⟩, .live ⟨20650, by decide⟩),
  (.live ⟨20651, by decide⟩, .live ⟨20652, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨20653, by decide⟩),
  (.live ⟨20654, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.live ⟨20655, by decide⟩, .live ⟨20656, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨20657, by decide⟩),
  (.live ⟨20658, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,false,false,true,false,false,true,false,true]),
  (.live ⟨20659, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.live ⟨20660, by decide⟩, .live ⟨20661, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨20662, by decide⟩),
  (.live ⟨20663, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,true,false,false,true,true,false,true]),
  (.live ⟨20664, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true,true,false,false]⟩ [true,false,true,true,true,false,false,false,true,true,false,false,true,false,true]),
  (.live ⟨20665, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨20666, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨20667, by decide⟩),
  (.live ⟨20668, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨20669, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,false,false,false,true]⟩ [true,false,true,true,true,false,false,true,false,false,false,true,true,false,true]),
  (.live ⟨20670, by decide⟩, .live ⟨20671, by decide⟩),
  (.live ⟨20672, by decide⟩, .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.live ⟨20673, by decide⟩, .live ⟨20674, by decide⟩),
  (.live ⟨20675, by decide⟩, .live ⟨20676, by decide⟩),
  (.live ⟨20677, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,true,false,false,false]⟩ [true,false,true,true,true,false,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨20678, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨20679, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨20680, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.live ⟨20681, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨20682, by decide⟩),
  (.live ⟨20683, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.live ⟨20684, by decide⟩, .live ⟨20685, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨20686, by decide⟩),
  (.live ⟨20687, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,false,true,false,false,true,false,true]),
  (.live ⟨20688, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.live ⟨20689, by decide⟩, .live ⟨20690, by decide⟩),
  (.live ⟨20691, by decide⟩, .live ⟨20692, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨20693, by decide⟩),
  (.live ⟨20694, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨20695, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨20696, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨20697, by decide⟩, .live ⟨20698, by decide⟩),
  (.live ⟨20699, by decide⟩, .live ⟨20700, by decide⟩),
  (.live ⟨20701, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,true,false,false]⟩ [true,false,true,true,true,true,false,false,true,true,false,false,true,false,true]),
  (.live ⟨20702, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨20703, by decide⟩, .live ⟨20704, by decide⟩),
  (.live ⟨20705, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.live ⟨20706, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨20707, by decide⟩),
  (.live ⟨20708, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.live ⟨20709, by decide⟩, .live ⟨20710, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨20711, by decide⟩),
  (.live ⟨20712, by decide⟩, .live ⟨20713, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨20714, by decide⟩),
  (.live ⟨20715, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.live ⟨20716, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨20717, by decide⟩, .live ⟨20718, by decide⟩),
  (.live ⟨20719, by decide⟩, .live ⟨20720, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨20721, by decide⟩),
  (.live ⟨20722, by decide⟩, .live ⟨20723, by decide⟩),
  (.live ⟨20724, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,true,false,true]),
  (.live ⟨20725, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨20726, by decide⟩),
  (.live ⟨20727, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨20728, by decide⟩, .live ⟨20729, by decide⟩),
  (.live ⟨20730, by decide⟩, .live ⟨20731, by decide⟩),
  (.live ⟨20732, by decide⟩, .live ⟨20733, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨20734, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨20735, by decide⟩),
  (.live ⟨20736, by decide⟩, .live ⟨20737, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨20738, by decide⟩),
  (.live ⟨20739, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .live ⟨20740, by decide⟩),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨20741, by decide⟩),
  (.live ⟨20742, by decide⟩, .live ⟨20743, by decide⟩),
  (.live ⟨20744, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .live ⟨20745, by decide⟩),
  (.live ⟨20746, by decide⟩, .live ⟨20747, by decide⟩),
  (.live ⟨20748, by decide⟩, .live ⟨20749, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨20750, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 14487) (.missing, .missing)
def part0 : List ℕ := [14487, 14488, 14489, 14490, 14491, 14492, 14493, 14494, 14495, 14496, 14497, 14498, 14499, 14500, 14501, 14502]
def part1 : List ℕ := [14503, 14504, 14505, 14506, 14507, 14508, 14509, 14510, 14511, 14512, 14513, 14514, 14515, 14516, 14517, 14518]
def part2 : List ℕ := [14519, 14520, 14521, 14522, 14523, 14524, 14525, 14526, 14527, 14528, 14529, 14530, 14531, 14532, 14533, 14534]
def part3 : List ℕ := [14535, 14536, 14537, 14538, 14539, 14540, 14541, 14542, 14543, 14544, 14545, 14546, 14547, 14548, 14549, 14550]
def part4 : List ℕ := [14551, 14552, 14553, 14554, 14555, 14556, 14557, 14558, 14559, 14560, 14561, 14562, 14563, 14564, 14565, 14566]
def part5 : List ℕ := [14567, 14568, 14569, 14570, 14571, 14572, 14573, 14574, 14575, 14576, 14577, 14578, 14579, 14580, 14581, 14582]
def part6 : List ℕ := [14583, 14584, 14585, 14586, 14587, 14588, 14589, 14590, 14591, 14592, 14593, 14594, 14595, 14596, 14597, 14598]
def part7 : List ℕ := [14599, 14600, 14601, 14602, 14603, 14604, 14605, 14606, 14607, 14608, 14609, 14610, 14611, 14612, 14613, 14614]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 14487 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 21353) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 21353) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 21353) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 21353) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 21353) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 21353) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 21353) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 21353) = true := by decide +kernel
theorem chunk_checked : (List.range' 14487 128).all (brOkD desc 21353) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 21353) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 21353) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 21353) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 21353) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 21353) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 21353) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 21353) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 21353 14487 14615 := isem_of_all desc 21353 14487 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B15_14487

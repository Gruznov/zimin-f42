import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_20619`: IDs 20619 … 20746

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 20619 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_20619
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨20619, by decide⟩,⟨20620, by decide⟩,⟨20621, by decide⟩,⟨20622, by decide⟩,⟨20623, by decide⟩,⟨20624, by decide⟩,⟨20625, by decide⟩,⟨20626, by decide⟩,⟨20627, by decide⟩,⟨20628, by decide⟩,⟨20629, by decide⟩,⟨20630, by decide⟩,⟨20631, by decide⟩,⟨20632, by decide⟩,⟨20633, by decide⟩,⟨20634, by decide⟩]
def part1 : List (Fin 77381) := [⟨20635, by decide⟩,⟨20636, by decide⟩,⟨20637, by decide⟩,⟨20638, by decide⟩,⟨20639, by decide⟩,⟨20640, by decide⟩,⟨20641, by decide⟩,⟨20642, by decide⟩,⟨20643, by decide⟩,⟨20644, by decide⟩,⟨20645, by decide⟩,⟨20646, by decide⟩,⟨20647, by decide⟩,⟨20648, by decide⟩,⟨20649, by decide⟩,⟨20650, by decide⟩]
def part2 : List (Fin 77381) := [⟨20651, by decide⟩,⟨20652, by decide⟩,⟨20653, by decide⟩,⟨20654, by decide⟩,⟨20655, by decide⟩,⟨20656, by decide⟩,⟨20657, by decide⟩,⟨20658, by decide⟩,⟨20659, by decide⟩,⟨20660, by decide⟩,⟨20661, by decide⟩,⟨20662, by decide⟩,⟨20663, by decide⟩,⟨20664, by decide⟩,⟨20665, by decide⟩,⟨20666, by decide⟩]
def part3 : List (Fin 77381) := [⟨20667, by decide⟩,⟨20668, by decide⟩,⟨20669, by decide⟩,⟨20670, by decide⟩,⟨20671, by decide⟩,⟨20672, by decide⟩,⟨20673, by decide⟩,⟨20674, by decide⟩,⟨20675, by decide⟩,⟨20676, by decide⟩,⟨20677, by decide⟩,⟨20678, by decide⟩,⟨20679, by decide⟩,⟨20680, by decide⟩,⟨20681, by decide⟩,⟨20682, by decide⟩]
def part4 : List (Fin 77381) := [⟨20683, by decide⟩,⟨20684, by decide⟩,⟨20685, by decide⟩,⟨20686, by decide⟩,⟨20687, by decide⟩,⟨20688, by decide⟩,⟨20689, by decide⟩,⟨20690, by decide⟩,⟨20691, by decide⟩,⟨20692, by decide⟩,⟨20693, by decide⟩,⟨20694, by decide⟩,⟨20695, by decide⟩,⟨20696, by decide⟩,⟨20697, by decide⟩,⟨20698, by decide⟩]
def part5 : List (Fin 77381) := [⟨20699, by decide⟩,⟨20700, by decide⟩,⟨20701, by decide⟩,⟨20702, by decide⟩,⟨20703, by decide⟩,⟨20704, by decide⟩,⟨20705, by decide⟩,⟨20706, by decide⟩,⟨20707, by decide⟩,⟨20708, by decide⟩,⟨20709, by decide⟩,⟨20710, by decide⟩,⟨20711, by decide⟩,⟨20712, by decide⟩,⟨20713, by decide⟩,⟨20714, by decide⟩]
def part6 : List (Fin 77381) := [⟨20715, by decide⟩,⟨20716, by decide⟩,⟨20717, by decide⟩,⟨20718, by decide⟩,⟨20719, by decide⟩,⟨20720, by decide⟩,⟨20721, by decide⟩,⟨20722, by decide⟩,⟨20723, by decide⟩,⟨20724, by decide⟩,⟨20725, by decide⟩,⟨20726, by decide⟩,⟨20727, by decide⟩,⟨20728, by decide⟩,⟨20729, by decide⟩,⟨20730, by decide⟩]
def part7 : List (Fin 77381) := [⟨20731, by decide⟩,⟨20732, by decide⟩,⟨20733, by decide⟩,⟨20734, by decide⟩,⟨20735, by decide⟩,⟨20736, by decide⟩,⟨20737, by decide⟩,⟨20738, by decide⟩,⟨20739, by decide⟩,⟨20740, by decide⟩,⟨20741, by decide⟩,⟨20742, by decide⟩,⟨20743, by decide⟩,⟨20744, by decide⟩,⟨20745, by decide⟩,⟨20746, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 20619 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 20619 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_20619

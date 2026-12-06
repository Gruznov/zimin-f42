import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_67523`: IDs 67523 … 67650

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 67523 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_67523
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨67523, by decide⟩,⟨67524, by decide⟩,⟨67525, by decide⟩,⟨67526, by decide⟩,⟨67527, by decide⟩,⟨67528, by decide⟩,⟨67529, by decide⟩,⟨67530, by decide⟩,⟨67531, by decide⟩,⟨67532, by decide⟩,⟨67533, by decide⟩,⟨67534, by decide⟩,⟨67535, by decide⟩,⟨67536, by decide⟩,⟨67537, by decide⟩,⟨67538, by decide⟩]
def part1 : List (Fin 77381) := [⟨67539, by decide⟩,⟨67540, by decide⟩,⟨67541, by decide⟩,⟨67542, by decide⟩,⟨67543, by decide⟩,⟨67544, by decide⟩,⟨67545, by decide⟩,⟨67546, by decide⟩,⟨67547, by decide⟩,⟨67548, by decide⟩,⟨67549, by decide⟩,⟨67550, by decide⟩,⟨67551, by decide⟩,⟨67552, by decide⟩,⟨67553, by decide⟩,⟨67554, by decide⟩]
def part2 : List (Fin 77381) := [⟨67555, by decide⟩,⟨67556, by decide⟩,⟨67557, by decide⟩,⟨67558, by decide⟩,⟨67559, by decide⟩,⟨67560, by decide⟩,⟨67561, by decide⟩,⟨67562, by decide⟩,⟨67563, by decide⟩,⟨67564, by decide⟩,⟨67565, by decide⟩,⟨67566, by decide⟩,⟨67567, by decide⟩,⟨67568, by decide⟩,⟨67569, by decide⟩,⟨67570, by decide⟩]
def part3 : List (Fin 77381) := [⟨67571, by decide⟩,⟨67572, by decide⟩,⟨67573, by decide⟩,⟨67574, by decide⟩,⟨67575, by decide⟩,⟨67576, by decide⟩,⟨67577, by decide⟩,⟨67578, by decide⟩,⟨67579, by decide⟩,⟨67580, by decide⟩,⟨67581, by decide⟩,⟨67582, by decide⟩,⟨67583, by decide⟩,⟨67584, by decide⟩,⟨67585, by decide⟩,⟨67586, by decide⟩]
def part4 : List (Fin 77381) := [⟨67587, by decide⟩,⟨67588, by decide⟩,⟨67589, by decide⟩,⟨67590, by decide⟩,⟨67591, by decide⟩,⟨67592, by decide⟩,⟨67593, by decide⟩,⟨67594, by decide⟩,⟨67595, by decide⟩,⟨67596, by decide⟩,⟨67597, by decide⟩,⟨67598, by decide⟩,⟨67599, by decide⟩,⟨67600, by decide⟩,⟨67601, by decide⟩,⟨67602, by decide⟩]
def part5 : List (Fin 77381) := [⟨67603, by decide⟩,⟨67604, by decide⟩,⟨67605, by decide⟩,⟨67606, by decide⟩,⟨67607, by decide⟩,⟨67608, by decide⟩,⟨67609, by decide⟩,⟨67610, by decide⟩,⟨67611, by decide⟩,⟨67612, by decide⟩,⟨67613, by decide⟩,⟨67614, by decide⟩,⟨67615, by decide⟩,⟨67616, by decide⟩,⟨67617, by decide⟩,⟨67618, by decide⟩]
def part6 : List (Fin 77381) := [⟨67619, by decide⟩,⟨67620, by decide⟩,⟨67621, by decide⟩,⟨67622, by decide⟩,⟨67623, by decide⟩,⟨67624, by decide⟩,⟨67625, by decide⟩,⟨67626, by decide⟩,⟨67627, by decide⟩,⟨67628, by decide⟩,⟨67629, by decide⟩,⟨67630, by decide⟩,⟨67631, by decide⟩,⟨67632, by decide⟩,⟨67633, by decide⟩,⟨67634, by decide⟩]
def part7 : List (Fin 77381) := [⟨67635, by decide⟩,⟨67636, by decide⟩,⟨67637, by decide⟩,⟨67638, by decide⟩,⟨67639, by decide⟩,⟨67640, by decide⟩,⟨67641, by decide⟩,⟨67642, by decide⟩,⟨67643, by decide⟩,⟨67644, by decide⟩,⟨67645, by decide⟩,⟨67646, by decide⟩,⟨67647, by decide⟩,⟨67648, by decide⟩,⟨67649, by decide⟩,⟨67650, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 67523 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 67523 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_67523

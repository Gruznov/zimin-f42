import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_24553`: IDs 24553 … 24680

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 24553 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_24553
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨24553, by decide⟩,⟨24554, by decide⟩,⟨24555, by decide⟩,⟨24556, by decide⟩,⟨24557, by decide⟩,⟨24558, by decide⟩,⟨24559, by decide⟩,⟨24560, by decide⟩,⟨24561, by decide⟩,⟨24562, by decide⟩,⟨24563, by decide⟩,⟨24564, by decide⟩,⟨24565, by decide⟩,⟨24566, by decide⟩,⟨24567, by decide⟩,⟨24568, by decide⟩]
def part1 : List (Fin 77381) := [⟨24569, by decide⟩,⟨24570, by decide⟩,⟨24571, by decide⟩,⟨24572, by decide⟩,⟨24573, by decide⟩,⟨24574, by decide⟩,⟨24575, by decide⟩,⟨24576, by decide⟩,⟨24577, by decide⟩,⟨24578, by decide⟩,⟨24579, by decide⟩,⟨24580, by decide⟩,⟨24581, by decide⟩,⟨24582, by decide⟩,⟨24583, by decide⟩,⟨24584, by decide⟩]
def part2 : List (Fin 77381) := [⟨24585, by decide⟩,⟨24586, by decide⟩,⟨24587, by decide⟩,⟨24588, by decide⟩,⟨24589, by decide⟩,⟨24590, by decide⟩,⟨24591, by decide⟩,⟨24592, by decide⟩,⟨24593, by decide⟩,⟨24594, by decide⟩,⟨24595, by decide⟩,⟨24596, by decide⟩,⟨24597, by decide⟩,⟨24598, by decide⟩,⟨24599, by decide⟩,⟨24600, by decide⟩]
def part3 : List (Fin 77381) := [⟨24601, by decide⟩,⟨24602, by decide⟩,⟨24603, by decide⟩,⟨24604, by decide⟩,⟨24605, by decide⟩,⟨24606, by decide⟩,⟨24607, by decide⟩,⟨24608, by decide⟩,⟨24609, by decide⟩,⟨24610, by decide⟩,⟨24611, by decide⟩,⟨24612, by decide⟩,⟨24613, by decide⟩,⟨24614, by decide⟩,⟨24615, by decide⟩,⟨24616, by decide⟩]
def part4 : List (Fin 77381) := [⟨24617, by decide⟩,⟨24618, by decide⟩,⟨24619, by decide⟩,⟨24620, by decide⟩,⟨24621, by decide⟩,⟨24622, by decide⟩,⟨24623, by decide⟩,⟨24624, by decide⟩,⟨24625, by decide⟩,⟨24626, by decide⟩,⟨24627, by decide⟩,⟨24628, by decide⟩,⟨24629, by decide⟩,⟨24630, by decide⟩,⟨24631, by decide⟩,⟨24632, by decide⟩]
def part5 : List (Fin 77381) := [⟨24633, by decide⟩,⟨24634, by decide⟩,⟨24635, by decide⟩,⟨24636, by decide⟩,⟨24637, by decide⟩,⟨24638, by decide⟩,⟨24639, by decide⟩,⟨24640, by decide⟩,⟨24641, by decide⟩,⟨24642, by decide⟩,⟨24643, by decide⟩,⟨24644, by decide⟩,⟨24645, by decide⟩,⟨24646, by decide⟩,⟨24647, by decide⟩,⟨24648, by decide⟩]
def part6 : List (Fin 77381) := [⟨24649, by decide⟩,⟨24650, by decide⟩,⟨24651, by decide⟩,⟨24652, by decide⟩,⟨24653, by decide⟩,⟨24654, by decide⟩,⟨24655, by decide⟩,⟨24656, by decide⟩,⟨24657, by decide⟩,⟨24658, by decide⟩,⟨24659, by decide⟩,⟨24660, by decide⟩,⟨24661, by decide⟩,⟨24662, by decide⟩,⟨24663, by decide⟩,⟨24664, by decide⟩]
def part7 : List (Fin 77381) := [⟨24665, by decide⟩,⟨24666, by decide⟩,⟨24667, by decide⟩,⟨24668, by decide⟩,⟨24669, by decide⟩,⟨24670, by decide⟩,⟨24671, by decide⟩,⟨24672, by decide⟩,⟨24673, by decide⟩,⟨24674, by decide⟩,⟨24675, by decide⟩,⟨24676, by decide⟩,⟨24677, by decide⟩,⟨24678, by decide⟩,⟨24679, by decide⟩,⟨24680, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 24553 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 24553 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_24553

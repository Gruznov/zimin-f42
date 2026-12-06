import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_29537`: IDs 29537 … 29664

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 29537 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_29537
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨29537, by decide⟩,⟨29538, by decide⟩,⟨29539, by decide⟩,⟨29540, by decide⟩,⟨29541, by decide⟩,⟨29542, by decide⟩,⟨29543, by decide⟩,⟨29544, by decide⟩,⟨29545, by decide⟩,⟨29546, by decide⟩,⟨29547, by decide⟩,⟨29548, by decide⟩,⟨29549, by decide⟩,⟨29550, by decide⟩,⟨29551, by decide⟩,⟨29552, by decide⟩]
def part1 : List (Fin 77381) := [⟨29553, by decide⟩,⟨29554, by decide⟩,⟨29555, by decide⟩,⟨29556, by decide⟩,⟨29557, by decide⟩,⟨29558, by decide⟩,⟨29559, by decide⟩,⟨29560, by decide⟩,⟨29561, by decide⟩,⟨29562, by decide⟩,⟨29563, by decide⟩,⟨29564, by decide⟩,⟨29565, by decide⟩,⟨29566, by decide⟩,⟨29567, by decide⟩,⟨29568, by decide⟩]
def part2 : List (Fin 77381) := [⟨29569, by decide⟩,⟨29570, by decide⟩,⟨29571, by decide⟩,⟨29572, by decide⟩,⟨29573, by decide⟩,⟨29574, by decide⟩,⟨29575, by decide⟩,⟨29576, by decide⟩,⟨29577, by decide⟩,⟨29578, by decide⟩,⟨29579, by decide⟩,⟨29580, by decide⟩,⟨29581, by decide⟩,⟨29582, by decide⟩,⟨29583, by decide⟩,⟨29584, by decide⟩]
def part3 : List (Fin 77381) := [⟨29585, by decide⟩,⟨29586, by decide⟩,⟨29587, by decide⟩,⟨29588, by decide⟩,⟨29589, by decide⟩,⟨29590, by decide⟩,⟨29591, by decide⟩,⟨29592, by decide⟩,⟨29593, by decide⟩,⟨29594, by decide⟩,⟨29595, by decide⟩,⟨29596, by decide⟩,⟨29597, by decide⟩,⟨29598, by decide⟩,⟨29599, by decide⟩,⟨29600, by decide⟩]
def part4 : List (Fin 77381) := [⟨29601, by decide⟩,⟨29602, by decide⟩,⟨29603, by decide⟩,⟨29604, by decide⟩,⟨29605, by decide⟩,⟨29606, by decide⟩,⟨29607, by decide⟩,⟨29608, by decide⟩,⟨29609, by decide⟩,⟨29610, by decide⟩,⟨29611, by decide⟩,⟨29612, by decide⟩,⟨29613, by decide⟩,⟨29614, by decide⟩,⟨29615, by decide⟩,⟨29616, by decide⟩]
def part5 : List (Fin 77381) := [⟨29617, by decide⟩,⟨29618, by decide⟩,⟨29619, by decide⟩,⟨29620, by decide⟩,⟨29621, by decide⟩,⟨29622, by decide⟩,⟨29623, by decide⟩,⟨29624, by decide⟩,⟨29625, by decide⟩,⟨29626, by decide⟩,⟨29627, by decide⟩,⟨29628, by decide⟩,⟨29629, by decide⟩,⟨29630, by decide⟩,⟨29631, by decide⟩,⟨29632, by decide⟩]
def part6 : List (Fin 77381) := [⟨29633, by decide⟩,⟨29634, by decide⟩,⟨29635, by decide⟩,⟨29636, by decide⟩,⟨29637, by decide⟩,⟨29638, by decide⟩,⟨29639, by decide⟩,⟨29640, by decide⟩,⟨29641, by decide⟩,⟨29642, by decide⟩,⟨29643, by decide⟩,⟨29644, by decide⟩,⟨29645, by decide⟩,⟨29646, by decide⟩,⟨29647, by decide⟩,⟨29648, by decide⟩]
def part7 : List (Fin 77381) := [⟨29649, by decide⟩,⟨29650, by decide⟩,⟨29651, by decide⟩,⟨29652, by decide⟩,⟨29653, by decide⟩,⟨29654, by decide⟩,⟨29655, by decide⟩,⟨29656, by decide⟩,⟨29657, by decide⟩,⟨29658, by decide⟩,⟨29659, by decide⟩,⟨29660, by decide⟩,⟨29661, by decide⟩,⟨29662, by decide⟩,⟨29663, by decide⟩,⟨29664, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 29537 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 29537 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_29537

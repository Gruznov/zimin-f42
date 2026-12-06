import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_50515`: IDs 50515 … 50642

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 50515 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_50515
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨50515, by decide⟩,⟨50516, by decide⟩,⟨50517, by decide⟩,⟨50518, by decide⟩,⟨50519, by decide⟩,⟨50520, by decide⟩,⟨50521, by decide⟩,⟨50522, by decide⟩,⟨50523, by decide⟩,⟨50524, by decide⟩,⟨50525, by decide⟩,⟨50526, by decide⟩,⟨50527, by decide⟩,⟨50528, by decide⟩,⟨50529, by decide⟩,⟨50530, by decide⟩]
def part1 : List (Fin 77381) := [⟨50531, by decide⟩,⟨50532, by decide⟩,⟨50533, by decide⟩,⟨50534, by decide⟩,⟨50535, by decide⟩,⟨50536, by decide⟩,⟨50537, by decide⟩,⟨50538, by decide⟩,⟨50539, by decide⟩,⟨50540, by decide⟩,⟨50541, by decide⟩,⟨50542, by decide⟩,⟨50543, by decide⟩,⟨50544, by decide⟩,⟨50545, by decide⟩,⟨50546, by decide⟩]
def part2 : List (Fin 77381) := [⟨50547, by decide⟩,⟨50548, by decide⟩,⟨50549, by decide⟩,⟨50550, by decide⟩,⟨50551, by decide⟩,⟨50552, by decide⟩,⟨50553, by decide⟩,⟨50554, by decide⟩,⟨50555, by decide⟩,⟨50556, by decide⟩,⟨50557, by decide⟩,⟨50558, by decide⟩,⟨50559, by decide⟩,⟨50560, by decide⟩,⟨50561, by decide⟩,⟨50562, by decide⟩]
def part3 : List (Fin 77381) := [⟨50563, by decide⟩,⟨50564, by decide⟩,⟨50565, by decide⟩,⟨50566, by decide⟩,⟨50567, by decide⟩,⟨50568, by decide⟩,⟨50569, by decide⟩,⟨50570, by decide⟩,⟨50571, by decide⟩,⟨50572, by decide⟩,⟨50573, by decide⟩,⟨50574, by decide⟩,⟨50575, by decide⟩,⟨50576, by decide⟩,⟨50577, by decide⟩,⟨50578, by decide⟩]
def part4 : List (Fin 77381) := [⟨50579, by decide⟩,⟨50580, by decide⟩,⟨50581, by decide⟩,⟨50582, by decide⟩,⟨50583, by decide⟩,⟨50584, by decide⟩,⟨50585, by decide⟩,⟨50586, by decide⟩,⟨50587, by decide⟩,⟨50588, by decide⟩,⟨50589, by decide⟩,⟨50590, by decide⟩,⟨50591, by decide⟩,⟨50592, by decide⟩,⟨50593, by decide⟩,⟨50594, by decide⟩]
def part5 : List (Fin 77381) := [⟨50595, by decide⟩,⟨50596, by decide⟩,⟨50597, by decide⟩,⟨50598, by decide⟩,⟨50599, by decide⟩,⟨50600, by decide⟩,⟨50601, by decide⟩,⟨50602, by decide⟩,⟨50603, by decide⟩,⟨50604, by decide⟩,⟨50605, by decide⟩,⟨50606, by decide⟩,⟨50607, by decide⟩,⟨50608, by decide⟩,⟨50609, by decide⟩,⟨50610, by decide⟩]
def part6 : List (Fin 77381) := [⟨50611, by decide⟩,⟨50612, by decide⟩,⟨50613, by decide⟩,⟨50614, by decide⟩,⟨50615, by decide⟩,⟨50616, by decide⟩,⟨50617, by decide⟩,⟨50618, by decide⟩,⟨50619, by decide⟩,⟨50620, by decide⟩,⟨50621, by decide⟩,⟨50622, by decide⟩,⟨50623, by decide⟩,⟨50624, by decide⟩,⟨50625, by decide⟩,⟨50626, by decide⟩]
def part7 : List (Fin 77381) := [⟨50627, by decide⟩,⟨50628, by decide⟩,⟨50629, by decide⟩,⟨50630, by decide⟩,⟨50631, by decide⟩,⟨50632, by decide⟩,⟨50633, by decide⟩,⟨50634, by decide⟩,⟨50635, by decide⟩,⟨50636, by decide⟩,⟨50637, by decide⟩,⟨50638, by decide⟩,⟨50639, by decide⟩,⟨50640, by decide⟩,⟨50641, by decide⟩,⟨50642, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 50515 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 50515 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_50515

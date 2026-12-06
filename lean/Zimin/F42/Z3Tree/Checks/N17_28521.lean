import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_28521`: IDs 28521 … 28648

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 28521 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_28521
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨28521, by decide⟩,⟨28522, by decide⟩,⟨28523, by decide⟩,⟨28524, by decide⟩,⟨28525, by decide⟩,⟨28526, by decide⟩,⟨28527, by decide⟩,⟨28528, by decide⟩,⟨28529, by decide⟩,⟨28530, by decide⟩,⟨28531, by decide⟩,⟨28532, by decide⟩,⟨28533, by decide⟩,⟨28534, by decide⟩,⟨28535, by decide⟩,⟨28536, by decide⟩]
def part1 : List (Fin 77381) := [⟨28537, by decide⟩,⟨28538, by decide⟩,⟨28539, by decide⟩,⟨28540, by decide⟩,⟨28541, by decide⟩,⟨28542, by decide⟩,⟨28543, by decide⟩,⟨28544, by decide⟩,⟨28545, by decide⟩,⟨28546, by decide⟩,⟨28547, by decide⟩,⟨28548, by decide⟩,⟨28549, by decide⟩,⟨28550, by decide⟩,⟨28551, by decide⟩,⟨28552, by decide⟩]
def part2 : List (Fin 77381) := [⟨28553, by decide⟩,⟨28554, by decide⟩,⟨28555, by decide⟩,⟨28556, by decide⟩,⟨28557, by decide⟩,⟨28558, by decide⟩,⟨28559, by decide⟩,⟨28560, by decide⟩,⟨28561, by decide⟩,⟨28562, by decide⟩,⟨28563, by decide⟩,⟨28564, by decide⟩,⟨28565, by decide⟩,⟨28566, by decide⟩,⟨28567, by decide⟩,⟨28568, by decide⟩]
def part3 : List (Fin 77381) := [⟨28569, by decide⟩,⟨28570, by decide⟩,⟨28571, by decide⟩,⟨28572, by decide⟩,⟨28573, by decide⟩,⟨28574, by decide⟩,⟨28575, by decide⟩,⟨28576, by decide⟩,⟨28577, by decide⟩,⟨28578, by decide⟩,⟨28579, by decide⟩,⟨28580, by decide⟩,⟨28581, by decide⟩,⟨28582, by decide⟩,⟨28583, by decide⟩,⟨28584, by decide⟩]
def part4 : List (Fin 77381) := [⟨28585, by decide⟩,⟨28586, by decide⟩,⟨28587, by decide⟩,⟨28588, by decide⟩,⟨28589, by decide⟩,⟨28590, by decide⟩,⟨28591, by decide⟩,⟨28592, by decide⟩,⟨28593, by decide⟩,⟨28594, by decide⟩,⟨28595, by decide⟩,⟨28596, by decide⟩,⟨28597, by decide⟩,⟨28598, by decide⟩,⟨28599, by decide⟩,⟨28600, by decide⟩]
def part5 : List (Fin 77381) := [⟨28601, by decide⟩,⟨28602, by decide⟩,⟨28603, by decide⟩,⟨28604, by decide⟩,⟨28605, by decide⟩,⟨28606, by decide⟩,⟨28607, by decide⟩,⟨28608, by decide⟩,⟨28609, by decide⟩,⟨28610, by decide⟩,⟨28611, by decide⟩,⟨28612, by decide⟩,⟨28613, by decide⟩,⟨28614, by decide⟩,⟨28615, by decide⟩,⟨28616, by decide⟩]
def part6 : List (Fin 77381) := [⟨28617, by decide⟩,⟨28618, by decide⟩,⟨28619, by decide⟩,⟨28620, by decide⟩,⟨28621, by decide⟩,⟨28622, by decide⟩,⟨28623, by decide⟩,⟨28624, by decide⟩,⟨28625, by decide⟩,⟨28626, by decide⟩,⟨28627, by decide⟩,⟨28628, by decide⟩,⟨28629, by decide⟩,⟨28630, by decide⟩,⟨28631, by decide⟩,⟨28632, by decide⟩]
def part7 : List (Fin 77381) := [⟨28633, by decide⟩,⟨28634, by decide⟩,⟨28635, by decide⟩,⟨28636, by decide⟩,⟨28637, by decide⟩,⟨28638, by decide⟩,⟨28639, by decide⟩,⟨28640, by decide⟩,⟨28641, by decide⟩,⟨28642, by decide⟩,⟨28643, by decide⟩,⟨28644, by decide⟩,⟨28645, by decide⟩,⟨28646, by decide⟩,⟨28647, by decide⟩,⟨28648, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 28521 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 28521 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_28521

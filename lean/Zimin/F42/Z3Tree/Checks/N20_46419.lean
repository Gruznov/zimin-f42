import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_46419`: IDs 46419 … 46546

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 46419 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_46419
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨46419, by decide⟩,⟨46420, by decide⟩,⟨46421, by decide⟩,⟨46422, by decide⟩,⟨46423, by decide⟩,⟨46424, by decide⟩,⟨46425, by decide⟩,⟨46426, by decide⟩,⟨46427, by decide⟩,⟨46428, by decide⟩,⟨46429, by decide⟩,⟨46430, by decide⟩,⟨46431, by decide⟩,⟨46432, by decide⟩,⟨46433, by decide⟩,⟨46434, by decide⟩]
def part1 : List (Fin 77381) := [⟨46435, by decide⟩,⟨46436, by decide⟩,⟨46437, by decide⟩,⟨46438, by decide⟩,⟨46439, by decide⟩,⟨46440, by decide⟩,⟨46441, by decide⟩,⟨46442, by decide⟩,⟨46443, by decide⟩,⟨46444, by decide⟩,⟨46445, by decide⟩,⟨46446, by decide⟩,⟨46447, by decide⟩,⟨46448, by decide⟩,⟨46449, by decide⟩,⟨46450, by decide⟩]
def part2 : List (Fin 77381) := [⟨46451, by decide⟩,⟨46452, by decide⟩,⟨46453, by decide⟩,⟨46454, by decide⟩,⟨46455, by decide⟩,⟨46456, by decide⟩,⟨46457, by decide⟩,⟨46458, by decide⟩,⟨46459, by decide⟩,⟨46460, by decide⟩,⟨46461, by decide⟩,⟨46462, by decide⟩,⟨46463, by decide⟩,⟨46464, by decide⟩,⟨46465, by decide⟩,⟨46466, by decide⟩]
def part3 : List (Fin 77381) := [⟨46467, by decide⟩,⟨46468, by decide⟩,⟨46469, by decide⟩,⟨46470, by decide⟩,⟨46471, by decide⟩,⟨46472, by decide⟩,⟨46473, by decide⟩,⟨46474, by decide⟩,⟨46475, by decide⟩,⟨46476, by decide⟩,⟨46477, by decide⟩,⟨46478, by decide⟩,⟨46479, by decide⟩,⟨46480, by decide⟩,⟨46481, by decide⟩,⟨46482, by decide⟩]
def part4 : List (Fin 77381) := [⟨46483, by decide⟩,⟨46484, by decide⟩,⟨46485, by decide⟩,⟨46486, by decide⟩,⟨46487, by decide⟩,⟨46488, by decide⟩,⟨46489, by decide⟩,⟨46490, by decide⟩,⟨46491, by decide⟩,⟨46492, by decide⟩,⟨46493, by decide⟩,⟨46494, by decide⟩,⟨46495, by decide⟩,⟨46496, by decide⟩,⟨46497, by decide⟩,⟨46498, by decide⟩]
def part5 : List (Fin 77381) := [⟨46499, by decide⟩,⟨46500, by decide⟩,⟨46501, by decide⟩,⟨46502, by decide⟩,⟨46503, by decide⟩,⟨46504, by decide⟩,⟨46505, by decide⟩,⟨46506, by decide⟩,⟨46507, by decide⟩,⟨46508, by decide⟩,⟨46509, by decide⟩,⟨46510, by decide⟩,⟨46511, by decide⟩,⟨46512, by decide⟩,⟨46513, by decide⟩,⟨46514, by decide⟩]
def part6 : List (Fin 77381) := [⟨46515, by decide⟩,⟨46516, by decide⟩,⟨46517, by decide⟩,⟨46518, by decide⟩,⟨46519, by decide⟩,⟨46520, by decide⟩,⟨46521, by decide⟩,⟨46522, by decide⟩,⟨46523, by decide⟩,⟨46524, by decide⟩,⟨46525, by decide⟩,⟨46526, by decide⟩,⟨46527, by decide⟩,⟨46528, by decide⟩,⟨46529, by decide⟩,⟨46530, by decide⟩]
def part7 : List (Fin 77381) := [⟨46531, by decide⟩,⟨46532, by decide⟩,⟨46533, by decide⟩,⟨46534, by decide⟩,⟨46535, by decide⟩,⟨46536, by decide⟩,⟨46537, by decide⟩,⟨46538, by decide⟩,⟨46539, by decide⟩,⟨46540, by decide⟩,⟨46541, by decide⟩,⟨46542, by decide⟩,⟨46543, by decide⟩,⟨46544, by decide⟩,⟨46545, by decide⟩,⟨46546, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 46419 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 46419 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_46419

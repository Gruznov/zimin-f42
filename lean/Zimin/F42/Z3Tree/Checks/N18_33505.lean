import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_33505`: IDs 33505 … 33632

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 33505 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_33505
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨33505, by decide⟩,⟨33506, by decide⟩,⟨33507, by decide⟩,⟨33508, by decide⟩,⟨33509, by decide⟩,⟨33510, by decide⟩,⟨33511, by decide⟩,⟨33512, by decide⟩,⟨33513, by decide⟩,⟨33514, by decide⟩,⟨33515, by decide⟩,⟨33516, by decide⟩,⟨33517, by decide⟩,⟨33518, by decide⟩,⟨33519, by decide⟩,⟨33520, by decide⟩]
def part1 : List (Fin 77381) := [⟨33521, by decide⟩,⟨33522, by decide⟩,⟨33523, by decide⟩,⟨33524, by decide⟩,⟨33525, by decide⟩,⟨33526, by decide⟩,⟨33527, by decide⟩,⟨33528, by decide⟩,⟨33529, by decide⟩,⟨33530, by decide⟩,⟨33531, by decide⟩,⟨33532, by decide⟩,⟨33533, by decide⟩,⟨33534, by decide⟩,⟨33535, by decide⟩,⟨33536, by decide⟩]
def part2 : List (Fin 77381) := [⟨33537, by decide⟩,⟨33538, by decide⟩,⟨33539, by decide⟩,⟨33540, by decide⟩,⟨33541, by decide⟩,⟨33542, by decide⟩,⟨33543, by decide⟩,⟨33544, by decide⟩,⟨33545, by decide⟩,⟨33546, by decide⟩,⟨33547, by decide⟩,⟨33548, by decide⟩,⟨33549, by decide⟩,⟨33550, by decide⟩,⟨33551, by decide⟩,⟨33552, by decide⟩]
def part3 : List (Fin 77381) := [⟨33553, by decide⟩,⟨33554, by decide⟩,⟨33555, by decide⟩,⟨33556, by decide⟩,⟨33557, by decide⟩,⟨33558, by decide⟩,⟨33559, by decide⟩,⟨33560, by decide⟩,⟨33561, by decide⟩,⟨33562, by decide⟩,⟨33563, by decide⟩,⟨33564, by decide⟩,⟨33565, by decide⟩,⟨33566, by decide⟩,⟨33567, by decide⟩,⟨33568, by decide⟩]
def part4 : List (Fin 77381) := [⟨33569, by decide⟩,⟨33570, by decide⟩,⟨33571, by decide⟩,⟨33572, by decide⟩,⟨33573, by decide⟩,⟨33574, by decide⟩,⟨33575, by decide⟩,⟨33576, by decide⟩,⟨33577, by decide⟩,⟨33578, by decide⟩,⟨33579, by decide⟩,⟨33580, by decide⟩,⟨33581, by decide⟩,⟨33582, by decide⟩,⟨33583, by decide⟩,⟨33584, by decide⟩]
def part5 : List (Fin 77381) := [⟨33585, by decide⟩,⟨33586, by decide⟩,⟨33587, by decide⟩,⟨33588, by decide⟩,⟨33589, by decide⟩,⟨33590, by decide⟩,⟨33591, by decide⟩,⟨33592, by decide⟩,⟨33593, by decide⟩,⟨33594, by decide⟩,⟨33595, by decide⟩,⟨33596, by decide⟩,⟨33597, by decide⟩,⟨33598, by decide⟩,⟨33599, by decide⟩,⟨33600, by decide⟩]
def part6 : List (Fin 77381) := [⟨33601, by decide⟩,⟨33602, by decide⟩,⟨33603, by decide⟩,⟨33604, by decide⟩,⟨33605, by decide⟩,⟨33606, by decide⟩,⟨33607, by decide⟩,⟨33608, by decide⟩,⟨33609, by decide⟩,⟨33610, by decide⟩,⟨33611, by decide⟩,⟨33612, by decide⟩,⟨33613, by decide⟩,⟨33614, by decide⟩,⟨33615, by decide⟩,⟨33616, by decide⟩]
def part7 : List (Fin 77381) := [⟨33617, by decide⟩,⟨33618, by decide⟩,⟨33619, by decide⟩,⟨33620, by decide⟩,⟨33621, by decide⟩,⟨33622, by decide⟩,⟨33623, by decide⟩,⟨33624, by decide⟩,⟨33625, by decide⟩,⟨33626, by decide⟩,⟨33627, by decide⟩,⟨33628, by decide⟩,⟨33629, by decide⟩,⟨33630, by decide⟩,⟨33631, by decide⟩,⟨33632, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 33505 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 33505 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_33505

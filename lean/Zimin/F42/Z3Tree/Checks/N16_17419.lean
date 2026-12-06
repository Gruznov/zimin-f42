import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_17419`: IDs 17419 … 17546

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 17419 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_17419
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨17419, by decide⟩,⟨17420, by decide⟩,⟨17421, by decide⟩,⟨17422, by decide⟩,⟨17423, by decide⟩,⟨17424, by decide⟩,⟨17425, by decide⟩,⟨17426, by decide⟩,⟨17427, by decide⟩,⟨17428, by decide⟩,⟨17429, by decide⟩,⟨17430, by decide⟩,⟨17431, by decide⟩,⟨17432, by decide⟩,⟨17433, by decide⟩,⟨17434, by decide⟩]
def part1 : List (Fin 77381) := [⟨17435, by decide⟩,⟨17436, by decide⟩,⟨17437, by decide⟩,⟨17438, by decide⟩,⟨17439, by decide⟩,⟨17440, by decide⟩,⟨17441, by decide⟩,⟨17442, by decide⟩,⟨17443, by decide⟩,⟨17444, by decide⟩,⟨17445, by decide⟩,⟨17446, by decide⟩,⟨17447, by decide⟩,⟨17448, by decide⟩,⟨17449, by decide⟩,⟨17450, by decide⟩]
def part2 : List (Fin 77381) := [⟨17451, by decide⟩,⟨17452, by decide⟩,⟨17453, by decide⟩,⟨17454, by decide⟩,⟨17455, by decide⟩,⟨17456, by decide⟩,⟨17457, by decide⟩,⟨17458, by decide⟩,⟨17459, by decide⟩,⟨17460, by decide⟩,⟨17461, by decide⟩,⟨17462, by decide⟩,⟨17463, by decide⟩,⟨17464, by decide⟩,⟨17465, by decide⟩,⟨17466, by decide⟩]
def part3 : List (Fin 77381) := [⟨17467, by decide⟩,⟨17468, by decide⟩,⟨17469, by decide⟩,⟨17470, by decide⟩,⟨17471, by decide⟩,⟨17472, by decide⟩,⟨17473, by decide⟩,⟨17474, by decide⟩,⟨17475, by decide⟩,⟨17476, by decide⟩,⟨17477, by decide⟩,⟨17478, by decide⟩,⟨17479, by decide⟩,⟨17480, by decide⟩,⟨17481, by decide⟩,⟨17482, by decide⟩]
def part4 : List (Fin 77381) := [⟨17483, by decide⟩,⟨17484, by decide⟩,⟨17485, by decide⟩,⟨17486, by decide⟩,⟨17487, by decide⟩,⟨17488, by decide⟩,⟨17489, by decide⟩,⟨17490, by decide⟩,⟨17491, by decide⟩,⟨17492, by decide⟩,⟨17493, by decide⟩,⟨17494, by decide⟩,⟨17495, by decide⟩,⟨17496, by decide⟩,⟨17497, by decide⟩,⟨17498, by decide⟩]
def part5 : List (Fin 77381) := [⟨17499, by decide⟩,⟨17500, by decide⟩,⟨17501, by decide⟩,⟨17502, by decide⟩,⟨17503, by decide⟩,⟨17504, by decide⟩,⟨17505, by decide⟩,⟨17506, by decide⟩,⟨17507, by decide⟩,⟨17508, by decide⟩,⟨17509, by decide⟩,⟨17510, by decide⟩,⟨17511, by decide⟩,⟨17512, by decide⟩,⟨17513, by decide⟩,⟨17514, by decide⟩]
def part6 : List (Fin 77381) := [⟨17515, by decide⟩,⟨17516, by decide⟩,⟨17517, by decide⟩,⟨17518, by decide⟩,⟨17519, by decide⟩,⟨17520, by decide⟩,⟨17521, by decide⟩,⟨17522, by decide⟩,⟨17523, by decide⟩,⟨17524, by decide⟩,⟨17525, by decide⟩,⟨17526, by decide⟩,⟨17527, by decide⟩,⟨17528, by decide⟩,⟨17529, by decide⟩,⟨17530, by decide⟩]
def part7 : List (Fin 77381) := [⟨17531, by decide⟩,⟨17532, by decide⟩,⟨17533, by decide⟩,⟨17534, by decide⟩,⟨17535, by decide⟩,⟨17536, by decide⟩,⟨17537, by decide⟩,⟨17538, by decide⟩,⟨17539, by decide⟩,⟨17540, by decide⟩,⟨17541, by decide⟩,⟨17542, by decide⟩,⟨17543, by decide⟩,⟨17544, by decide⟩,⟨17545, by decide⟩,⟨17546, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 17419 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 17419 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_17419

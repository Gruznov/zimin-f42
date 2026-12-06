import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_27497`: IDs 27497 … 27624

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 27497 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_27497
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨27497, by decide⟩,⟨27498, by decide⟩,⟨27499, by decide⟩,⟨27500, by decide⟩,⟨27501, by decide⟩,⟨27502, by decide⟩,⟨27503, by decide⟩,⟨27504, by decide⟩,⟨27505, by decide⟩,⟨27506, by decide⟩,⟨27507, by decide⟩,⟨27508, by decide⟩,⟨27509, by decide⟩,⟨27510, by decide⟩,⟨27511, by decide⟩,⟨27512, by decide⟩]
def part1 : List (Fin 77381) := [⟨27513, by decide⟩,⟨27514, by decide⟩,⟨27515, by decide⟩,⟨27516, by decide⟩,⟨27517, by decide⟩,⟨27518, by decide⟩,⟨27519, by decide⟩,⟨27520, by decide⟩,⟨27521, by decide⟩,⟨27522, by decide⟩,⟨27523, by decide⟩,⟨27524, by decide⟩,⟨27525, by decide⟩,⟨27526, by decide⟩,⟨27527, by decide⟩,⟨27528, by decide⟩]
def part2 : List (Fin 77381) := [⟨27529, by decide⟩,⟨27530, by decide⟩,⟨27531, by decide⟩,⟨27532, by decide⟩,⟨27533, by decide⟩,⟨27534, by decide⟩,⟨27535, by decide⟩,⟨27536, by decide⟩,⟨27537, by decide⟩,⟨27538, by decide⟩,⟨27539, by decide⟩,⟨27540, by decide⟩,⟨27541, by decide⟩,⟨27542, by decide⟩,⟨27543, by decide⟩,⟨27544, by decide⟩]
def part3 : List (Fin 77381) := [⟨27545, by decide⟩,⟨27546, by decide⟩,⟨27547, by decide⟩,⟨27548, by decide⟩,⟨27549, by decide⟩,⟨27550, by decide⟩,⟨27551, by decide⟩,⟨27552, by decide⟩,⟨27553, by decide⟩,⟨27554, by decide⟩,⟨27555, by decide⟩,⟨27556, by decide⟩,⟨27557, by decide⟩,⟨27558, by decide⟩,⟨27559, by decide⟩,⟨27560, by decide⟩]
def part4 : List (Fin 77381) := [⟨27561, by decide⟩,⟨27562, by decide⟩,⟨27563, by decide⟩,⟨27564, by decide⟩,⟨27565, by decide⟩,⟨27566, by decide⟩,⟨27567, by decide⟩,⟨27568, by decide⟩,⟨27569, by decide⟩,⟨27570, by decide⟩,⟨27571, by decide⟩,⟨27572, by decide⟩,⟨27573, by decide⟩,⟨27574, by decide⟩,⟨27575, by decide⟩,⟨27576, by decide⟩]
def part5 : List (Fin 77381) := [⟨27577, by decide⟩,⟨27578, by decide⟩,⟨27579, by decide⟩,⟨27580, by decide⟩,⟨27581, by decide⟩,⟨27582, by decide⟩,⟨27583, by decide⟩,⟨27584, by decide⟩,⟨27585, by decide⟩,⟨27586, by decide⟩,⟨27587, by decide⟩,⟨27588, by decide⟩,⟨27589, by decide⟩,⟨27590, by decide⟩,⟨27591, by decide⟩,⟨27592, by decide⟩]
def part6 : List (Fin 77381) := [⟨27593, by decide⟩,⟨27594, by decide⟩,⟨27595, by decide⟩,⟨27596, by decide⟩,⟨27597, by decide⟩,⟨27598, by decide⟩,⟨27599, by decide⟩,⟨27600, by decide⟩,⟨27601, by decide⟩,⟨27602, by decide⟩,⟨27603, by decide⟩,⟨27604, by decide⟩,⟨27605, by decide⟩,⟨27606, by decide⟩,⟨27607, by decide⟩,⟨27608, by decide⟩]
def part7 : List (Fin 77381) := [⟨27609, by decide⟩,⟨27610, by decide⟩,⟨27611, by decide⟩,⟨27612, by decide⟩,⟨27613, by decide⟩,⟨27614, by decide⟩,⟨27615, by decide⟩,⟨27616, by decide⟩,⟨27617, by decide⟩,⟨27618, by decide⟩,⟨27619, by decide⟩,⟨27620, by decide⟩,⟨27621, by decide⟩,⟨27622, by decide⟩,⟨27623, by decide⟩,⟨27624, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 27497 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 27497 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_27497

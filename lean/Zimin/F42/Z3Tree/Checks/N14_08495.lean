import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_08495`: IDs 8495 … 8622

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 8495 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_08495
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨8495, by decide⟩,⟨8496, by decide⟩,⟨8497, by decide⟩,⟨8498, by decide⟩,⟨8499, by decide⟩,⟨8500, by decide⟩,⟨8501, by decide⟩,⟨8502, by decide⟩,⟨8503, by decide⟩,⟨8504, by decide⟩,⟨8505, by decide⟩,⟨8506, by decide⟩,⟨8507, by decide⟩,⟨8508, by decide⟩,⟨8509, by decide⟩,⟨8510, by decide⟩]
def part1 : List (Fin 77381) := [⟨8511, by decide⟩,⟨8512, by decide⟩,⟨8513, by decide⟩,⟨8514, by decide⟩,⟨8515, by decide⟩,⟨8516, by decide⟩,⟨8517, by decide⟩,⟨8518, by decide⟩,⟨8519, by decide⟩,⟨8520, by decide⟩,⟨8521, by decide⟩,⟨8522, by decide⟩,⟨8523, by decide⟩,⟨8524, by decide⟩,⟨8525, by decide⟩,⟨8526, by decide⟩]
def part2 : List (Fin 77381) := [⟨8527, by decide⟩,⟨8528, by decide⟩,⟨8529, by decide⟩,⟨8530, by decide⟩,⟨8531, by decide⟩,⟨8532, by decide⟩,⟨8533, by decide⟩,⟨8534, by decide⟩,⟨8535, by decide⟩,⟨8536, by decide⟩,⟨8537, by decide⟩,⟨8538, by decide⟩,⟨8539, by decide⟩,⟨8540, by decide⟩,⟨8541, by decide⟩,⟨8542, by decide⟩]
def part3 : List (Fin 77381) := [⟨8543, by decide⟩,⟨8544, by decide⟩,⟨8545, by decide⟩,⟨8546, by decide⟩,⟨8547, by decide⟩,⟨8548, by decide⟩,⟨8549, by decide⟩,⟨8550, by decide⟩,⟨8551, by decide⟩,⟨8552, by decide⟩,⟨8553, by decide⟩,⟨8554, by decide⟩,⟨8555, by decide⟩,⟨8556, by decide⟩,⟨8557, by decide⟩,⟨8558, by decide⟩]
def part4 : List (Fin 77381) := [⟨8559, by decide⟩,⟨8560, by decide⟩,⟨8561, by decide⟩,⟨8562, by decide⟩,⟨8563, by decide⟩,⟨8564, by decide⟩,⟨8565, by decide⟩,⟨8566, by decide⟩,⟨8567, by decide⟩,⟨8568, by decide⟩,⟨8569, by decide⟩,⟨8570, by decide⟩,⟨8571, by decide⟩,⟨8572, by decide⟩,⟨8573, by decide⟩,⟨8574, by decide⟩]
def part5 : List (Fin 77381) := [⟨8575, by decide⟩,⟨8576, by decide⟩,⟨8577, by decide⟩,⟨8578, by decide⟩,⟨8579, by decide⟩,⟨8580, by decide⟩,⟨8581, by decide⟩,⟨8582, by decide⟩,⟨8583, by decide⟩,⟨8584, by decide⟩,⟨8585, by decide⟩,⟨8586, by decide⟩,⟨8587, by decide⟩,⟨8588, by decide⟩,⟨8589, by decide⟩,⟨8590, by decide⟩]
def part6 : List (Fin 77381) := [⟨8591, by decide⟩,⟨8592, by decide⟩,⟨8593, by decide⟩,⟨8594, by decide⟩,⟨8595, by decide⟩,⟨8596, by decide⟩,⟨8597, by decide⟩,⟨8598, by decide⟩,⟨8599, by decide⟩,⟨8600, by decide⟩,⟨8601, by decide⟩,⟨8602, by decide⟩,⟨8603, by decide⟩,⟨8604, by decide⟩,⟨8605, by decide⟩,⟨8606, by decide⟩]
def part7 : List (Fin 77381) := [⟨8607, by decide⟩,⟨8608, by decide⟩,⟨8609, by decide⟩,⟨8610, by decide⟩,⟨8611, by decide⟩,⟨8612, by decide⟩,⟨8613, by decide⟩,⟨8614, by decide⟩,⟨8615, by decide⟩,⟨8616, by decide⟩,⟨8617, by decide⟩,⟨8618, by decide⟩,⟨8619, by decide⟩,⟨8620, by decide⟩,⟨8621, by decide⟩,⟨8622, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 8495 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 8495 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_08495

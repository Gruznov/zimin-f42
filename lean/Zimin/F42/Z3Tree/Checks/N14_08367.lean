import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_08367`: IDs 8367 … 8494

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 8367 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_08367
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨8367, by decide⟩,⟨8368, by decide⟩,⟨8369, by decide⟩,⟨8370, by decide⟩,⟨8371, by decide⟩,⟨8372, by decide⟩,⟨8373, by decide⟩,⟨8374, by decide⟩,⟨8375, by decide⟩,⟨8376, by decide⟩,⟨8377, by decide⟩,⟨8378, by decide⟩,⟨8379, by decide⟩,⟨8380, by decide⟩,⟨8381, by decide⟩,⟨8382, by decide⟩]
def part1 : List (Fin 77381) := [⟨8383, by decide⟩,⟨8384, by decide⟩,⟨8385, by decide⟩,⟨8386, by decide⟩,⟨8387, by decide⟩,⟨8388, by decide⟩,⟨8389, by decide⟩,⟨8390, by decide⟩,⟨8391, by decide⟩,⟨8392, by decide⟩,⟨8393, by decide⟩,⟨8394, by decide⟩,⟨8395, by decide⟩,⟨8396, by decide⟩,⟨8397, by decide⟩,⟨8398, by decide⟩]
def part2 : List (Fin 77381) := [⟨8399, by decide⟩,⟨8400, by decide⟩,⟨8401, by decide⟩,⟨8402, by decide⟩,⟨8403, by decide⟩,⟨8404, by decide⟩,⟨8405, by decide⟩,⟨8406, by decide⟩,⟨8407, by decide⟩,⟨8408, by decide⟩,⟨8409, by decide⟩,⟨8410, by decide⟩,⟨8411, by decide⟩,⟨8412, by decide⟩,⟨8413, by decide⟩,⟨8414, by decide⟩]
def part3 : List (Fin 77381) := [⟨8415, by decide⟩,⟨8416, by decide⟩,⟨8417, by decide⟩,⟨8418, by decide⟩,⟨8419, by decide⟩,⟨8420, by decide⟩,⟨8421, by decide⟩,⟨8422, by decide⟩,⟨8423, by decide⟩,⟨8424, by decide⟩,⟨8425, by decide⟩,⟨8426, by decide⟩,⟨8427, by decide⟩,⟨8428, by decide⟩,⟨8429, by decide⟩,⟨8430, by decide⟩]
def part4 : List (Fin 77381) := [⟨8431, by decide⟩,⟨8432, by decide⟩,⟨8433, by decide⟩,⟨8434, by decide⟩,⟨8435, by decide⟩,⟨8436, by decide⟩,⟨8437, by decide⟩,⟨8438, by decide⟩,⟨8439, by decide⟩,⟨8440, by decide⟩,⟨8441, by decide⟩,⟨8442, by decide⟩,⟨8443, by decide⟩,⟨8444, by decide⟩,⟨8445, by decide⟩,⟨8446, by decide⟩]
def part5 : List (Fin 77381) := [⟨8447, by decide⟩,⟨8448, by decide⟩,⟨8449, by decide⟩,⟨8450, by decide⟩,⟨8451, by decide⟩,⟨8452, by decide⟩,⟨8453, by decide⟩,⟨8454, by decide⟩,⟨8455, by decide⟩,⟨8456, by decide⟩,⟨8457, by decide⟩,⟨8458, by decide⟩,⟨8459, by decide⟩,⟨8460, by decide⟩,⟨8461, by decide⟩,⟨8462, by decide⟩]
def part6 : List (Fin 77381) := [⟨8463, by decide⟩,⟨8464, by decide⟩,⟨8465, by decide⟩,⟨8466, by decide⟩,⟨8467, by decide⟩,⟨8468, by decide⟩,⟨8469, by decide⟩,⟨8470, by decide⟩,⟨8471, by decide⟩,⟨8472, by decide⟩,⟨8473, by decide⟩,⟨8474, by decide⟩,⟨8475, by decide⟩,⟨8476, by decide⟩,⟨8477, by decide⟩,⟨8478, by decide⟩]
def part7 : List (Fin 77381) := [⟨8479, by decide⟩,⟨8480, by decide⟩,⟨8481, by decide⟩,⟨8482, by decide⟩,⟨8483, by decide⟩,⟨8484, by decide⟩,⟨8485, by decide⟩,⟨8486, by decide⟩,⟨8487, by decide⟩,⟨8488, by decide⟩,⟨8489, by decide⟩,⟨8490, by decide⟩,⟨8491, by decide⟩,⟨8492, by decide⟩,⟨8493, by decide⟩,⟨8494, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 8367 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 8367 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_08367

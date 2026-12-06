import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_63427`: IDs 63427 … 63554

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 63427 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_63427
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨63427, by decide⟩,⟨63428, by decide⟩,⟨63429, by decide⟩,⟨63430, by decide⟩,⟨63431, by decide⟩,⟨63432, by decide⟩,⟨63433, by decide⟩,⟨63434, by decide⟩,⟨63435, by decide⟩,⟨63436, by decide⟩,⟨63437, by decide⟩,⟨63438, by decide⟩,⟨63439, by decide⟩,⟨63440, by decide⟩,⟨63441, by decide⟩,⟨63442, by decide⟩]
def part1 : List (Fin 77381) := [⟨63443, by decide⟩,⟨63444, by decide⟩,⟨63445, by decide⟩,⟨63446, by decide⟩,⟨63447, by decide⟩,⟨63448, by decide⟩,⟨63449, by decide⟩,⟨63450, by decide⟩,⟨63451, by decide⟩,⟨63452, by decide⟩,⟨63453, by decide⟩,⟨63454, by decide⟩,⟨63455, by decide⟩,⟨63456, by decide⟩,⟨63457, by decide⟩,⟨63458, by decide⟩]
def part2 : List (Fin 77381) := [⟨63459, by decide⟩,⟨63460, by decide⟩,⟨63461, by decide⟩,⟨63462, by decide⟩,⟨63463, by decide⟩,⟨63464, by decide⟩,⟨63465, by decide⟩,⟨63466, by decide⟩,⟨63467, by decide⟩,⟨63468, by decide⟩,⟨63469, by decide⟩,⟨63470, by decide⟩,⟨63471, by decide⟩,⟨63472, by decide⟩,⟨63473, by decide⟩,⟨63474, by decide⟩]
def part3 : List (Fin 77381) := [⟨63475, by decide⟩,⟨63476, by decide⟩,⟨63477, by decide⟩,⟨63478, by decide⟩,⟨63479, by decide⟩,⟨63480, by decide⟩,⟨63481, by decide⟩,⟨63482, by decide⟩,⟨63483, by decide⟩,⟨63484, by decide⟩,⟨63485, by decide⟩,⟨63486, by decide⟩,⟨63487, by decide⟩,⟨63488, by decide⟩,⟨63489, by decide⟩,⟨63490, by decide⟩]
def part4 : List (Fin 77381) := [⟨63491, by decide⟩,⟨63492, by decide⟩,⟨63493, by decide⟩,⟨63494, by decide⟩,⟨63495, by decide⟩,⟨63496, by decide⟩,⟨63497, by decide⟩,⟨63498, by decide⟩,⟨63499, by decide⟩,⟨63500, by decide⟩,⟨63501, by decide⟩,⟨63502, by decide⟩,⟨63503, by decide⟩,⟨63504, by decide⟩,⟨63505, by decide⟩,⟨63506, by decide⟩]
def part5 : List (Fin 77381) := [⟨63507, by decide⟩,⟨63508, by decide⟩,⟨63509, by decide⟩,⟨63510, by decide⟩,⟨63511, by decide⟩,⟨63512, by decide⟩,⟨63513, by decide⟩,⟨63514, by decide⟩,⟨63515, by decide⟩,⟨63516, by decide⟩,⟨63517, by decide⟩,⟨63518, by decide⟩,⟨63519, by decide⟩,⟨63520, by decide⟩,⟨63521, by decide⟩,⟨63522, by decide⟩]
def part6 : List (Fin 77381) := [⟨63523, by decide⟩,⟨63524, by decide⟩,⟨63525, by decide⟩,⟨63526, by decide⟩,⟨63527, by decide⟩,⟨63528, by decide⟩,⟨63529, by decide⟩,⟨63530, by decide⟩,⟨63531, by decide⟩,⟨63532, by decide⟩,⟨63533, by decide⟩,⟨63534, by decide⟩,⟨63535, by decide⟩,⟨63536, by decide⟩,⟨63537, by decide⟩,⟨63538, by decide⟩]
def part7 : List (Fin 77381) := [⟨63539, by decide⟩,⟨63540, by decide⟩,⟨63541, by decide⟩,⟨63542, by decide⟩,⟨63543, by decide⟩,⟨63544, by decide⟩,⟨63545, by decide⟩,⟨63546, by decide⟩,⟨63547, by decide⟩,⟨63548, by decide⟩,⟨63549, by decide⟩,⟨63550, by decide⟩,⟨63551, by decide⟩,⟨63552, by decide⟩,⟨63553, by decide⟩,⟨63554, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 63427 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 63427 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_63427

import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_29409`: IDs 29409 … 29536

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 29409 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_29409
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨29409, by decide⟩,⟨29410, by decide⟩,⟨29411, by decide⟩,⟨29412, by decide⟩,⟨29413, by decide⟩,⟨29414, by decide⟩,⟨29415, by decide⟩,⟨29416, by decide⟩,⟨29417, by decide⟩,⟨29418, by decide⟩,⟨29419, by decide⟩,⟨29420, by decide⟩,⟨29421, by decide⟩,⟨29422, by decide⟩,⟨29423, by decide⟩,⟨29424, by decide⟩]
def part1 : List (Fin 77381) := [⟨29425, by decide⟩,⟨29426, by decide⟩,⟨29427, by decide⟩,⟨29428, by decide⟩,⟨29429, by decide⟩,⟨29430, by decide⟩,⟨29431, by decide⟩,⟨29432, by decide⟩,⟨29433, by decide⟩,⟨29434, by decide⟩,⟨29435, by decide⟩,⟨29436, by decide⟩,⟨29437, by decide⟩,⟨29438, by decide⟩,⟨29439, by decide⟩,⟨29440, by decide⟩]
def part2 : List (Fin 77381) := [⟨29441, by decide⟩,⟨29442, by decide⟩,⟨29443, by decide⟩,⟨29444, by decide⟩,⟨29445, by decide⟩,⟨29446, by decide⟩,⟨29447, by decide⟩,⟨29448, by decide⟩,⟨29449, by decide⟩,⟨29450, by decide⟩,⟨29451, by decide⟩,⟨29452, by decide⟩,⟨29453, by decide⟩,⟨29454, by decide⟩,⟨29455, by decide⟩,⟨29456, by decide⟩]
def part3 : List (Fin 77381) := [⟨29457, by decide⟩,⟨29458, by decide⟩,⟨29459, by decide⟩,⟨29460, by decide⟩,⟨29461, by decide⟩,⟨29462, by decide⟩,⟨29463, by decide⟩,⟨29464, by decide⟩,⟨29465, by decide⟩,⟨29466, by decide⟩,⟨29467, by decide⟩,⟨29468, by decide⟩,⟨29469, by decide⟩,⟨29470, by decide⟩,⟨29471, by decide⟩,⟨29472, by decide⟩]
def part4 : List (Fin 77381) := [⟨29473, by decide⟩,⟨29474, by decide⟩,⟨29475, by decide⟩,⟨29476, by decide⟩,⟨29477, by decide⟩,⟨29478, by decide⟩,⟨29479, by decide⟩,⟨29480, by decide⟩,⟨29481, by decide⟩,⟨29482, by decide⟩,⟨29483, by decide⟩,⟨29484, by decide⟩,⟨29485, by decide⟩,⟨29486, by decide⟩,⟨29487, by decide⟩,⟨29488, by decide⟩]
def part5 : List (Fin 77381) := [⟨29489, by decide⟩,⟨29490, by decide⟩,⟨29491, by decide⟩,⟨29492, by decide⟩,⟨29493, by decide⟩,⟨29494, by decide⟩,⟨29495, by decide⟩,⟨29496, by decide⟩,⟨29497, by decide⟩,⟨29498, by decide⟩,⟨29499, by decide⟩,⟨29500, by decide⟩,⟨29501, by decide⟩,⟨29502, by decide⟩,⟨29503, by decide⟩,⟨29504, by decide⟩]
def part6 : List (Fin 77381) := [⟨29505, by decide⟩,⟨29506, by decide⟩,⟨29507, by decide⟩,⟨29508, by decide⟩,⟨29509, by decide⟩,⟨29510, by decide⟩,⟨29511, by decide⟩,⟨29512, by decide⟩,⟨29513, by decide⟩,⟨29514, by decide⟩,⟨29515, by decide⟩,⟨29516, by decide⟩,⟨29517, by decide⟩,⟨29518, by decide⟩,⟨29519, by decide⟩,⟨29520, by decide⟩]
def part7 : List (Fin 77381) := [⟨29521, by decide⟩,⟨29522, by decide⟩,⟨29523, by decide⟩,⟨29524, by decide⟩,⟨29525, by decide⟩,⟨29526, by decide⟩,⟨29527, by decide⟩,⟨29528, by decide⟩,⟨29529, by decide⟩,⟨29530, by decide⟩,⟨29531, by decide⟩,⟨29532, by decide⟩,⟨29533, by decide⟩,⟨29534, by decide⟩,⟨29535, by decide⟩,⟨29536, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 29409 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 29409 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_29409

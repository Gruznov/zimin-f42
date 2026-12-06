import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_73415`: IDs 73415 … 73542

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 73415 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_73415
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨73415, by decide⟩,⟨73416, by decide⟩,⟨73417, by decide⟩,⟨73418, by decide⟩,⟨73419, by decide⟩,⟨73420, by decide⟩,⟨73421, by decide⟩,⟨73422, by decide⟩,⟨73423, by decide⟩,⟨73424, by decide⟩,⟨73425, by decide⟩,⟨73426, by decide⟩,⟨73427, by decide⟩,⟨73428, by decide⟩,⟨73429, by decide⟩,⟨73430, by decide⟩]
def part1 : List (Fin 77381) := [⟨73431, by decide⟩,⟨73432, by decide⟩,⟨73433, by decide⟩,⟨73434, by decide⟩,⟨73435, by decide⟩,⟨73436, by decide⟩,⟨73437, by decide⟩,⟨73438, by decide⟩,⟨73439, by decide⟩,⟨73440, by decide⟩,⟨73441, by decide⟩,⟨73442, by decide⟩,⟨73443, by decide⟩,⟨73444, by decide⟩,⟨73445, by decide⟩,⟨73446, by decide⟩]
def part2 : List (Fin 77381) := [⟨73447, by decide⟩,⟨73448, by decide⟩,⟨73449, by decide⟩,⟨73450, by decide⟩,⟨73451, by decide⟩,⟨73452, by decide⟩,⟨73453, by decide⟩,⟨73454, by decide⟩,⟨73455, by decide⟩,⟨73456, by decide⟩,⟨73457, by decide⟩,⟨73458, by decide⟩,⟨73459, by decide⟩,⟨73460, by decide⟩,⟨73461, by decide⟩,⟨73462, by decide⟩]
def part3 : List (Fin 77381) := [⟨73463, by decide⟩,⟨73464, by decide⟩,⟨73465, by decide⟩,⟨73466, by decide⟩,⟨73467, by decide⟩,⟨73468, by decide⟩,⟨73469, by decide⟩,⟨73470, by decide⟩,⟨73471, by decide⟩,⟨73472, by decide⟩,⟨73473, by decide⟩,⟨73474, by decide⟩,⟨73475, by decide⟩,⟨73476, by decide⟩,⟨73477, by decide⟩,⟨73478, by decide⟩]
def part4 : List (Fin 77381) := [⟨73479, by decide⟩,⟨73480, by decide⟩,⟨73481, by decide⟩,⟨73482, by decide⟩,⟨73483, by decide⟩,⟨73484, by decide⟩,⟨73485, by decide⟩,⟨73486, by decide⟩,⟨73487, by decide⟩,⟨73488, by decide⟩,⟨73489, by decide⟩,⟨73490, by decide⟩,⟨73491, by decide⟩,⟨73492, by decide⟩,⟨73493, by decide⟩,⟨73494, by decide⟩]
def part5 : List (Fin 77381) := [⟨73495, by decide⟩,⟨73496, by decide⟩,⟨73497, by decide⟩,⟨73498, by decide⟩,⟨73499, by decide⟩,⟨73500, by decide⟩,⟨73501, by decide⟩,⟨73502, by decide⟩,⟨73503, by decide⟩,⟨73504, by decide⟩,⟨73505, by decide⟩,⟨73506, by decide⟩,⟨73507, by decide⟩,⟨73508, by decide⟩,⟨73509, by decide⟩,⟨73510, by decide⟩]
def part6 : List (Fin 77381) := [⟨73511, by decide⟩,⟨73512, by decide⟩,⟨73513, by decide⟩,⟨73514, by decide⟩,⟨73515, by decide⟩,⟨73516, by decide⟩,⟨73517, by decide⟩,⟨73518, by decide⟩,⟨73519, by decide⟩,⟨73520, by decide⟩,⟨73521, by decide⟩,⟨73522, by decide⟩,⟨73523, by decide⟩,⟨73524, by decide⟩,⟨73525, by decide⟩,⟨73526, by decide⟩]
def part7 : List (Fin 77381) := [⟨73527, by decide⟩,⟨73528, by decide⟩,⟨73529, by decide⟩,⟨73530, by decide⟩,⟨73531, by decide⟩,⟨73532, by decide⟩,⟨73533, by decide⟩,⟨73534, by decide⟩,⟨73535, by decide⟩,⟨73536, by decide⟩,⟨73537, by decide⟩,⟨73538, by decide⟩,⟨73539, by decide⟩,⟨73540, by decide⟩,⟨73541, by decide⟩,⟨73542, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 73415 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 73415 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_73415

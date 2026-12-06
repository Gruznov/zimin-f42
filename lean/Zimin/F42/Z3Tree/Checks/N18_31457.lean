import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_31457`: IDs 31457 … 31584

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 31457 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_31457
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨31457, by decide⟩,⟨31458, by decide⟩,⟨31459, by decide⟩,⟨31460, by decide⟩,⟨31461, by decide⟩,⟨31462, by decide⟩,⟨31463, by decide⟩,⟨31464, by decide⟩,⟨31465, by decide⟩,⟨31466, by decide⟩,⟨31467, by decide⟩,⟨31468, by decide⟩,⟨31469, by decide⟩,⟨31470, by decide⟩,⟨31471, by decide⟩,⟨31472, by decide⟩]
def part1 : List (Fin 77381) := [⟨31473, by decide⟩,⟨31474, by decide⟩,⟨31475, by decide⟩,⟨31476, by decide⟩,⟨31477, by decide⟩,⟨31478, by decide⟩,⟨31479, by decide⟩,⟨31480, by decide⟩,⟨31481, by decide⟩,⟨31482, by decide⟩,⟨31483, by decide⟩,⟨31484, by decide⟩,⟨31485, by decide⟩,⟨31486, by decide⟩,⟨31487, by decide⟩,⟨31488, by decide⟩]
def part2 : List (Fin 77381) := [⟨31489, by decide⟩,⟨31490, by decide⟩,⟨31491, by decide⟩,⟨31492, by decide⟩,⟨31493, by decide⟩,⟨31494, by decide⟩,⟨31495, by decide⟩,⟨31496, by decide⟩,⟨31497, by decide⟩,⟨31498, by decide⟩,⟨31499, by decide⟩,⟨31500, by decide⟩,⟨31501, by decide⟩,⟨31502, by decide⟩,⟨31503, by decide⟩,⟨31504, by decide⟩]
def part3 : List (Fin 77381) := [⟨31505, by decide⟩,⟨31506, by decide⟩,⟨31507, by decide⟩,⟨31508, by decide⟩,⟨31509, by decide⟩,⟨31510, by decide⟩,⟨31511, by decide⟩,⟨31512, by decide⟩,⟨31513, by decide⟩,⟨31514, by decide⟩,⟨31515, by decide⟩,⟨31516, by decide⟩,⟨31517, by decide⟩,⟨31518, by decide⟩,⟨31519, by decide⟩,⟨31520, by decide⟩]
def part4 : List (Fin 77381) := [⟨31521, by decide⟩,⟨31522, by decide⟩,⟨31523, by decide⟩,⟨31524, by decide⟩,⟨31525, by decide⟩,⟨31526, by decide⟩,⟨31527, by decide⟩,⟨31528, by decide⟩,⟨31529, by decide⟩,⟨31530, by decide⟩,⟨31531, by decide⟩,⟨31532, by decide⟩,⟨31533, by decide⟩,⟨31534, by decide⟩,⟨31535, by decide⟩,⟨31536, by decide⟩]
def part5 : List (Fin 77381) := [⟨31537, by decide⟩,⟨31538, by decide⟩,⟨31539, by decide⟩,⟨31540, by decide⟩,⟨31541, by decide⟩,⟨31542, by decide⟩,⟨31543, by decide⟩,⟨31544, by decide⟩,⟨31545, by decide⟩,⟨31546, by decide⟩,⟨31547, by decide⟩,⟨31548, by decide⟩,⟨31549, by decide⟩,⟨31550, by decide⟩,⟨31551, by decide⟩,⟨31552, by decide⟩]
def part6 : List (Fin 77381) := [⟨31553, by decide⟩,⟨31554, by decide⟩,⟨31555, by decide⟩,⟨31556, by decide⟩,⟨31557, by decide⟩,⟨31558, by decide⟩,⟨31559, by decide⟩,⟨31560, by decide⟩,⟨31561, by decide⟩,⟨31562, by decide⟩,⟨31563, by decide⟩,⟨31564, by decide⟩,⟨31565, by decide⟩,⟨31566, by decide⟩,⟨31567, by decide⟩,⟨31568, by decide⟩]
def part7 : List (Fin 77381) := [⟨31569, by decide⟩,⟨31570, by decide⟩,⟨31571, by decide⟩,⟨31572, by decide⟩,⟨31573, by decide⟩,⟨31574, by decide⟩,⟨31575, by decide⟩,⟨31576, by decide⟩,⟨31577, by decide⟩,⟨31578, by decide⟩,⟨31579, by decide⟩,⟨31580, by decide⟩,⟨31581, by decide⟩,⟨31582, by decide⟩,⟨31583, by decide⟩,⟨31584, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 31457 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 31457 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_31457

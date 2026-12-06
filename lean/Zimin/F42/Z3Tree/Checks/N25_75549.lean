import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N25_75549`: IDs 75549 … 75676

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 75549 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N25_75549
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨75549, by decide⟩,⟨75550, by decide⟩,⟨75551, by decide⟩,⟨75552, by decide⟩,⟨75553, by decide⟩,⟨75554, by decide⟩,⟨75555, by decide⟩,⟨75556, by decide⟩,⟨75557, by decide⟩,⟨75558, by decide⟩,⟨75559, by decide⟩,⟨75560, by decide⟩,⟨75561, by decide⟩,⟨75562, by decide⟩,⟨75563, by decide⟩,⟨75564, by decide⟩]
def part1 : List (Fin 77381) := [⟨75565, by decide⟩,⟨75566, by decide⟩,⟨75567, by decide⟩,⟨75568, by decide⟩,⟨75569, by decide⟩,⟨75570, by decide⟩,⟨75571, by decide⟩,⟨75572, by decide⟩,⟨75573, by decide⟩,⟨75574, by decide⟩,⟨75575, by decide⟩,⟨75576, by decide⟩,⟨75577, by decide⟩,⟨75578, by decide⟩,⟨75579, by decide⟩,⟨75580, by decide⟩]
def part2 : List (Fin 77381) := [⟨75581, by decide⟩,⟨75582, by decide⟩,⟨75583, by decide⟩,⟨75584, by decide⟩,⟨75585, by decide⟩,⟨75586, by decide⟩,⟨75587, by decide⟩,⟨75588, by decide⟩,⟨75589, by decide⟩,⟨75590, by decide⟩,⟨75591, by decide⟩,⟨75592, by decide⟩,⟨75593, by decide⟩,⟨75594, by decide⟩,⟨75595, by decide⟩,⟨75596, by decide⟩]
def part3 : List (Fin 77381) := [⟨75597, by decide⟩,⟨75598, by decide⟩,⟨75599, by decide⟩,⟨75600, by decide⟩,⟨75601, by decide⟩,⟨75602, by decide⟩,⟨75603, by decide⟩,⟨75604, by decide⟩,⟨75605, by decide⟩,⟨75606, by decide⟩,⟨75607, by decide⟩,⟨75608, by decide⟩,⟨75609, by decide⟩,⟨75610, by decide⟩,⟨75611, by decide⟩,⟨75612, by decide⟩]
def part4 : List (Fin 77381) := [⟨75613, by decide⟩,⟨75614, by decide⟩,⟨75615, by decide⟩,⟨75616, by decide⟩,⟨75617, by decide⟩,⟨75618, by decide⟩,⟨75619, by decide⟩,⟨75620, by decide⟩,⟨75621, by decide⟩,⟨75622, by decide⟩,⟨75623, by decide⟩,⟨75624, by decide⟩,⟨75625, by decide⟩,⟨75626, by decide⟩,⟨75627, by decide⟩,⟨75628, by decide⟩]
def part5 : List (Fin 77381) := [⟨75629, by decide⟩,⟨75630, by decide⟩,⟨75631, by decide⟩,⟨75632, by decide⟩,⟨75633, by decide⟩,⟨75634, by decide⟩,⟨75635, by decide⟩,⟨75636, by decide⟩,⟨75637, by decide⟩,⟨75638, by decide⟩,⟨75639, by decide⟩,⟨75640, by decide⟩,⟨75641, by decide⟩,⟨75642, by decide⟩,⟨75643, by decide⟩,⟨75644, by decide⟩]
def part6 : List (Fin 77381) := [⟨75645, by decide⟩,⟨75646, by decide⟩,⟨75647, by decide⟩,⟨75648, by decide⟩,⟨75649, by decide⟩,⟨75650, by decide⟩,⟨75651, by decide⟩,⟨75652, by decide⟩,⟨75653, by decide⟩,⟨75654, by decide⟩,⟨75655, by decide⟩,⟨75656, by decide⟩,⟨75657, by decide⟩,⟨75658, by decide⟩,⟨75659, by decide⟩,⟨75660, by decide⟩]
def part7 : List (Fin 77381) := [⟨75661, by decide⟩,⟨75662, by decide⟩,⟨75663, by decide⟩,⟨75664, by decide⟩,⟨75665, by decide⟩,⟨75666, by decide⟩,⟨75667, by decide⟩,⟨75668, by decide⟩,⟨75669, by decide⟩,⟨75670, by decide⟩,⟨75671, by decide⟩,⟨75672, by decide⟩,⟨75673, by decide⟩,⟨75674, by decide⟩,⟨75675, by decide⟩,⟨75676, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 75549 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 75549 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N25_75549

import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_20491`: IDs 20491 … 20618

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 20491 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_20491
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨20491, by decide⟩,⟨20492, by decide⟩,⟨20493, by decide⟩,⟨20494, by decide⟩,⟨20495, by decide⟩,⟨20496, by decide⟩,⟨20497, by decide⟩,⟨20498, by decide⟩,⟨20499, by decide⟩,⟨20500, by decide⟩,⟨20501, by decide⟩,⟨20502, by decide⟩,⟨20503, by decide⟩,⟨20504, by decide⟩,⟨20505, by decide⟩,⟨20506, by decide⟩]
def part1 : List (Fin 77381) := [⟨20507, by decide⟩,⟨20508, by decide⟩,⟨20509, by decide⟩,⟨20510, by decide⟩,⟨20511, by decide⟩,⟨20512, by decide⟩,⟨20513, by decide⟩,⟨20514, by decide⟩,⟨20515, by decide⟩,⟨20516, by decide⟩,⟨20517, by decide⟩,⟨20518, by decide⟩,⟨20519, by decide⟩,⟨20520, by decide⟩,⟨20521, by decide⟩,⟨20522, by decide⟩]
def part2 : List (Fin 77381) := [⟨20523, by decide⟩,⟨20524, by decide⟩,⟨20525, by decide⟩,⟨20526, by decide⟩,⟨20527, by decide⟩,⟨20528, by decide⟩,⟨20529, by decide⟩,⟨20530, by decide⟩,⟨20531, by decide⟩,⟨20532, by decide⟩,⟨20533, by decide⟩,⟨20534, by decide⟩,⟨20535, by decide⟩,⟨20536, by decide⟩,⟨20537, by decide⟩,⟨20538, by decide⟩]
def part3 : List (Fin 77381) := [⟨20539, by decide⟩,⟨20540, by decide⟩,⟨20541, by decide⟩,⟨20542, by decide⟩,⟨20543, by decide⟩,⟨20544, by decide⟩,⟨20545, by decide⟩,⟨20546, by decide⟩,⟨20547, by decide⟩,⟨20548, by decide⟩,⟨20549, by decide⟩,⟨20550, by decide⟩,⟨20551, by decide⟩,⟨20552, by decide⟩,⟨20553, by decide⟩,⟨20554, by decide⟩]
def part4 : List (Fin 77381) := [⟨20555, by decide⟩,⟨20556, by decide⟩,⟨20557, by decide⟩,⟨20558, by decide⟩,⟨20559, by decide⟩,⟨20560, by decide⟩,⟨20561, by decide⟩,⟨20562, by decide⟩,⟨20563, by decide⟩,⟨20564, by decide⟩,⟨20565, by decide⟩,⟨20566, by decide⟩,⟨20567, by decide⟩,⟨20568, by decide⟩,⟨20569, by decide⟩,⟨20570, by decide⟩]
def part5 : List (Fin 77381) := [⟨20571, by decide⟩,⟨20572, by decide⟩,⟨20573, by decide⟩,⟨20574, by decide⟩,⟨20575, by decide⟩,⟨20576, by decide⟩,⟨20577, by decide⟩,⟨20578, by decide⟩,⟨20579, by decide⟩,⟨20580, by decide⟩,⟨20581, by decide⟩,⟨20582, by decide⟩,⟨20583, by decide⟩,⟨20584, by decide⟩,⟨20585, by decide⟩,⟨20586, by decide⟩]
def part6 : List (Fin 77381) := [⟨20587, by decide⟩,⟨20588, by decide⟩,⟨20589, by decide⟩,⟨20590, by decide⟩,⟨20591, by decide⟩,⟨20592, by decide⟩,⟨20593, by decide⟩,⟨20594, by decide⟩,⟨20595, by decide⟩,⟨20596, by decide⟩,⟨20597, by decide⟩,⟨20598, by decide⟩,⟨20599, by decide⟩,⟨20600, by decide⟩,⟨20601, by decide⟩,⟨20602, by decide⟩]
def part7 : List (Fin 77381) := [⟨20603, by decide⟩,⟨20604, by decide⟩,⟨20605, by decide⟩,⟨20606, by decide⟩,⟨20607, by decide⟩,⟨20608, by decide⟩,⟨20609, by decide⟩,⟨20610, by decide⟩,⟨20611, by decide⟩,⟨20612, by decide⟩,⟨20613, by decide⟩,⟨20614, by decide⟩,⟨20615, by decide⟩,⟨20616, by decide⟩,⟨20617, by decide⟩,⟨20618, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 20491 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 20491 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_20491

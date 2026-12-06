import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_60571`: IDs 60571 … 60698

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 60571 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_60571
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨60571, by decide⟩,⟨60572, by decide⟩,⟨60573, by decide⟩,⟨60574, by decide⟩,⟨60575, by decide⟩,⟨60576, by decide⟩,⟨60577, by decide⟩,⟨60578, by decide⟩,⟨60579, by decide⟩,⟨60580, by decide⟩,⟨60581, by decide⟩,⟨60582, by decide⟩,⟨60583, by decide⟩,⟨60584, by decide⟩,⟨60585, by decide⟩,⟨60586, by decide⟩]
def part1 : List (Fin 77381) := [⟨60587, by decide⟩,⟨60588, by decide⟩,⟨60589, by decide⟩,⟨60590, by decide⟩,⟨60591, by decide⟩,⟨60592, by decide⟩,⟨60593, by decide⟩,⟨60594, by decide⟩,⟨60595, by decide⟩,⟨60596, by decide⟩,⟨60597, by decide⟩,⟨60598, by decide⟩,⟨60599, by decide⟩,⟨60600, by decide⟩,⟨60601, by decide⟩,⟨60602, by decide⟩]
def part2 : List (Fin 77381) := [⟨60603, by decide⟩,⟨60604, by decide⟩,⟨60605, by decide⟩,⟨60606, by decide⟩,⟨60607, by decide⟩,⟨60608, by decide⟩,⟨60609, by decide⟩,⟨60610, by decide⟩,⟨60611, by decide⟩,⟨60612, by decide⟩,⟨60613, by decide⟩,⟨60614, by decide⟩,⟨60615, by decide⟩,⟨60616, by decide⟩,⟨60617, by decide⟩,⟨60618, by decide⟩]
def part3 : List (Fin 77381) := [⟨60619, by decide⟩,⟨60620, by decide⟩,⟨60621, by decide⟩,⟨60622, by decide⟩,⟨60623, by decide⟩,⟨60624, by decide⟩,⟨60625, by decide⟩,⟨60626, by decide⟩,⟨60627, by decide⟩,⟨60628, by decide⟩,⟨60629, by decide⟩,⟨60630, by decide⟩,⟨60631, by decide⟩,⟨60632, by decide⟩,⟨60633, by decide⟩,⟨60634, by decide⟩]
def part4 : List (Fin 77381) := [⟨60635, by decide⟩,⟨60636, by decide⟩,⟨60637, by decide⟩,⟨60638, by decide⟩,⟨60639, by decide⟩,⟨60640, by decide⟩,⟨60641, by decide⟩,⟨60642, by decide⟩,⟨60643, by decide⟩,⟨60644, by decide⟩,⟨60645, by decide⟩,⟨60646, by decide⟩,⟨60647, by decide⟩,⟨60648, by decide⟩,⟨60649, by decide⟩,⟨60650, by decide⟩]
def part5 : List (Fin 77381) := [⟨60651, by decide⟩,⟨60652, by decide⟩,⟨60653, by decide⟩,⟨60654, by decide⟩,⟨60655, by decide⟩,⟨60656, by decide⟩,⟨60657, by decide⟩,⟨60658, by decide⟩,⟨60659, by decide⟩,⟨60660, by decide⟩,⟨60661, by decide⟩,⟨60662, by decide⟩,⟨60663, by decide⟩,⟨60664, by decide⟩,⟨60665, by decide⟩,⟨60666, by decide⟩]
def part6 : List (Fin 77381) := [⟨60667, by decide⟩,⟨60668, by decide⟩,⟨60669, by decide⟩,⟨60670, by decide⟩,⟨60671, by decide⟩,⟨60672, by decide⟩,⟨60673, by decide⟩,⟨60674, by decide⟩,⟨60675, by decide⟩,⟨60676, by decide⟩,⟨60677, by decide⟩,⟨60678, by decide⟩,⟨60679, by decide⟩,⟨60680, by decide⟩,⟨60681, by decide⟩,⟨60682, by decide⟩]
def part7 : List (Fin 77381) := [⟨60683, by decide⟩,⟨60684, by decide⟩,⟨60685, by decide⟩,⟨60686, by decide⟩,⟨60687, by decide⟩,⟨60688, by decide⟩,⟨60689, by decide⟩,⟨60690, by decide⟩,⟨60691, by decide⟩,⟨60692, by decide⟩,⟨60693, by decide⟩,⟨60694, by decide⟩,⟨60695, by decide⟩,⟨60696, by decide⟩,⟨60697, by decide⟩,⟨60698, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 60571 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 60571 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_60571

import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_30561`: IDs 30561 … 30688

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 30561 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_30561
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨30561, by decide⟩,⟨30562, by decide⟩,⟨30563, by decide⟩,⟨30564, by decide⟩,⟨30565, by decide⟩,⟨30566, by decide⟩,⟨30567, by decide⟩,⟨30568, by decide⟩,⟨30569, by decide⟩,⟨30570, by decide⟩,⟨30571, by decide⟩,⟨30572, by decide⟩,⟨30573, by decide⟩,⟨30574, by decide⟩,⟨30575, by decide⟩,⟨30576, by decide⟩]
def part1 : List (Fin 77381) := [⟨30577, by decide⟩,⟨30578, by decide⟩,⟨30579, by decide⟩,⟨30580, by decide⟩,⟨30581, by decide⟩,⟨30582, by decide⟩,⟨30583, by decide⟩,⟨30584, by decide⟩,⟨30585, by decide⟩,⟨30586, by decide⟩,⟨30587, by decide⟩,⟨30588, by decide⟩,⟨30589, by decide⟩,⟨30590, by decide⟩,⟨30591, by decide⟩,⟨30592, by decide⟩]
def part2 : List (Fin 77381) := [⟨30593, by decide⟩,⟨30594, by decide⟩,⟨30595, by decide⟩,⟨30596, by decide⟩,⟨30597, by decide⟩,⟨30598, by decide⟩,⟨30599, by decide⟩,⟨30600, by decide⟩,⟨30601, by decide⟩,⟨30602, by decide⟩,⟨30603, by decide⟩,⟨30604, by decide⟩,⟨30605, by decide⟩,⟨30606, by decide⟩,⟨30607, by decide⟩,⟨30608, by decide⟩]
def part3 : List (Fin 77381) := [⟨30609, by decide⟩,⟨30610, by decide⟩,⟨30611, by decide⟩,⟨30612, by decide⟩,⟨30613, by decide⟩,⟨30614, by decide⟩,⟨30615, by decide⟩,⟨30616, by decide⟩,⟨30617, by decide⟩,⟨30618, by decide⟩,⟨30619, by decide⟩,⟨30620, by decide⟩,⟨30621, by decide⟩,⟨30622, by decide⟩,⟨30623, by decide⟩,⟨30624, by decide⟩]
def part4 : List (Fin 77381) := [⟨30625, by decide⟩,⟨30626, by decide⟩,⟨30627, by decide⟩,⟨30628, by decide⟩,⟨30629, by decide⟩,⟨30630, by decide⟩,⟨30631, by decide⟩,⟨30632, by decide⟩,⟨30633, by decide⟩,⟨30634, by decide⟩,⟨30635, by decide⟩,⟨30636, by decide⟩,⟨30637, by decide⟩,⟨30638, by decide⟩,⟨30639, by decide⟩,⟨30640, by decide⟩]
def part5 : List (Fin 77381) := [⟨30641, by decide⟩,⟨30642, by decide⟩,⟨30643, by decide⟩,⟨30644, by decide⟩,⟨30645, by decide⟩,⟨30646, by decide⟩,⟨30647, by decide⟩,⟨30648, by decide⟩,⟨30649, by decide⟩,⟨30650, by decide⟩,⟨30651, by decide⟩,⟨30652, by decide⟩,⟨30653, by decide⟩,⟨30654, by decide⟩,⟨30655, by decide⟩,⟨30656, by decide⟩]
def part6 : List (Fin 77381) := [⟨30657, by decide⟩,⟨30658, by decide⟩,⟨30659, by decide⟩,⟨30660, by decide⟩,⟨30661, by decide⟩,⟨30662, by decide⟩,⟨30663, by decide⟩,⟨30664, by decide⟩,⟨30665, by decide⟩,⟨30666, by decide⟩,⟨30667, by decide⟩,⟨30668, by decide⟩,⟨30669, by decide⟩,⟨30670, by decide⟩,⟨30671, by decide⟩,⟨30672, by decide⟩]
def part7 : List (Fin 77381) := [⟨30673, by decide⟩,⟨30674, by decide⟩,⟨30675, by decide⟩,⟨30676, by decide⟩,⟨30677, by decide⟩,⟨30678, by decide⟩,⟨30679, by decide⟩,⟨30680, by decide⟩,⟨30681, by decide⟩,⟨30682, by decide⟩,⟨30683, by decide⟩,⟨30684, by decide⟩,⟨30685, by decide⟩,⟨30686, by decide⟩,⟨30687, by decide⟩,⟨30688, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 30561 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 30561 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_30561

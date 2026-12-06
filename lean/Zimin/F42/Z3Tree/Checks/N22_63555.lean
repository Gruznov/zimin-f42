import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_63555`: IDs 63555 … 63682

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 63555 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_63555
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨63555, by decide⟩,⟨63556, by decide⟩,⟨63557, by decide⟩,⟨63558, by decide⟩,⟨63559, by decide⟩,⟨63560, by decide⟩,⟨63561, by decide⟩,⟨63562, by decide⟩,⟨63563, by decide⟩,⟨63564, by decide⟩,⟨63565, by decide⟩,⟨63566, by decide⟩,⟨63567, by decide⟩,⟨63568, by decide⟩,⟨63569, by decide⟩,⟨63570, by decide⟩]
def part1 : List (Fin 77381) := [⟨63571, by decide⟩,⟨63572, by decide⟩,⟨63573, by decide⟩,⟨63574, by decide⟩,⟨63575, by decide⟩,⟨63576, by decide⟩,⟨63577, by decide⟩,⟨63578, by decide⟩,⟨63579, by decide⟩,⟨63580, by decide⟩,⟨63581, by decide⟩,⟨63582, by decide⟩,⟨63583, by decide⟩,⟨63584, by decide⟩,⟨63585, by decide⟩,⟨63586, by decide⟩]
def part2 : List (Fin 77381) := [⟨63587, by decide⟩,⟨63588, by decide⟩,⟨63589, by decide⟩,⟨63590, by decide⟩,⟨63591, by decide⟩,⟨63592, by decide⟩,⟨63593, by decide⟩,⟨63594, by decide⟩,⟨63595, by decide⟩,⟨63596, by decide⟩,⟨63597, by decide⟩,⟨63598, by decide⟩,⟨63599, by decide⟩,⟨63600, by decide⟩,⟨63601, by decide⟩,⟨63602, by decide⟩]
def part3 : List (Fin 77381) := [⟨63603, by decide⟩,⟨63604, by decide⟩,⟨63605, by decide⟩,⟨63606, by decide⟩,⟨63607, by decide⟩,⟨63608, by decide⟩,⟨63609, by decide⟩,⟨63610, by decide⟩,⟨63611, by decide⟩,⟨63612, by decide⟩,⟨63613, by decide⟩,⟨63614, by decide⟩,⟨63615, by decide⟩,⟨63616, by decide⟩,⟨63617, by decide⟩,⟨63618, by decide⟩]
def part4 : List (Fin 77381) := [⟨63619, by decide⟩,⟨63620, by decide⟩,⟨63621, by decide⟩,⟨63622, by decide⟩,⟨63623, by decide⟩,⟨63624, by decide⟩,⟨63625, by decide⟩,⟨63626, by decide⟩,⟨63627, by decide⟩,⟨63628, by decide⟩,⟨63629, by decide⟩,⟨63630, by decide⟩,⟨63631, by decide⟩,⟨63632, by decide⟩,⟨63633, by decide⟩,⟨63634, by decide⟩]
def part5 : List (Fin 77381) := [⟨63635, by decide⟩,⟨63636, by decide⟩,⟨63637, by decide⟩,⟨63638, by decide⟩,⟨63639, by decide⟩,⟨63640, by decide⟩,⟨63641, by decide⟩,⟨63642, by decide⟩,⟨63643, by decide⟩,⟨63644, by decide⟩,⟨63645, by decide⟩,⟨63646, by decide⟩,⟨63647, by decide⟩,⟨63648, by decide⟩,⟨63649, by decide⟩,⟨63650, by decide⟩]
def part6 : List (Fin 77381) := [⟨63651, by decide⟩,⟨63652, by decide⟩,⟨63653, by decide⟩,⟨63654, by decide⟩,⟨63655, by decide⟩,⟨63656, by decide⟩,⟨63657, by decide⟩,⟨63658, by decide⟩,⟨63659, by decide⟩,⟨63660, by decide⟩,⟨63661, by decide⟩,⟨63662, by decide⟩,⟨63663, by decide⟩,⟨63664, by decide⟩,⟨63665, by decide⟩,⟨63666, by decide⟩]
def part7 : List (Fin 77381) := [⟨63667, by decide⟩,⟨63668, by decide⟩,⟨63669, by decide⟩,⟨63670, by decide⟩,⟨63671, by decide⟩,⟨63672, by decide⟩,⟨63673, by decide⟩,⟨63674, by decide⟩,⟨63675, by decide⟩,⟨63676, by decide⟩,⟨63677, by decide⟩,⟨63678, by decide⟩,⟨63679, by decide⟩,⟨63680, by decide⟩,⟨63681, by decide⟩,⟨63682, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 63555 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 63555 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_63555

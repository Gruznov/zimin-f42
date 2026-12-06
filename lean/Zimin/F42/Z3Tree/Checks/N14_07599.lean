import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_07599`: IDs 7599 … 7726

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 7599 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_07599
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨7599, by decide⟩,⟨7600, by decide⟩,⟨7601, by decide⟩,⟨7602, by decide⟩,⟨7603, by decide⟩,⟨7604, by decide⟩,⟨7605, by decide⟩,⟨7606, by decide⟩,⟨7607, by decide⟩,⟨7608, by decide⟩,⟨7609, by decide⟩,⟨7610, by decide⟩,⟨7611, by decide⟩,⟨7612, by decide⟩,⟨7613, by decide⟩,⟨7614, by decide⟩]
def part1 : List (Fin 77381) := [⟨7615, by decide⟩,⟨7616, by decide⟩,⟨7617, by decide⟩,⟨7618, by decide⟩,⟨7619, by decide⟩,⟨7620, by decide⟩,⟨7621, by decide⟩,⟨7622, by decide⟩,⟨7623, by decide⟩,⟨7624, by decide⟩,⟨7625, by decide⟩,⟨7626, by decide⟩,⟨7627, by decide⟩,⟨7628, by decide⟩,⟨7629, by decide⟩,⟨7630, by decide⟩]
def part2 : List (Fin 77381) := [⟨7631, by decide⟩,⟨7632, by decide⟩,⟨7633, by decide⟩,⟨7634, by decide⟩,⟨7635, by decide⟩,⟨7636, by decide⟩,⟨7637, by decide⟩,⟨7638, by decide⟩,⟨7639, by decide⟩,⟨7640, by decide⟩,⟨7641, by decide⟩,⟨7642, by decide⟩,⟨7643, by decide⟩,⟨7644, by decide⟩,⟨7645, by decide⟩,⟨7646, by decide⟩]
def part3 : List (Fin 77381) := [⟨7647, by decide⟩,⟨7648, by decide⟩,⟨7649, by decide⟩,⟨7650, by decide⟩,⟨7651, by decide⟩,⟨7652, by decide⟩,⟨7653, by decide⟩,⟨7654, by decide⟩,⟨7655, by decide⟩,⟨7656, by decide⟩,⟨7657, by decide⟩,⟨7658, by decide⟩,⟨7659, by decide⟩,⟨7660, by decide⟩,⟨7661, by decide⟩,⟨7662, by decide⟩]
def part4 : List (Fin 77381) := [⟨7663, by decide⟩,⟨7664, by decide⟩,⟨7665, by decide⟩,⟨7666, by decide⟩,⟨7667, by decide⟩,⟨7668, by decide⟩,⟨7669, by decide⟩,⟨7670, by decide⟩,⟨7671, by decide⟩,⟨7672, by decide⟩,⟨7673, by decide⟩,⟨7674, by decide⟩,⟨7675, by decide⟩,⟨7676, by decide⟩,⟨7677, by decide⟩,⟨7678, by decide⟩]
def part5 : List (Fin 77381) := [⟨7679, by decide⟩,⟨7680, by decide⟩,⟨7681, by decide⟩,⟨7682, by decide⟩,⟨7683, by decide⟩,⟨7684, by decide⟩,⟨7685, by decide⟩,⟨7686, by decide⟩,⟨7687, by decide⟩,⟨7688, by decide⟩,⟨7689, by decide⟩,⟨7690, by decide⟩,⟨7691, by decide⟩,⟨7692, by decide⟩,⟨7693, by decide⟩,⟨7694, by decide⟩]
def part6 : List (Fin 77381) := [⟨7695, by decide⟩,⟨7696, by decide⟩,⟨7697, by decide⟩,⟨7698, by decide⟩,⟨7699, by decide⟩,⟨7700, by decide⟩,⟨7701, by decide⟩,⟨7702, by decide⟩,⟨7703, by decide⟩,⟨7704, by decide⟩,⟨7705, by decide⟩,⟨7706, by decide⟩,⟨7707, by decide⟩,⟨7708, by decide⟩,⟨7709, by decide⟩,⟨7710, by decide⟩]
def part7 : List (Fin 77381) := [⟨7711, by decide⟩,⟨7712, by decide⟩,⟨7713, by decide⟩,⟨7714, by decide⟩,⟨7715, by decide⟩,⟨7716, by decide⟩,⟨7717, by decide⟩,⟨7718, by decide⟩,⟨7719, by decide⟩,⟨7720, by decide⟩,⟨7721, by decide⟩,⟨7722, by decide⟩,⟨7723, by decide⟩,⟨7724, by decide⟩,⟨7725, by decide⟩,⟨7726, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 7599 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 7599 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_07599

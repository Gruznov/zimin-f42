import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_32609`: IDs 32609 … 32736

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 32609 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_32609
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨32609, by decide⟩,⟨32610, by decide⟩,⟨32611, by decide⟩,⟨32612, by decide⟩,⟨32613, by decide⟩,⟨32614, by decide⟩,⟨32615, by decide⟩,⟨32616, by decide⟩,⟨32617, by decide⟩,⟨32618, by decide⟩,⟨32619, by decide⟩,⟨32620, by decide⟩,⟨32621, by decide⟩,⟨32622, by decide⟩,⟨32623, by decide⟩,⟨32624, by decide⟩]
def part1 : List (Fin 77381) := [⟨32625, by decide⟩,⟨32626, by decide⟩,⟨32627, by decide⟩,⟨32628, by decide⟩,⟨32629, by decide⟩,⟨32630, by decide⟩,⟨32631, by decide⟩,⟨32632, by decide⟩,⟨32633, by decide⟩,⟨32634, by decide⟩,⟨32635, by decide⟩,⟨32636, by decide⟩,⟨32637, by decide⟩,⟨32638, by decide⟩,⟨32639, by decide⟩,⟨32640, by decide⟩]
def part2 : List (Fin 77381) := [⟨32641, by decide⟩,⟨32642, by decide⟩,⟨32643, by decide⟩,⟨32644, by decide⟩,⟨32645, by decide⟩,⟨32646, by decide⟩,⟨32647, by decide⟩,⟨32648, by decide⟩,⟨32649, by decide⟩,⟨32650, by decide⟩,⟨32651, by decide⟩,⟨32652, by decide⟩,⟨32653, by decide⟩,⟨32654, by decide⟩,⟨32655, by decide⟩,⟨32656, by decide⟩]
def part3 : List (Fin 77381) := [⟨32657, by decide⟩,⟨32658, by decide⟩,⟨32659, by decide⟩,⟨32660, by decide⟩,⟨32661, by decide⟩,⟨32662, by decide⟩,⟨32663, by decide⟩,⟨32664, by decide⟩,⟨32665, by decide⟩,⟨32666, by decide⟩,⟨32667, by decide⟩,⟨32668, by decide⟩,⟨32669, by decide⟩,⟨32670, by decide⟩,⟨32671, by decide⟩,⟨32672, by decide⟩]
def part4 : List (Fin 77381) := [⟨32673, by decide⟩,⟨32674, by decide⟩,⟨32675, by decide⟩,⟨32676, by decide⟩,⟨32677, by decide⟩,⟨32678, by decide⟩,⟨32679, by decide⟩,⟨32680, by decide⟩,⟨32681, by decide⟩,⟨32682, by decide⟩,⟨32683, by decide⟩,⟨32684, by decide⟩,⟨32685, by decide⟩,⟨32686, by decide⟩,⟨32687, by decide⟩,⟨32688, by decide⟩]
def part5 : List (Fin 77381) := [⟨32689, by decide⟩,⟨32690, by decide⟩,⟨32691, by decide⟩,⟨32692, by decide⟩,⟨32693, by decide⟩,⟨32694, by decide⟩,⟨32695, by decide⟩,⟨32696, by decide⟩,⟨32697, by decide⟩,⟨32698, by decide⟩,⟨32699, by decide⟩,⟨32700, by decide⟩,⟨32701, by decide⟩,⟨32702, by decide⟩,⟨32703, by decide⟩,⟨32704, by decide⟩]
def part6 : List (Fin 77381) := [⟨32705, by decide⟩,⟨32706, by decide⟩,⟨32707, by decide⟩,⟨32708, by decide⟩,⟨32709, by decide⟩,⟨32710, by decide⟩,⟨32711, by decide⟩,⟨32712, by decide⟩,⟨32713, by decide⟩,⟨32714, by decide⟩,⟨32715, by decide⟩,⟨32716, by decide⟩,⟨32717, by decide⟩,⟨32718, by decide⟩,⟨32719, by decide⟩,⟨32720, by decide⟩]
def part7 : List (Fin 77381) := [⟨32721, by decide⟩,⟨32722, by decide⟩,⟨32723, by decide⟩,⟨32724, by decide⟩,⟨32725, by decide⟩,⟨32726, by decide⟩,⟨32727, by decide⟩,⟨32728, by decide⟩,⟨32729, by decide⟩,⟨32730, by decide⟩,⟨32731, by decide⟩,⟨32732, by decide⟩,⟨32733, by decide⟩,⟨32734, by decide⟩,⟨32735, by decide⟩,⟨32736, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 32609 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 32609 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_32609

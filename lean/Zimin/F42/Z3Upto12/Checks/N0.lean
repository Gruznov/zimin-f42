import Zimin.F42.Z3Upto12.Table12

/-!
# Z3Upto12 — node checks `N0`: IDs 3584 … 3711

`chunk_checked` is `nodeChecks` on the extended table `rowsQ`/`tailsQ` over
`blockIds 3584 128`, proved in 8 explicit parts of at most 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto12.Checks.N0
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨3584, by decide⟩,⟨3585, by decide⟩,⟨3586, by decide⟩,⟨3587, by decide⟩,⟨3588, by decide⟩,⟨3589, by decide⟩,⟨3590, by decide⟩,⟨3591, by decide⟩,⟨3592, by decide⟩,⟨3593, by decide⟩,⟨3594, by decide⟩,⟨3595, by decide⟩,⟨3596, by decide⟩,⟨3597, by decide⟩,⟨3598, by decide⟩,⟨3599, by decide⟩]
def part1 : List (Fin 77381) := [⟨3600, by decide⟩,⟨3601, by decide⟩,⟨3602, by decide⟩,⟨3603, by decide⟩,⟨3604, by decide⟩,⟨3605, by decide⟩,⟨3606, by decide⟩,⟨3607, by decide⟩,⟨3608, by decide⟩,⟨3609, by decide⟩,⟨3610, by decide⟩,⟨3611, by decide⟩,⟨3612, by decide⟩,⟨3613, by decide⟩,⟨3614, by decide⟩,⟨3615, by decide⟩]
def part2 : List (Fin 77381) := [⟨3616, by decide⟩,⟨3617, by decide⟩,⟨3618, by decide⟩,⟨3619, by decide⟩,⟨3620, by decide⟩,⟨3621, by decide⟩,⟨3622, by decide⟩,⟨3623, by decide⟩,⟨3624, by decide⟩,⟨3625, by decide⟩,⟨3626, by decide⟩,⟨3627, by decide⟩,⟨3628, by decide⟩,⟨3629, by decide⟩,⟨3630, by decide⟩,⟨3631, by decide⟩]
def part3 : List (Fin 77381) := [⟨3632, by decide⟩,⟨3633, by decide⟩,⟨3634, by decide⟩,⟨3635, by decide⟩,⟨3636, by decide⟩,⟨3637, by decide⟩,⟨3638, by decide⟩,⟨3639, by decide⟩,⟨3640, by decide⟩,⟨3641, by decide⟩,⟨3642, by decide⟩,⟨3643, by decide⟩,⟨3644, by decide⟩,⟨3645, by decide⟩,⟨3646, by decide⟩,⟨3647, by decide⟩]
def part4 : List (Fin 77381) := [⟨3648, by decide⟩,⟨3649, by decide⟩,⟨3650, by decide⟩,⟨3651, by decide⟩,⟨3652, by decide⟩,⟨3653, by decide⟩,⟨3654, by decide⟩,⟨3655, by decide⟩,⟨3656, by decide⟩,⟨3657, by decide⟩,⟨3658, by decide⟩,⟨3659, by decide⟩,⟨3660, by decide⟩,⟨3661, by decide⟩,⟨3662, by decide⟩,⟨3663, by decide⟩]
def part5 : List (Fin 77381) := [⟨3664, by decide⟩,⟨3665, by decide⟩,⟨3666, by decide⟩,⟨3667, by decide⟩,⟨3668, by decide⟩,⟨3669, by decide⟩,⟨3670, by decide⟩,⟨3671, by decide⟩,⟨3672, by decide⟩,⟨3673, by decide⟩,⟨3674, by decide⟩,⟨3675, by decide⟩,⟨3676, by decide⟩,⟨3677, by decide⟩,⟨3678, by decide⟩,⟨3679, by decide⟩]
def part6 : List (Fin 77381) := [⟨3680, by decide⟩,⟨3681, by decide⟩,⟨3682, by decide⟩,⟨3683, by decide⟩,⟨3684, by decide⟩,⟨3685, by decide⟩,⟨3686, by decide⟩,⟨3687, by decide⟩,⟨3688, by decide⟩,⟨3689, by decide⟩,⟨3690, by decide⟩,⟨3691, by decide⟩,⟨3692, by decide⟩,⟨3693, by decide⟩,⟨3694, by decide⟩,⟨3695, by decide⟩]
def part7 : List (Fin 77381) := [⟨3696, by decide⟩,⟨3697, by decide⟩,⟨3698, by decide⟩,⟨3699, by decide⟩,⟨3700, by decide⟩,⟨3701, by decide⟩,⟨3702, by decide⟩,⟨3703, by decide⟩,⟨3704, by decide⟩,⟨3705, by decide⟩,⟨3706, by decide⟩,⟨3707, by decide⟩,⟨3708, by decide⟩,⟨3709, by decide⟩,⟨3710, by decide⟩,⟨3711, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 3584 128 := by decide
theorem part0_checked : nodeChecks rowsQ tailsQ part0 = true := by decide
theorem part1_checked : nodeChecks rowsQ tailsQ part1 = true := by decide
theorem part2_checked : nodeChecks rowsQ tailsQ part2 = true := by decide
theorem part3_checked : nodeChecks rowsQ tailsQ part3 = true := by decide
theorem part4_checked : nodeChecks rowsQ tailsQ part4 = true := by decide
theorem part5_checked : nodeChecks rowsQ tailsQ part5 = true := by decide
theorem part6_checked : nodeChecks rowsQ tailsQ part6 = true := by decide
theorem part7_checked : nodeChecks rowsQ tailsQ part7 = true := by decide
theorem chunk_checked : nodeChecks rowsQ tailsQ (blockIds 3584 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsQ tailsQ part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsQ tailsQ part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsQ tailsQ part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsQ tailsQ part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsQ tailsQ part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsQ tailsQ part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsQ tailsQ part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsQ tailsQ part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsQ tailsQ [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Upto12.Checks.N0

import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P03H0`: IDs 768 … 895

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 3 0`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P03H0
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨768, by decide⟩,⟨769, by decide⟩,⟨770, by decide⟩,⟨771, by decide⟩,⟨772, by decide⟩,⟨773, by decide⟩,⟨774, by decide⟩,⟨775, by decide⟩,⟨776, by decide⟩,⟨777, by decide⟩,⟨778, by decide⟩,⟨779, by decide⟩,⟨780, by decide⟩,⟨781, by decide⟩,⟨782, by decide⟩,⟨783, by decide⟩]
def part1 : List (Fin 77381) := [⟨784, by decide⟩,⟨785, by decide⟩,⟨786, by decide⟩,⟨787, by decide⟩,⟨788, by decide⟩,⟨789, by decide⟩,⟨790, by decide⟩,⟨791, by decide⟩,⟨792, by decide⟩,⟨793, by decide⟩,⟨794, by decide⟩,⟨795, by decide⟩,⟨796, by decide⟩,⟨797, by decide⟩,⟨798, by decide⟩,⟨799, by decide⟩]
def part2 : List (Fin 77381) := [⟨800, by decide⟩,⟨801, by decide⟩,⟨802, by decide⟩,⟨803, by decide⟩,⟨804, by decide⟩,⟨805, by decide⟩,⟨806, by decide⟩,⟨807, by decide⟩,⟨808, by decide⟩,⟨809, by decide⟩,⟨810, by decide⟩,⟨811, by decide⟩,⟨812, by decide⟩,⟨813, by decide⟩,⟨814, by decide⟩,⟨815, by decide⟩]
def part3 : List (Fin 77381) := [⟨816, by decide⟩,⟨817, by decide⟩,⟨818, by decide⟩,⟨819, by decide⟩,⟨820, by decide⟩,⟨821, by decide⟩,⟨822, by decide⟩,⟨823, by decide⟩,⟨824, by decide⟩,⟨825, by decide⟩,⟨826, by decide⟩,⟨827, by decide⟩,⟨828, by decide⟩,⟨829, by decide⟩,⟨830, by decide⟩,⟨831, by decide⟩]
def part4 : List (Fin 77381) := [⟨832, by decide⟩,⟨833, by decide⟩,⟨834, by decide⟩,⟨835, by decide⟩,⟨836, by decide⟩,⟨837, by decide⟩,⟨838, by decide⟩,⟨839, by decide⟩,⟨840, by decide⟩,⟨841, by decide⟩,⟨842, by decide⟩,⟨843, by decide⟩,⟨844, by decide⟩,⟨845, by decide⟩,⟨846, by decide⟩,⟨847, by decide⟩]
def part5 : List (Fin 77381) := [⟨848, by decide⟩,⟨849, by decide⟩,⟨850, by decide⟩,⟨851, by decide⟩,⟨852, by decide⟩,⟨853, by decide⟩,⟨854, by decide⟩,⟨855, by decide⟩,⟨856, by decide⟩,⟨857, by decide⟩,⟨858, by decide⟩,⟨859, by decide⟩,⟨860, by decide⟩,⟨861, by decide⟩,⟨862, by decide⟩,⟨863, by decide⟩]
def part6 : List (Fin 77381) := [⟨864, by decide⟩,⟨865, by decide⟩,⟨866, by decide⟩,⟨867, by decide⟩,⟨868, by decide⟩,⟨869, by decide⟩,⟨870, by decide⟩,⟨871, by decide⟩,⟨872, by decide⟩,⟨873, by decide⟩,⟨874, by decide⟩,⟨875, by decide⟩,⟨876, by decide⟩,⟨877, by decide⟩,⟨878, by decide⟩,⟨879, by decide⟩]
def part7 : List (Fin 77381) := [⟨880, by decide⟩,⟨881, by decide⟩,⟨882, by decide⟩,⟨883, by decide⟩,⟨884, by decide⟩,⟨885, by decide⟩,⟨886, by decide⟩,⟨887, by decide⟩,⟨888, by decide⟩,⟨889, by decide⟩,⟨890, by decide⟩,⟨891, by decide⟩,⟨892, by decide⟩,⟨893, by decide⟩,⟨894, by decide⟩,⟨895, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨3, by decide⟩ ⟨0, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨3, by decide⟩ ⟨0, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P03H0

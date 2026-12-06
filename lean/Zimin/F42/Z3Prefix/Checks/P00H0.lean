import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P00H0`: IDs 0 … 127

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 0 0`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P00H0
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨0, by decide⟩,⟨1, by decide⟩,⟨2, by decide⟩,⟨3, by decide⟩,⟨4, by decide⟩,⟨5, by decide⟩,⟨6, by decide⟩,⟨7, by decide⟩,⟨8, by decide⟩,⟨9, by decide⟩,⟨10, by decide⟩,⟨11, by decide⟩,⟨12, by decide⟩,⟨13, by decide⟩,⟨14, by decide⟩,⟨15, by decide⟩]
def part1 : List (Fin 77381) := [⟨16, by decide⟩,⟨17, by decide⟩,⟨18, by decide⟩,⟨19, by decide⟩,⟨20, by decide⟩,⟨21, by decide⟩,⟨22, by decide⟩,⟨23, by decide⟩,⟨24, by decide⟩,⟨25, by decide⟩,⟨26, by decide⟩,⟨27, by decide⟩,⟨28, by decide⟩,⟨29, by decide⟩,⟨30, by decide⟩,⟨31, by decide⟩]
def part2 : List (Fin 77381) := [⟨32, by decide⟩,⟨33, by decide⟩,⟨34, by decide⟩,⟨35, by decide⟩,⟨36, by decide⟩,⟨37, by decide⟩,⟨38, by decide⟩,⟨39, by decide⟩,⟨40, by decide⟩,⟨41, by decide⟩,⟨42, by decide⟩,⟨43, by decide⟩,⟨44, by decide⟩,⟨45, by decide⟩,⟨46, by decide⟩,⟨47, by decide⟩]
def part3 : List (Fin 77381) := [⟨48, by decide⟩,⟨49, by decide⟩,⟨50, by decide⟩,⟨51, by decide⟩,⟨52, by decide⟩,⟨53, by decide⟩,⟨54, by decide⟩,⟨55, by decide⟩,⟨56, by decide⟩,⟨57, by decide⟩,⟨58, by decide⟩,⟨59, by decide⟩,⟨60, by decide⟩,⟨61, by decide⟩,⟨62, by decide⟩,⟨63, by decide⟩]
def part4 : List (Fin 77381) := [⟨64, by decide⟩,⟨65, by decide⟩,⟨66, by decide⟩,⟨67, by decide⟩,⟨68, by decide⟩,⟨69, by decide⟩,⟨70, by decide⟩,⟨71, by decide⟩,⟨72, by decide⟩,⟨73, by decide⟩,⟨74, by decide⟩,⟨75, by decide⟩,⟨76, by decide⟩,⟨77, by decide⟩,⟨78, by decide⟩,⟨79, by decide⟩]
def part5 : List (Fin 77381) := [⟨80, by decide⟩,⟨81, by decide⟩,⟨82, by decide⟩,⟨83, by decide⟩,⟨84, by decide⟩,⟨85, by decide⟩,⟨86, by decide⟩,⟨87, by decide⟩,⟨88, by decide⟩,⟨89, by decide⟩,⟨90, by decide⟩,⟨91, by decide⟩,⟨92, by decide⟩,⟨93, by decide⟩,⟨94, by decide⟩,⟨95, by decide⟩]
def part6 : List (Fin 77381) := [⟨96, by decide⟩,⟨97, by decide⟩,⟨98, by decide⟩,⟨99, by decide⟩,⟨100, by decide⟩,⟨101, by decide⟩,⟨102, by decide⟩,⟨103, by decide⟩,⟨104, by decide⟩,⟨105, by decide⟩,⟨106, by decide⟩,⟨107, by decide⟩,⟨108, by decide⟩,⟨109, by decide⟩,⟨110, by decide⟩,⟨111, by decide⟩]
def part7 : List (Fin 77381) := [⟨112, by decide⟩,⟨113, by decide⟩,⟨114, by decide⟩,⟨115, by decide⟩,⟨116, by decide⟩,⟨117, by decide⟩,⟨118, by decide⟩,⟨119, by decide⟩,⟨120, by decide⟩,⟨121, by decide⟩,⟨122, by decide⟩,⟨123, by decide⟩,⟨124, by decide⟩,⟨125, by decide⟩,⟨126, by decide⟩,⟨127, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨0, by decide⟩ ⟨0, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨0, by decide⟩ ⟨0, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P00H0

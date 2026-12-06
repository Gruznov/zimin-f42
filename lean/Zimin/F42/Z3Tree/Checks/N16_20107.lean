import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_20107`: IDs 20107 … 20234

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 20107 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_20107
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨20107, by decide⟩,⟨20108, by decide⟩,⟨20109, by decide⟩,⟨20110, by decide⟩,⟨20111, by decide⟩,⟨20112, by decide⟩,⟨20113, by decide⟩,⟨20114, by decide⟩,⟨20115, by decide⟩,⟨20116, by decide⟩,⟨20117, by decide⟩,⟨20118, by decide⟩,⟨20119, by decide⟩,⟨20120, by decide⟩,⟨20121, by decide⟩,⟨20122, by decide⟩]
def part1 : List (Fin 77381) := [⟨20123, by decide⟩,⟨20124, by decide⟩,⟨20125, by decide⟩,⟨20126, by decide⟩,⟨20127, by decide⟩,⟨20128, by decide⟩,⟨20129, by decide⟩,⟨20130, by decide⟩,⟨20131, by decide⟩,⟨20132, by decide⟩,⟨20133, by decide⟩,⟨20134, by decide⟩,⟨20135, by decide⟩,⟨20136, by decide⟩,⟨20137, by decide⟩,⟨20138, by decide⟩]
def part2 : List (Fin 77381) := [⟨20139, by decide⟩,⟨20140, by decide⟩,⟨20141, by decide⟩,⟨20142, by decide⟩,⟨20143, by decide⟩,⟨20144, by decide⟩,⟨20145, by decide⟩,⟨20146, by decide⟩,⟨20147, by decide⟩,⟨20148, by decide⟩,⟨20149, by decide⟩,⟨20150, by decide⟩,⟨20151, by decide⟩,⟨20152, by decide⟩,⟨20153, by decide⟩,⟨20154, by decide⟩]
def part3 : List (Fin 77381) := [⟨20155, by decide⟩,⟨20156, by decide⟩,⟨20157, by decide⟩,⟨20158, by decide⟩,⟨20159, by decide⟩,⟨20160, by decide⟩,⟨20161, by decide⟩,⟨20162, by decide⟩,⟨20163, by decide⟩,⟨20164, by decide⟩,⟨20165, by decide⟩,⟨20166, by decide⟩,⟨20167, by decide⟩,⟨20168, by decide⟩,⟨20169, by decide⟩,⟨20170, by decide⟩]
def part4 : List (Fin 77381) := [⟨20171, by decide⟩,⟨20172, by decide⟩,⟨20173, by decide⟩,⟨20174, by decide⟩,⟨20175, by decide⟩,⟨20176, by decide⟩,⟨20177, by decide⟩,⟨20178, by decide⟩,⟨20179, by decide⟩,⟨20180, by decide⟩,⟨20181, by decide⟩,⟨20182, by decide⟩,⟨20183, by decide⟩,⟨20184, by decide⟩,⟨20185, by decide⟩,⟨20186, by decide⟩]
def part5 : List (Fin 77381) := [⟨20187, by decide⟩,⟨20188, by decide⟩,⟨20189, by decide⟩,⟨20190, by decide⟩,⟨20191, by decide⟩,⟨20192, by decide⟩,⟨20193, by decide⟩,⟨20194, by decide⟩,⟨20195, by decide⟩,⟨20196, by decide⟩,⟨20197, by decide⟩,⟨20198, by decide⟩,⟨20199, by decide⟩,⟨20200, by decide⟩,⟨20201, by decide⟩,⟨20202, by decide⟩]
def part6 : List (Fin 77381) := [⟨20203, by decide⟩,⟨20204, by decide⟩,⟨20205, by decide⟩,⟨20206, by decide⟩,⟨20207, by decide⟩,⟨20208, by decide⟩,⟨20209, by decide⟩,⟨20210, by decide⟩,⟨20211, by decide⟩,⟨20212, by decide⟩,⟨20213, by decide⟩,⟨20214, by decide⟩,⟨20215, by decide⟩,⟨20216, by decide⟩,⟨20217, by decide⟩,⟨20218, by decide⟩]
def part7 : List (Fin 77381) := [⟨20219, by decide⟩,⟨20220, by decide⟩,⟨20221, by decide⟩,⟨20222, by decide⟩,⟨20223, by decide⟩,⟨20224, by decide⟩,⟨20225, by decide⟩,⟨20226, by decide⟩,⟨20227, by decide⟩,⟨20228, by decide⟩,⟨20229, by decide⟩,⟨20230, by decide⟩,⟨20231, by decide⟩,⟨20232, by decide⟩,⟨20233, by decide⟩,⟨20234, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 20107 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 20107 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_20107

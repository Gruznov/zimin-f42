import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_26089`: IDs 26089 … 26216

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 26089 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_26089
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨26089, by decide⟩,⟨26090, by decide⟩,⟨26091, by decide⟩,⟨26092, by decide⟩,⟨26093, by decide⟩,⟨26094, by decide⟩,⟨26095, by decide⟩,⟨26096, by decide⟩,⟨26097, by decide⟩,⟨26098, by decide⟩,⟨26099, by decide⟩,⟨26100, by decide⟩,⟨26101, by decide⟩,⟨26102, by decide⟩,⟨26103, by decide⟩,⟨26104, by decide⟩]
def part1 : List (Fin 77381) := [⟨26105, by decide⟩,⟨26106, by decide⟩,⟨26107, by decide⟩,⟨26108, by decide⟩,⟨26109, by decide⟩,⟨26110, by decide⟩,⟨26111, by decide⟩,⟨26112, by decide⟩,⟨26113, by decide⟩,⟨26114, by decide⟩,⟨26115, by decide⟩,⟨26116, by decide⟩,⟨26117, by decide⟩,⟨26118, by decide⟩,⟨26119, by decide⟩,⟨26120, by decide⟩]
def part2 : List (Fin 77381) := [⟨26121, by decide⟩,⟨26122, by decide⟩,⟨26123, by decide⟩,⟨26124, by decide⟩,⟨26125, by decide⟩,⟨26126, by decide⟩,⟨26127, by decide⟩,⟨26128, by decide⟩,⟨26129, by decide⟩,⟨26130, by decide⟩,⟨26131, by decide⟩,⟨26132, by decide⟩,⟨26133, by decide⟩,⟨26134, by decide⟩,⟨26135, by decide⟩,⟨26136, by decide⟩]
def part3 : List (Fin 77381) := [⟨26137, by decide⟩,⟨26138, by decide⟩,⟨26139, by decide⟩,⟨26140, by decide⟩,⟨26141, by decide⟩,⟨26142, by decide⟩,⟨26143, by decide⟩,⟨26144, by decide⟩,⟨26145, by decide⟩,⟨26146, by decide⟩,⟨26147, by decide⟩,⟨26148, by decide⟩,⟨26149, by decide⟩,⟨26150, by decide⟩,⟨26151, by decide⟩,⟨26152, by decide⟩]
def part4 : List (Fin 77381) := [⟨26153, by decide⟩,⟨26154, by decide⟩,⟨26155, by decide⟩,⟨26156, by decide⟩,⟨26157, by decide⟩,⟨26158, by decide⟩,⟨26159, by decide⟩,⟨26160, by decide⟩,⟨26161, by decide⟩,⟨26162, by decide⟩,⟨26163, by decide⟩,⟨26164, by decide⟩,⟨26165, by decide⟩,⟨26166, by decide⟩,⟨26167, by decide⟩,⟨26168, by decide⟩]
def part5 : List (Fin 77381) := [⟨26169, by decide⟩,⟨26170, by decide⟩,⟨26171, by decide⟩,⟨26172, by decide⟩,⟨26173, by decide⟩,⟨26174, by decide⟩,⟨26175, by decide⟩,⟨26176, by decide⟩,⟨26177, by decide⟩,⟨26178, by decide⟩,⟨26179, by decide⟩,⟨26180, by decide⟩,⟨26181, by decide⟩,⟨26182, by decide⟩,⟨26183, by decide⟩,⟨26184, by decide⟩]
def part6 : List (Fin 77381) := [⟨26185, by decide⟩,⟨26186, by decide⟩,⟨26187, by decide⟩,⟨26188, by decide⟩,⟨26189, by decide⟩,⟨26190, by decide⟩,⟨26191, by decide⟩,⟨26192, by decide⟩,⟨26193, by decide⟩,⟨26194, by decide⟩,⟨26195, by decide⟩,⟨26196, by decide⟩,⟨26197, by decide⟩,⟨26198, by decide⟩,⟨26199, by decide⟩,⟨26200, by decide⟩]
def part7 : List (Fin 77381) := [⟨26201, by decide⟩,⟨26202, by decide⟩,⟨26203, by decide⟩,⟨26204, by decide⟩,⟨26205, by decide⟩,⟨26206, by decide⟩,⟨26207, by decide⟩,⟨26208, by decide⟩,⟨26209, by decide⟩,⟨26210, by decide⟩,⟨26211, by decide⟩,⟨26212, by decide⟩,⟨26213, by decide⟩,⟨26214, by decide⟩,⟨26215, by decide⟩,⟨26216, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 26089 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 26089 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_26089

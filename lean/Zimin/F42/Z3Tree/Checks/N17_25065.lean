import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_25065`: IDs 25065 … 25192

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 25065 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_25065
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨25065, by decide⟩,⟨25066, by decide⟩,⟨25067, by decide⟩,⟨25068, by decide⟩,⟨25069, by decide⟩,⟨25070, by decide⟩,⟨25071, by decide⟩,⟨25072, by decide⟩,⟨25073, by decide⟩,⟨25074, by decide⟩,⟨25075, by decide⟩,⟨25076, by decide⟩,⟨25077, by decide⟩,⟨25078, by decide⟩,⟨25079, by decide⟩,⟨25080, by decide⟩]
def part1 : List (Fin 77381) := [⟨25081, by decide⟩,⟨25082, by decide⟩,⟨25083, by decide⟩,⟨25084, by decide⟩,⟨25085, by decide⟩,⟨25086, by decide⟩,⟨25087, by decide⟩,⟨25088, by decide⟩,⟨25089, by decide⟩,⟨25090, by decide⟩,⟨25091, by decide⟩,⟨25092, by decide⟩,⟨25093, by decide⟩,⟨25094, by decide⟩,⟨25095, by decide⟩,⟨25096, by decide⟩]
def part2 : List (Fin 77381) := [⟨25097, by decide⟩,⟨25098, by decide⟩,⟨25099, by decide⟩,⟨25100, by decide⟩,⟨25101, by decide⟩,⟨25102, by decide⟩,⟨25103, by decide⟩,⟨25104, by decide⟩,⟨25105, by decide⟩,⟨25106, by decide⟩,⟨25107, by decide⟩,⟨25108, by decide⟩,⟨25109, by decide⟩,⟨25110, by decide⟩,⟨25111, by decide⟩,⟨25112, by decide⟩]
def part3 : List (Fin 77381) := [⟨25113, by decide⟩,⟨25114, by decide⟩,⟨25115, by decide⟩,⟨25116, by decide⟩,⟨25117, by decide⟩,⟨25118, by decide⟩,⟨25119, by decide⟩,⟨25120, by decide⟩,⟨25121, by decide⟩,⟨25122, by decide⟩,⟨25123, by decide⟩,⟨25124, by decide⟩,⟨25125, by decide⟩,⟨25126, by decide⟩,⟨25127, by decide⟩,⟨25128, by decide⟩]
def part4 : List (Fin 77381) := [⟨25129, by decide⟩,⟨25130, by decide⟩,⟨25131, by decide⟩,⟨25132, by decide⟩,⟨25133, by decide⟩,⟨25134, by decide⟩,⟨25135, by decide⟩,⟨25136, by decide⟩,⟨25137, by decide⟩,⟨25138, by decide⟩,⟨25139, by decide⟩,⟨25140, by decide⟩,⟨25141, by decide⟩,⟨25142, by decide⟩,⟨25143, by decide⟩,⟨25144, by decide⟩]
def part5 : List (Fin 77381) := [⟨25145, by decide⟩,⟨25146, by decide⟩,⟨25147, by decide⟩,⟨25148, by decide⟩,⟨25149, by decide⟩,⟨25150, by decide⟩,⟨25151, by decide⟩,⟨25152, by decide⟩,⟨25153, by decide⟩,⟨25154, by decide⟩,⟨25155, by decide⟩,⟨25156, by decide⟩,⟨25157, by decide⟩,⟨25158, by decide⟩,⟨25159, by decide⟩,⟨25160, by decide⟩]
def part6 : List (Fin 77381) := [⟨25161, by decide⟩,⟨25162, by decide⟩,⟨25163, by decide⟩,⟨25164, by decide⟩,⟨25165, by decide⟩,⟨25166, by decide⟩,⟨25167, by decide⟩,⟨25168, by decide⟩,⟨25169, by decide⟩,⟨25170, by decide⟩,⟨25171, by decide⟩,⟨25172, by decide⟩,⟨25173, by decide⟩,⟨25174, by decide⟩,⟨25175, by decide⟩,⟨25176, by decide⟩]
def part7 : List (Fin 77381) := [⟨25177, by decide⟩,⟨25178, by decide⟩,⟨25179, by decide⟩,⟨25180, by decide⟩,⟨25181, by decide⟩,⟨25182, by decide⟩,⟨25183, by decide⟩,⟨25184, by decide⟩,⟨25185, by decide⟩,⟨25186, by decide⟩,⟨25187, by decide⟩,⟨25188, by decide⟩,⟨25189, by decide⟩,⟨25190, by decide⟩,⟨25191, by decide⟩,⟨25192, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 25065 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 25065 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_25065

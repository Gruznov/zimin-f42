import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_18059`: IDs 18059 … 18186

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 18059 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_18059
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨18059, by decide⟩,⟨18060, by decide⟩,⟨18061, by decide⟩,⟨18062, by decide⟩,⟨18063, by decide⟩,⟨18064, by decide⟩,⟨18065, by decide⟩,⟨18066, by decide⟩,⟨18067, by decide⟩,⟨18068, by decide⟩,⟨18069, by decide⟩,⟨18070, by decide⟩,⟨18071, by decide⟩,⟨18072, by decide⟩,⟨18073, by decide⟩,⟨18074, by decide⟩]
def part1 : List (Fin 77381) := [⟨18075, by decide⟩,⟨18076, by decide⟩,⟨18077, by decide⟩,⟨18078, by decide⟩,⟨18079, by decide⟩,⟨18080, by decide⟩,⟨18081, by decide⟩,⟨18082, by decide⟩,⟨18083, by decide⟩,⟨18084, by decide⟩,⟨18085, by decide⟩,⟨18086, by decide⟩,⟨18087, by decide⟩,⟨18088, by decide⟩,⟨18089, by decide⟩,⟨18090, by decide⟩]
def part2 : List (Fin 77381) := [⟨18091, by decide⟩,⟨18092, by decide⟩,⟨18093, by decide⟩,⟨18094, by decide⟩,⟨18095, by decide⟩,⟨18096, by decide⟩,⟨18097, by decide⟩,⟨18098, by decide⟩,⟨18099, by decide⟩,⟨18100, by decide⟩,⟨18101, by decide⟩,⟨18102, by decide⟩,⟨18103, by decide⟩,⟨18104, by decide⟩,⟨18105, by decide⟩,⟨18106, by decide⟩]
def part3 : List (Fin 77381) := [⟨18107, by decide⟩,⟨18108, by decide⟩,⟨18109, by decide⟩,⟨18110, by decide⟩,⟨18111, by decide⟩,⟨18112, by decide⟩,⟨18113, by decide⟩,⟨18114, by decide⟩,⟨18115, by decide⟩,⟨18116, by decide⟩,⟨18117, by decide⟩,⟨18118, by decide⟩,⟨18119, by decide⟩,⟨18120, by decide⟩,⟨18121, by decide⟩,⟨18122, by decide⟩]
def part4 : List (Fin 77381) := [⟨18123, by decide⟩,⟨18124, by decide⟩,⟨18125, by decide⟩,⟨18126, by decide⟩,⟨18127, by decide⟩,⟨18128, by decide⟩,⟨18129, by decide⟩,⟨18130, by decide⟩,⟨18131, by decide⟩,⟨18132, by decide⟩,⟨18133, by decide⟩,⟨18134, by decide⟩,⟨18135, by decide⟩,⟨18136, by decide⟩,⟨18137, by decide⟩,⟨18138, by decide⟩]
def part5 : List (Fin 77381) := [⟨18139, by decide⟩,⟨18140, by decide⟩,⟨18141, by decide⟩,⟨18142, by decide⟩,⟨18143, by decide⟩,⟨18144, by decide⟩,⟨18145, by decide⟩,⟨18146, by decide⟩,⟨18147, by decide⟩,⟨18148, by decide⟩,⟨18149, by decide⟩,⟨18150, by decide⟩,⟨18151, by decide⟩,⟨18152, by decide⟩,⟨18153, by decide⟩,⟨18154, by decide⟩]
def part6 : List (Fin 77381) := [⟨18155, by decide⟩,⟨18156, by decide⟩,⟨18157, by decide⟩,⟨18158, by decide⟩,⟨18159, by decide⟩,⟨18160, by decide⟩,⟨18161, by decide⟩,⟨18162, by decide⟩,⟨18163, by decide⟩,⟨18164, by decide⟩,⟨18165, by decide⟩,⟨18166, by decide⟩,⟨18167, by decide⟩,⟨18168, by decide⟩,⟨18169, by decide⟩,⟨18170, by decide⟩]
def part7 : List (Fin 77381) := [⟨18171, by decide⟩,⟨18172, by decide⟩,⟨18173, by decide⟩,⟨18174, by decide⟩,⟨18175, by decide⟩,⟨18176, by decide⟩,⟨18177, by decide⟩,⟨18178, by decide⟩,⟨18179, by decide⟩,⟨18180, by decide⟩,⟨18181, by decide⟩,⟨18182, by decide⟩,⟨18183, by decide⟩,⟨18184, by decide⟩,⟨18185, by decide⟩,⟨18186, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 18059 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 18059 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_18059

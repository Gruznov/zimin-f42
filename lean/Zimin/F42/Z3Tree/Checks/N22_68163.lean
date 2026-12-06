import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_68163`: IDs 68163 … 68186

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 68163 24`, proved in 2 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_68163
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨68163, by decide⟩,⟨68164, by decide⟩,⟨68165, by decide⟩,⟨68166, by decide⟩,⟨68167, by decide⟩,⟨68168, by decide⟩,⟨68169, by decide⟩,⟨68170, by decide⟩,⟨68171, by decide⟩,⟨68172, by decide⟩,⟨68173, by decide⟩,⟨68174, by decide⟩,⟨68175, by decide⟩,⟨68176, by decide⟩,⟨68177, by decide⟩,⟨68178, by decide⟩]
def part1 : List (Fin 77381) := [⟨68179, by decide⟩,⟨68180, by decide⟩,⟨68181, by decide⟩,⟨68182, by decide⟩,⟨68183, by decide⟩,⟨68184, by decide⟩,⟨68185, by decide⟩,⟨68186, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ ([]))
theorem parts_exact : allParts = blockIds 68163 24 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 68163 24) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ ([]))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 ([])).mpr ⟨part1_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_68163

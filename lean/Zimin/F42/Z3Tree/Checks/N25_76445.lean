import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N25_76445`: IDs 76445 … 76468

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 76445 24`, proved in 2 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N25_76445
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨76445, by decide⟩,⟨76446, by decide⟩,⟨76447, by decide⟩,⟨76448, by decide⟩,⟨76449, by decide⟩,⟨76450, by decide⟩,⟨76451, by decide⟩,⟨76452, by decide⟩,⟨76453, by decide⟩,⟨76454, by decide⟩,⟨76455, by decide⟩,⟨76456, by decide⟩,⟨76457, by decide⟩,⟨76458, by decide⟩,⟨76459, by decide⟩,⟨76460, by decide⟩]
def part1 : List (Fin 77381) := [⟨76461, by decide⟩,⟨76462, by decide⟩,⟨76463, by decide⟩,⟨76464, by decide⟩,⟨76465, by decide⟩,⟨76466, by decide⟩,⟨76467, by decide⟩,⟨76468, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ ([]))
theorem parts_exact : allParts = blockIds 76445 24 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 76445 24) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ ([]))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 ([])).mpr ⟨part1_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩
end Zimin.F42.Z3Tree.Checks.N25_76445

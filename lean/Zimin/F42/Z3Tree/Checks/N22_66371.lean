import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_66371`: IDs 66371 … 66498

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 66371 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_66371
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨66371, by decide⟩,⟨66372, by decide⟩,⟨66373, by decide⟩,⟨66374, by decide⟩,⟨66375, by decide⟩,⟨66376, by decide⟩,⟨66377, by decide⟩,⟨66378, by decide⟩,⟨66379, by decide⟩,⟨66380, by decide⟩,⟨66381, by decide⟩,⟨66382, by decide⟩,⟨66383, by decide⟩,⟨66384, by decide⟩,⟨66385, by decide⟩,⟨66386, by decide⟩]
def part1 : List (Fin 77381) := [⟨66387, by decide⟩,⟨66388, by decide⟩,⟨66389, by decide⟩,⟨66390, by decide⟩,⟨66391, by decide⟩,⟨66392, by decide⟩,⟨66393, by decide⟩,⟨66394, by decide⟩,⟨66395, by decide⟩,⟨66396, by decide⟩,⟨66397, by decide⟩,⟨66398, by decide⟩,⟨66399, by decide⟩,⟨66400, by decide⟩,⟨66401, by decide⟩,⟨66402, by decide⟩]
def part2 : List (Fin 77381) := [⟨66403, by decide⟩,⟨66404, by decide⟩,⟨66405, by decide⟩,⟨66406, by decide⟩,⟨66407, by decide⟩,⟨66408, by decide⟩,⟨66409, by decide⟩,⟨66410, by decide⟩,⟨66411, by decide⟩,⟨66412, by decide⟩,⟨66413, by decide⟩,⟨66414, by decide⟩,⟨66415, by decide⟩,⟨66416, by decide⟩,⟨66417, by decide⟩,⟨66418, by decide⟩]
def part3 : List (Fin 77381) := [⟨66419, by decide⟩,⟨66420, by decide⟩,⟨66421, by decide⟩,⟨66422, by decide⟩,⟨66423, by decide⟩,⟨66424, by decide⟩,⟨66425, by decide⟩,⟨66426, by decide⟩,⟨66427, by decide⟩,⟨66428, by decide⟩,⟨66429, by decide⟩,⟨66430, by decide⟩,⟨66431, by decide⟩,⟨66432, by decide⟩,⟨66433, by decide⟩,⟨66434, by decide⟩]
def part4 : List (Fin 77381) := [⟨66435, by decide⟩,⟨66436, by decide⟩,⟨66437, by decide⟩,⟨66438, by decide⟩,⟨66439, by decide⟩,⟨66440, by decide⟩,⟨66441, by decide⟩,⟨66442, by decide⟩,⟨66443, by decide⟩,⟨66444, by decide⟩,⟨66445, by decide⟩,⟨66446, by decide⟩,⟨66447, by decide⟩,⟨66448, by decide⟩,⟨66449, by decide⟩,⟨66450, by decide⟩]
def part5 : List (Fin 77381) := [⟨66451, by decide⟩,⟨66452, by decide⟩,⟨66453, by decide⟩,⟨66454, by decide⟩,⟨66455, by decide⟩,⟨66456, by decide⟩,⟨66457, by decide⟩,⟨66458, by decide⟩,⟨66459, by decide⟩,⟨66460, by decide⟩,⟨66461, by decide⟩,⟨66462, by decide⟩,⟨66463, by decide⟩,⟨66464, by decide⟩,⟨66465, by decide⟩,⟨66466, by decide⟩]
def part6 : List (Fin 77381) := [⟨66467, by decide⟩,⟨66468, by decide⟩,⟨66469, by decide⟩,⟨66470, by decide⟩,⟨66471, by decide⟩,⟨66472, by decide⟩,⟨66473, by decide⟩,⟨66474, by decide⟩,⟨66475, by decide⟩,⟨66476, by decide⟩,⟨66477, by decide⟩,⟨66478, by decide⟩,⟨66479, by decide⟩,⟨66480, by decide⟩,⟨66481, by decide⟩,⟨66482, by decide⟩]
def part7 : List (Fin 77381) := [⟨66483, by decide⟩,⟨66484, by decide⟩,⟨66485, by decide⟩,⟨66486, by decide⟩,⟨66487, by decide⟩,⟨66488, by decide⟩,⟨66489, by decide⟩,⟨66490, by decide⟩,⟨66491, by decide⟩,⟨66492, by decide⟩,⟨66493, by decide⟩,⟨66494, by decide⟩,⟨66495, by decide⟩,⟨66496, by decide⟩,⟨66497, by decide⟩,⟨66498, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 66371 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 66371 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_66371

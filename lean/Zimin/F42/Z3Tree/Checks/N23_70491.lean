import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_70491`: IDs 70491 … 70618

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 70491 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_70491
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨70491, by decide⟩,⟨70492, by decide⟩,⟨70493, by decide⟩,⟨70494, by decide⟩,⟨70495, by decide⟩,⟨70496, by decide⟩,⟨70497, by decide⟩,⟨70498, by decide⟩,⟨70499, by decide⟩,⟨70500, by decide⟩,⟨70501, by decide⟩,⟨70502, by decide⟩,⟨70503, by decide⟩,⟨70504, by decide⟩,⟨70505, by decide⟩,⟨70506, by decide⟩]
def part1 : List (Fin 77381) := [⟨70507, by decide⟩,⟨70508, by decide⟩,⟨70509, by decide⟩,⟨70510, by decide⟩,⟨70511, by decide⟩,⟨70512, by decide⟩,⟨70513, by decide⟩,⟨70514, by decide⟩,⟨70515, by decide⟩,⟨70516, by decide⟩,⟨70517, by decide⟩,⟨70518, by decide⟩,⟨70519, by decide⟩,⟨70520, by decide⟩,⟨70521, by decide⟩,⟨70522, by decide⟩]
def part2 : List (Fin 77381) := [⟨70523, by decide⟩,⟨70524, by decide⟩,⟨70525, by decide⟩,⟨70526, by decide⟩,⟨70527, by decide⟩,⟨70528, by decide⟩,⟨70529, by decide⟩,⟨70530, by decide⟩,⟨70531, by decide⟩,⟨70532, by decide⟩,⟨70533, by decide⟩,⟨70534, by decide⟩,⟨70535, by decide⟩,⟨70536, by decide⟩,⟨70537, by decide⟩,⟨70538, by decide⟩]
def part3 : List (Fin 77381) := [⟨70539, by decide⟩,⟨70540, by decide⟩,⟨70541, by decide⟩,⟨70542, by decide⟩,⟨70543, by decide⟩,⟨70544, by decide⟩,⟨70545, by decide⟩,⟨70546, by decide⟩,⟨70547, by decide⟩,⟨70548, by decide⟩,⟨70549, by decide⟩,⟨70550, by decide⟩,⟨70551, by decide⟩,⟨70552, by decide⟩,⟨70553, by decide⟩,⟨70554, by decide⟩]
def part4 : List (Fin 77381) := [⟨70555, by decide⟩,⟨70556, by decide⟩,⟨70557, by decide⟩,⟨70558, by decide⟩,⟨70559, by decide⟩,⟨70560, by decide⟩,⟨70561, by decide⟩,⟨70562, by decide⟩,⟨70563, by decide⟩,⟨70564, by decide⟩,⟨70565, by decide⟩,⟨70566, by decide⟩,⟨70567, by decide⟩,⟨70568, by decide⟩,⟨70569, by decide⟩,⟨70570, by decide⟩]
def part5 : List (Fin 77381) := [⟨70571, by decide⟩,⟨70572, by decide⟩,⟨70573, by decide⟩,⟨70574, by decide⟩,⟨70575, by decide⟩,⟨70576, by decide⟩,⟨70577, by decide⟩,⟨70578, by decide⟩,⟨70579, by decide⟩,⟨70580, by decide⟩,⟨70581, by decide⟩,⟨70582, by decide⟩,⟨70583, by decide⟩,⟨70584, by decide⟩,⟨70585, by decide⟩,⟨70586, by decide⟩]
def part6 : List (Fin 77381) := [⟨70587, by decide⟩,⟨70588, by decide⟩,⟨70589, by decide⟩,⟨70590, by decide⟩,⟨70591, by decide⟩,⟨70592, by decide⟩,⟨70593, by decide⟩,⟨70594, by decide⟩,⟨70595, by decide⟩,⟨70596, by decide⟩,⟨70597, by decide⟩,⟨70598, by decide⟩,⟨70599, by decide⟩,⟨70600, by decide⟩,⟨70601, by decide⟩,⟨70602, by decide⟩]
def part7 : List (Fin 77381) := [⟨70603, by decide⟩,⟨70604, by decide⟩,⟨70605, by decide⟩,⟨70606, by decide⟩,⟨70607, by decide⟩,⟨70608, by decide⟩,⟨70609, by decide⟩,⟨70610, by decide⟩,⟨70611, by decide⟩,⟨70612, by decide⟩,⟨70613, by decide⟩,⟨70614, by decide⟩,⟨70615, by decide⟩,⟨70616, by decide⟩,⟨70617, by decide⟩,⟨70618, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 70491 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 70491 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_70491

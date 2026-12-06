import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_51539`: IDs 51539 … 51666

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 51539 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_51539
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨51539, by decide⟩,⟨51540, by decide⟩,⟨51541, by decide⟩,⟨51542, by decide⟩,⟨51543, by decide⟩,⟨51544, by decide⟩,⟨51545, by decide⟩,⟨51546, by decide⟩,⟨51547, by decide⟩,⟨51548, by decide⟩,⟨51549, by decide⟩,⟨51550, by decide⟩,⟨51551, by decide⟩,⟨51552, by decide⟩,⟨51553, by decide⟩,⟨51554, by decide⟩]
def part1 : List (Fin 77381) := [⟨51555, by decide⟩,⟨51556, by decide⟩,⟨51557, by decide⟩,⟨51558, by decide⟩,⟨51559, by decide⟩,⟨51560, by decide⟩,⟨51561, by decide⟩,⟨51562, by decide⟩,⟨51563, by decide⟩,⟨51564, by decide⟩,⟨51565, by decide⟩,⟨51566, by decide⟩,⟨51567, by decide⟩,⟨51568, by decide⟩,⟨51569, by decide⟩,⟨51570, by decide⟩]
def part2 : List (Fin 77381) := [⟨51571, by decide⟩,⟨51572, by decide⟩,⟨51573, by decide⟩,⟨51574, by decide⟩,⟨51575, by decide⟩,⟨51576, by decide⟩,⟨51577, by decide⟩,⟨51578, by decide⟩,⟨51579, by decide⟩,⟨51580, by decide⟩,⟨51581, by decide⟩,⟨51582, by decide⟩,⟨51583, by decide⟩,⟨51584, by decide⟩,⟨51585, by decide⟩,⟨51586, by decide⟩]
def part3 : List (Fin 77381) := [⟨51587, by decide⟩,⟨51588, by decide⟩,⟨51589, by decide⟩,⟨51590, by decide⟩,⟨51591, by decide⟩,⟨51592, by decide⟩,⟨51593, by decide⟩,⟨51594, by decide⟩,⟨51595, by decide⟩,⟨51596, by decide⟩,⟨51597, by decide⟩,⟨51598, by decide⟩,⟨51599, by decide⟩,⟨51600, by decide⟩,⟨51601, by decide⟩,⟨51602, by decide⟩]
def part4 : List (Fin 77381) := [⟨51603, by decide⟩,⟨51604, by decide⟩,⟨51605, by decide⟩,⟨51606, by decide⟩,⟨51607, by decide⟩,⟨51608, by decide⟩,⟨51609, by decide⟩,⟨51610, by decide⟩,⟨51611, by decide⟩,⟨51612, by decide⟩,⟨51613, by decide⟩,⟨51614, by decide⟩,⟨51615, by decide⟩,⟨51616, by decide⟩,⟨51617, by decide⟩,⟨51618, by decide⟩]
def part5 : List (Fin 77381) := [⟨51619, by decide⟩,⟨51620, by decide⟩,⟨51621, by decide⟩,⟨51622, by decide⟩,⟨51623, by decide⟩,⟨51624, by decide⟩,⟨51625, by decide⟩,⟨51626, by decide⟩,⟨51627, by decide⟩,⟨51628, by decide⟩,⟨51629, by decide⟩,⟨51630, by decide⟩,⟨51631, by decide⟩,⟨51632, by decide⟩,⟨51633, by decide⟩,⟨51634, by decide⟩]
def part6 : List (Fin 77381) := [⟨51635, by decide⟩,⟨51636, by decide⟩,⟨51637, by decide⟩,⟨51638, by decide⟩,⟨51639, by decide⟩,⟨51640, by decide⟩,⟨51641, by decide⟩,⟨51642, by decide⟩,⟨51643, by decide⟩,⟨51644, by decide⟩,⟨51645, by decide⟩,⟨51646, by decide⟩,⟨51647, by decide⟩,⟨51648, by decide⟩,⟨51649, by decide⟩,⟨51650, by decide⟩]
def part7 : List (Fin 77381) := [⟨51651, by decide⟩,⟨51652, by decide⟩,⟨51653, by decide⟩,⟨51654, by decide⟩,⟨51655, by decide⟩,⟨51656, by decide⟩,⟨51657, by decide⟩,⟨51658, by decide⟩,⟨51659, by decide⟩,⟨51660, by decide⟩,⟨51661, by decide⟩,⟨51662, by decide⟩,⟨51663, by decide⟩,⟨51664, by decide⟩,⟨51665, by decide⟩,⟨51666, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 51539 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 51539 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_51539

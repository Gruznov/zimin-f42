import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_62531`: IDs 62531 … 62658

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 62531 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_62531
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨62531, by decide⟩,⟨62532, by decide⟩,⟨62533, by decide⟩,⟨62534, by decide⟩,⟨62535, by decide⟩,⟨62536, by decide⟩,⟨62537, by decide⟩,⟨62538, by decide⟩,⟨62539, by decide⟩,⟨62540, by decide⟩,⟨62541, by decide⟩,⟨62542, by decide⟩,⟨62543, by decide⟩,⟨62544, by decide⟩,⟨62545, by decide⟩,⟨62546, by decide⟩]
def part1 : List (Fin 77381) := [⟨62547, by decide⟩,⟨62548, by decide⟩,⟨62549, by decide⟩,⟨62550, by decide⟩,⟨62551, by decide⟩,⟨62552, by decide⟩,⟨62553, by decide⟩,⟨62554, by decide⟩,⟨62555, by decide⟩,⟨62556, by decide⟩,⟨62557, by decide⟩,⟨62558, by decide⟩,⟨62559, by decide⟩,⟨62560, by decide⟩,⟨62561, by decide⟩,⟨62562, by decide⟩]
def part2 : List (Fin 77381) := [⟨62563, by decide⟩,⟨62564, by decide⟩,⟨62565, by decide⟩,⟨62566, by decide⟩,⟨62567, by decide⟩,⟨62568, by decide⟩,⟨62569, by decide⟩,⟨62570, by decide⟩,⟨62571, by decide⟩,⟨62572, by decide⟩,⟨62573, by decide⟩,⟨62574, by decide⟩,⟨62575, by decide⟩,⟨62576, by decide⟩,⟨62577, by decide⟩,⟨62578, by decide⟩]
def part3 : List (Fin 77381) := [⟨62579, by decide⟩,⟨62580, by decide⟩,⟨62581, by decide⟩,⟨62582, by decide⟩,⟨62583, by decide⟩,⟨62584, by decide⟩,⟨62585, by decide⟩,⟨62586, by decide⟩,⟨62587, by decide⟩,⟨62588, by decide⟩,⟨62589, by decide⟩,⟨62590, by decide⟩,⟨62591, by decide⟩,⟨62592, by decide⟩,⟨62593, by decide⟩,⟨62594, by decide⟩]
def part4 : List (Fin 77381) := [⟨62595, by decide⟩,⟨62596, by decide⟩,⟨62597, by decide⟩,⟨62598, by decide⟩,⟨62599, by decide⟩,⟨62600, by decide⟩,⟨62601, by decide⟩,⟨62602, by decide⟩,⟨62603, by decide⟩,⟨62604, by decide⟩,⟨62605, by decide⟩,⟨62606, by decide⟩,⟨62607, by decide⟩,⟨62608, by decide⟩,⟨62609, by decide⟩,⟨62610, by decide⟩]
def part5 : List (Fin 77381) := [⟨62611, by decide⟩,⟨62612, by decide⟩,⟨62613, by decide⟩,⟨62614, by decide⟩,⟨62615, by decide⟩,⟨62616, by decide⟩,⟨62617, by decide⟩,⟨62618, by decide⟩,⟨62619, by decide⟩,⟨62620, by decide⟩,⟨62621, by decide⟩,⟨62622, by decide⟩,⟨62623, by decide⟩,⟨62624, by decide⟩,⟨62625, by decide⟩,⟨62626, by decide⟩]
def part6 : List (Fin 77381) := [⟨62627, by decide⟩,⟨62628, by decide⟩,⟨62629, by decide⟩,⟨62630, by decide⟩,⟨62631, by decide⟩,⟨62632, by decide⟩,⟨62633, by decide⟩,⟨62634, by decide⟩,⟨62635, by decide⟩,⟨62636, by decide⟩,⟨62637, by decide⟩,⟨62638, by decide⟩,⟨62639, by decide⟩,⟨62640, by decide⟩,⟨62641, by decide⟩,⟨62642, by decide⟩]
def part7 : List (Fin 77381) := [⟨62643, by decide⟩,⟨62644, by decide⟩,⟨62645, by decide⟩,⟨62646, by decide⟩,⟨62647, by decide⟩,⟨62648, by decide⟩,⟨62649, by decide⟩,⟨62650, by decide⟩,⟨62651, by decide⟩,⟨62652, by decide⟩,⟨62653, by decide⟩,⟨62654, by decide⟩,⟨62655, by decide⟩,⟨62656, by decide⟩,⟨62657, by decide⟩,⟨62658, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 62531 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 62531 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_62531

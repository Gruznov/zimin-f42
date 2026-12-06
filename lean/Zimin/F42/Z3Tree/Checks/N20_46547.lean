import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_46547`: IDs 46547 … 46674

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 46547 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_46547
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨46547, by decide⟩,⟨46548, by decide⟩,⟨46549, by decide⟩,⟨46550, by decide⟩,⟨46551, by decide⟩,⟨46552, by decide⟩,⟨46553, by decide⟩,⟨46554, by decide⟩,⟨46555, by decide⟩,⟨46556, by decide⟩,⟨46557, by decide⟩,⟨46558, by decide⟩,⟨46559, by decide⟩,⟨46560, by decide⟩,⟨46561, by decide⟩,⟨46562, by decide⟩]
def part1 : List (Fin 77381) := [⟨46563, by decide⟩,⟨46564, by decide⟩,⟨46565, by decide⟩,⟨46566, by decide⟩,⟨46567, by decide⟩,⟨46568, by decide⟩,⟨46569, by decide⟩,⟨46570, by decide⟩,⟨46571, by decide⟩,⟨46572, by decide⟩,⟨46573, by decide⟩,⟨46574, by decide⟩,⟨46575, by decide⟩,⟨46576, by decide⟩,⟨46577, by decide⟩,⟨46578, by decide⟩]
def part2 : List (Fin 77381) := [⟨46579, by decide⟩,⟨46580, by decide⟩,⟨46581, by decide⟩,⟨46582, by decide⟩,⟨46583, by decide⟩,⟨46584, by decide⟩,⟨46585, by decide⟩,⟨46586, by decide⟩,⟨46587, by decide⟩,⟨46588, by decide⟩,⟨46589, by decide⟩,⟨46590, by decide⟩,⟨46591, by decide⟩,⟨46592, by decide⟩,⟨46593, by decide⟩,⟨46594, by decide⟩]
def part3 : List (Fin 77381) := [⟨46595, by decide⟩,⟨46596, by decide⟩,⟨46597, by decide⟩,⟨46598, by decide⟩,⟨46599, by decide⟩,⟨46600, by decide⟩,⟨46601, by decide⟩,⟨46602, by decide⟩,⟨46603, by decide⟩,⟨46604, by decide⟩,⟨46605, by decide⟩,⟨46606, by decide⟩,⟨46607, by decide⟩,⟨46608, by decide⟩,⟨46609, by decide⟩,⟨46610, by decide⟩]
def part4 : List (Fin 77381) := [⟨46611, by decide⟩,⟨46612, by decide⟩,⟨46613, by decide⟩,⟨46614, by decide⟩,⟨46615, by decide⟩,⟨46616, by decide⟩,⟨46617, by decide⟩,⟨46618, by decide⟩,⟨46619, by decide⟩,⟨46620, by decide⟩,⟨46621, by decide⟩,⟨46622, by decide⟩,⟨46623, by decide⟩,⟨46624, by decide⟩,⟨46625, by decide⟩,⟨46626, by decide⟩]
def part5 : List (Fin 77381) := [⟨46627, by decide⟩,⟨46628, by decide⟩,⟨46629, by decide⟩,⟨46630, by decide⟩,⟨46631, by decide⟩,⟨46632, by decide⟩,⟨46633, by decide⟩,⟨46634, by decide⟩,⟨46635, by decide⟩,⟨46636, by decide⟩,⟨46637, by decide⟩,⟨46638, by decide⟩,⟨46639, by decide⟩,⟨46640, by decide⟩,⟨46641, by decide⟩,⟨46642, by decide⟩]
def part6 : List (Fin 77381) := [⟨46643, by decide⟩,⟨46644, by decide⟩,⟨46645, by decide⟩,⟨46646, by decide⟩,⟨46647, by decide⟩,⟨46648, by decide⟩,⟨46649, by decide⟩,⟨46650, by decide⟩,⟨46651, by decide⟩,⟨46652, by decide⟩,⟨46653, by decide⟩,⟨46654, by decide⟩,⟨46655, by decide⟩,⟨46656, by decide⟩,⟨46657, by decide⟩,⟨46658, by decide⟩]
def part7 : List (Fin 77381) := [⟨46659, by decide⟩,⟨46660, by decide⟩,⟨46661, by decide⟩,⟨46662, by decide⟩,⟨46663, by decide⟩,⟨46664, by decide⟩,⟨46665, by decide⟩,⟨46666, by decide⟩,⟨46667, by decide⟩,⟨46668, by decide⟩,⟨46669, by decide⟩,⟨46670, by decide⟩,⟨46671, by decide⟩,⟨46672, by decide⟩,⟨46673, by decide⟩,⟨46674, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 46547 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 46547 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_46547

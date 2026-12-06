import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_72519`: IDs 72519 … 72646

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 72519 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_72519
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨72519, by decide⟩,⟨72520, by decide⟩,⟨72521, by decide⟩,⟨72522, by decide⟩,⟨72523, by decide⟩,⟨72524, by decide⟩,⟨72525, by decide⟩,⟨72526, by decide⟩,⟨72527, by decide⟩,⟨72528, by decide⟩,⟨72529, by decide⟩,⟨72530, by decide⟩,⟨72531, by decide⟩,⟨72532, by decide⟩,⟨72533, by decide⟩,⟨72534, by decide⟩]
def part1 : List (Fin 77381) := [⟨72535, by decide⟩,⟨72536, by decide⟩,⟨72537, by decide⟩,⟨72538, by decide⟩,⟨72539, by decide⟩,⟨72540, by decide⟩,⟨72541, by decide⟩,⟨72542, by decide⟩,⟨72543, by decide⟩,⟨72544, by decide⟩,⟨72545, by decide⟩,⟨72546, by decide⟩,⟨72547, by decide⟩,⟨72548, by decide⟩,⟨72549, by decide⟩,⟨72550, by decide⟩]
def part2 : List (Fin 77381) := [⟨72551, by decide⟩,⟨72552, by decide⟩,⟨72553, by decide⟩,⟨72554, by decide⟩,⟨72555, by decide⟩,⟨72556, by decide⟩,⟨72557, by decide⟩,⟨72558, by decide⟩,⟨72559, by decide⟩,⟨72560, by decide⟩,⟨72561, by decide⟩,⟨72562, by decide⟩,⟨72563, by decide⟩,⟨72564, by decide⟩,⟨72565, by decide⟩,⟨72566, by decide⟩]
def part3 : List (Fin 77381) := [⟨72567, by decide⟩,⟨72568, by decide⟩,⟨72569, by decide⟩,⟨72570, by decide⟩,⟨72571, by decide⟩,⟨72572, by decide⟩,⟨72573, by decide⟩,⟨72574, by decide⟩,⟨72575, by decide⟩,⟨72576, by decide⟩,⟨72577, by decide⟩,⟨72578, by decide⟩,⟨72579, by decide⟩,⟨72580, by decide⟩,⟨72581, by decide⟩,⟨72582, by decide⟩]
def part4 : List (Fin 77381) := [⟨72583, by decide⟩,⟨72584, by decide⟩,⟨72585, by decide⟩,⟨72586, by decide⟩,⟨72587, by decide⟩,⟨72588, by decide⟩,⟨72589, by decide⟩,⟨72590, by decide⟩,⟨72591, by decide⟩,⟨72592, by decide⟩,⟨72593, by decide⟩,⟨72594, by decide⟩,⟨72595, by decide⟩,⟨72596, by decide⟩,⟨72597, by decide⟩,⟨72598, by decide⟩]
def part5 : List (Fin 77381) := [⟨72599, by decide⟩,⟨72600, by decide⟩,⟨72601, by decide⟩,⟨72602, by decide⟩,⟨72603, by decide⟩,⟨72604, by decide⟩,⟨72605, by decide⟩,⟨72606, by decide⟩,⟨72607, by decide⟩,⟨72608, by decide⟩,⟨72609, by decide⟩,⟨72610, by decide⟩,⟨72611, by decide⟩,⟨72612, by decide⟩,⟨72613, by decide⟩,⟨72614, by decide⟩]
def part6 : List (Fin 77381) := [⟨72615, by decide⟩,⟨72616, by decide⟩,⟨72617, by decide⟩,⟨72618, by decide⟩,⟨72619, by decide⟩,⟨72620, by decide⟩,⟨72621, by decide⟩,⟨72622, by decide⟩,⟨72623, by decide⟩,⟨72624, by decide⟩,⟨72625, by decide⟩,⟨72626, by decide⟩,⟨72627, by decide⟩,⟨72628, by decide⟩,⟨72629, by decide⟩,⟨72630, by decide⟩]
def part7 : List (Fin 77381) := [⟨72631, by decide⟩,⟨72632, by decide⟩,⟨72633, by decide⟩,⟨72634, by decide⟩,⟨72635, by decide⟩,⟨72636, by decide⟩,⟨72637, by decide⟩,⟨72638, by decide⟩,⟨72639, by decide⟩,⟨72640, by decide⟩,⟨72641, by decide⟩,⟨72642, by decide⟩,⟨72643, by decide⟩,⟨72644, by decide⟩,⟨72645, by decide⟩,⟨72646, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 72519 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 72519 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_72519

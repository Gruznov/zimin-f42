import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_66499`: IDs 66499 … 66626

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 66499 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_66499
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨66499, by decide⟩,⟨66500, by decide⟩,⟨66501, by decide⟩,⟨66502, by decide⟩,⟨66503, by decide⟩,⟨66504, by decide⟩,⟨66505, by decide⟩,⟨66506, by decide⟩,⟨66507, by decide⟩,⟨66508, by decide⟩,⟨66509, by decide⟩,⟨66510, by decide⟩,⟨66511, by decide⟩,⟨66512, by decide⟩,⟨66513, by decide⟩,⟨66514, by decide⟩]
def part1 : List (Fin 77381) := [⟨66515, by decide⟩,⟨66516, by decide⟩,⟨66517, by decide⟩,⟨66518, by decide⟩,⟨66519, by decide⟩,⟨66520, by decide⟩,⟨66521, by decide⟩,⟨66522, by decide⟩,⟨66523, by decide⟩,⟨66524, by decide⟩,⟨66525, by decide⟩,⟨66526, by decide⟩,⟨66527, by decide⟩,⟨66528, by decide⟩,⟨66529, by decide⟩,⟨66530, by decide⟩]
def part2 : List (Fin 77381) := [⟨66531, by decide⟩,⟨66532, by decide⟩,⟨66533, by decide⟩,⟨66534, by decide⟩,⟨66535, by decide⟩,⟨66536, by decide⟩,⟨66537, by decide⟩,⟨66538, by decide⟩,⟨66539, by decide⟩,⟨66540, by decide⟩,⟨66541, by decide⟩,⟨66542, by decide⟩,⟨66543, by decide⟩,⟨66544, by decide⟩,⟨66545, by decide⟩,⟨66546, by decide⟩]
def part3 : List (Fin 77381) := [⟨66547, by decide⟩,⟨66548, by decide⟩,⟨66549, by decide⟩,⟨66550, by decide⟩,⟨66551, by decide⟩,⟨66552, by decide⟩,⟨66553, by decide⟩,⟨66554, by decide⟩,⟨66555, by decide⟩,⟨66556, by decide⟩,⟨66557, by decide⟩,⟨66558, by decide⟩,⟨66559, by decide⟩,⟨66560, by decide⟩,⟨66561, by decide⟩,⟨66562, by decide⟩]
def part4 : List (Fin 77381) := [⟨66563, by decide⟩,⟨66564, by decide⟩,⟨66565, by decide⟩,⟨66566, by decide⟩,⟨66567, by decide⟩,⟨66568, by decide⟩,⟨66569, by decide⟩,⟨66570, by decide⟩,⟨66571, by decide⟩,⟨66572, by decide⟩,⟨66573, by decide⟩,⟨66574, by decide⟩,⟨66575, by decide⟩,⟨66576, by decide⟩,⟨66577, by decide⟩,⟨66578, by decide⟩]
def part5 : List (Fin 77381) := [⟨66579, by decide⟩,⟨66580, by decide⟩,⟨66581, by decide⟩,⟨66582, by decide⟩,⟨66583, by decide⟩,⟨66584, by decide⟩,⟨66585, by decide⟩,⟨66586, by decide⟩,⟨66587, by decide⟩,⟨66588, by decide⟩,⟨66589, by decide⟩,⟨66590, by decide⟩,⟨66591, by decide⟩,⟨66592, by decide⟩,⟨66593, by decide⟩,⟨66594, by decide⟩]
def part6 : List (Fin 77381) := [⟨66595, by decide⟩,⟨66596, by decide⟩,⟨66597, by decide⟩,⟨66598, by decide⟩,⟨66599, by decide⟩,⟨66600, by decide⟩,⟨66601, by decide⟩,⟨66602, by decide⟩,⟨66603, by decide⟩,⟨66604, by decide⟩,⟨66605, by decide⟩,⟨66606, by decide⟩,⟨66607, by decide⟩,⟨66608, by decide⟩,⟨66609, by decide⟩,⟨66610, by decide⟩]
def part7 : List (Fin 77381) := [⟨66611, by decide⟩,⟨66612, by decide⟩,⟨66613, by decide⟩,⟨66614, by decide⟩,⟨66615, by decide⟩,⟨66616, by decide⟩,⟨66617, by decide⟩,⟨66618, by decide⟩,⟨66619, by decide⟩,⟨66620, by decide⟩,⟨66621, by decide⟩,⟨66622, by decide⟩,⟨66623, by decide⟩,⟨66624, by decide⟩,⟨66625, by decide⟩,⟨66626, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 66499 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 66499 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_66499

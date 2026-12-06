import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_21481`: IDs 21481 … 21608

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 21481 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_21481
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨21481, by decide⟩,⟨21482, by decide⟩,⟨21483, by decide⟩,⟨21484, by decide⟩,⟨21485, by decide⟩,⟨21486, by decide⟩,⟨21487, by decide⟩,⟨21488, by decide⟩,⟨21489, by decide⟩,⟨21490, by decide⟩,⟨21491, by decide⟩,⟨21492, by decide⟩,⟨21493, by decide⟩,⟨21494, by decide⟩,⟨21495, by decide⟩,⟨21496, by decide⟩]
def part1 : List (Fin 77381) := [⟨21497, by decide⟩,⟨21498, by decide⟩,⟨21499, by decide⟩,⟨21500, by decide⟩,⟨21501, by decide⟩,⟨21502, by decide⟩,⟨21503, by decide⟩,⟨21504, by decide⟩,⟨21505, by decide⟩,⟨21506, by decide⟩,⟨21507, by decide⟩,⟨21508, by decide⟩,⟨21509, by decide⟩,⟨21510, by decide⟩,⟨21511, by decide⟩,⟨21512, by decide⟩]
def part2 : List (Fin 77381) := [⟨21513, by decide⟩,⟨21514, by decide⟩,⟨21515, by decide⟩,⟨21516, by decide⟩,⟨21517, by decide⟩,⟨21518, by decide⟩,⟨21519, by decide⟩,⟨21520, by decide⟩,⟨21521, by decide⟩,⟨21522, by decide⟩,⟨21523, by decide⟩,⟨21524, by decide⟩,⟨21525, by decide⟩,⟨21526, by decide⟩,⟨21527, by decide⟩,⟨21528, by decide⟩]
def part3 : List (Fin 77381) := [⟨21529, by decide⟩,⟨21530, by decide⟩,⟨21531, by decide⟩,⟨21532, by decide⟩,⟨21533, by decide⟩,⟨21534, by decide⟩,⟨21535, by decide⟩,⟨21536, by decide⟩,⟨21537, by decide⟩,⟨21538, by decide⟩,⟨21539, by decide⟩,⟨21540, by decide⟩,⟨21541, by decide⟩,⟨21542, by decide⟩,⟨21543, by decide⟩,⟨21544, by decide⟩]
def part4 : List (Fin 77381) := [⟨21545, by decide⟩,⟨21546, by decide⟩,⟨21547, by decide⟩,⟨21548, by decide⟩,⟨21549, by decide⟩,⟨21550, by decide⟩,⟨21551, by decide⟩,⟨21552, by decide⟩,⟨21553, by decide⟩,⟨21554, by decide⟩,⟨21555, by decide⟩,⟨21556, by decide⟩,⟨21557, by decide⟩,⟨21558, by decide⟩,⟨21559, by decide⟩,⟨21560, by decide⟩]
def part5 : List (Fin 77381) := [⟨21561, by decide⟩,⟨21562, by decide⟩,⟨21563, by decide⟩,⟨21564, by decide⟩,⟨21565, by decide⟩,⟨21566, by decide⟩,⟨21567, by decide⟩,⟨21568, by decide⟩,⟨21569, by decide⟩,⟨21570, by decide⟩,⟨21571, by decide⟩,⟨21572, by decide⟩,⟨21573, by decide⟩,⟨21574, by decide⟩,⟨21575, by decide⟩,⟨21576, by decide⟩]
def part6 : List (Fin 77381) := [⟨21577, by decide⟩,⟨21578, by decide⟩,⟨21579, by decide⟩,⟨21580, by decide⟩,⟨21581, by decide⟩,⟨21582, by decide⟩,⟨21583, by decide⟩,⟨21584, by decide⟩,⟨21585, by decide⟩,⟨21586, by decide⟩,⟨21587, by decide⟩,⟨21588, by decide⟩,⟨21589, by decide⟩,⟨21590, by decide⟩,⟨21591, by decide⟩,⟨21592, by decide⟩]
def part7 : List (Fin 77381) := [⟨21593, by decide⟩,⟨21594, by decide⟩,⟨21595, by decide⟩,⟨21596, by decide⟩,⟨21597, by decide⟩,⟨21598, by decide⟩,⟨21599, by decide⟩,⟨21600, by decide⟩,⟨21601, by decide⟩,⟨21602, by decide⟩,⟨21603, by decide⟩,⟨21604, by decide⟩,⟨21605, by decide⟩,⟨21606, by decide⟩,⟨21607, by decide⟩,⟨21608, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 21481 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 21481 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_21481

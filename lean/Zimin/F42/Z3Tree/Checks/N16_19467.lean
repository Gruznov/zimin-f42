import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_19467`: IDs 19467 … 19594

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 19467 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_19467
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨19467, by decide⟩,⟨19468, by decide⟩,⟨19469, by decide⟩,⟨19470, by decide⟩,⟨19471, by decide⟩,⟨19472, by decide⟩,⟨19473, by decide⟩,⟨19474, by decide⟩,⟨19475, by decide⟩,⟨19476, by decide⟩,⟨19477, by decide⟩,⟨19478, by decide⟩,⟨19479, by decide⟩,⟨19480, by decide⟩,⟨19481, by decide⟩,⟨19482, by decide⟩]
def part1 : List (Fin 77381) := [⟨19483, by decide⟩,⟨19484, by decide⟩,⟨19485, by decide⟩,⟨19486, by decide⟩,⟨19487, by decide⟩,⟨19488, by decide⟩,⟨19489, by decide⟩,⟨19490, by decide⟩,⟨19491, by decide⟩,⟨19492, by decide⟩,⟨19493, by decide⟩,⟨19494, by decide⟩,⟨19495, by decide⟩,⟨19496, by decide⟩,⟨19497, by decide⟩,⟨19498, by decide⟩]
def part2 : List (Fin 77381) := [⟨19499, by decide⟩,⟨19500, by decide⟩,⟨19501, by decide⟩,⟨19502, by decide⟩,⟨19503, by decide⟩,⟨19504, by decide⟩,⟨19505, by decide⟩,⟨19506, by decide⟩,⟨19507, by decide⟩,⟨19508, by decide⟩,⟨19509, by decide⟩,⟨19510, by decide⟩,⟨19511, by decide⟩,⟨19512, by decide⟩,⟨19513, by decide⟩,⟨19514, by decide⟩]
def part3 : List (Fin 77381) := [⟨19515, by decide⟩,⟨19516, by decide⟩,⟨19517, by decide⟩,⟨19518, by decide⟩,⟨19519, by decide⟩,⟨19520, by decide⟩,⟨19521, by decide⟩,⟨19522, by decide⟩,⟨19523, by decide⟩,⟨19524, by decide⟩,⟨19525, by decide⟩,⟨19526, by decide⟩,⟨19527, by decide⟩,⟨19528, by decide⟩,⟨19529, by decide⟩,⟨19530, by decide⟩]
def part4 : List (Fin 77381) := [⟨19531, by decide⟩,⟨19532, by decide⟩,⟨19533, by decide⟩,⟨19534, by decide⟩,⟨19535, by decide⟩,⟨19536, by decide⟩,⟨19537, by decide⟩,⟨19538, by decide⟩,⟨19539, by decide⟩,⟨19540, by decide⟩,⟨19541, by decide⟩,⟨19542, by decide⟩,⟨19543, by decide⟩,⟨19544, by decide⟩,⟨19545, by decide⟩,⟨19546, by decide⟩]
def part5 : List (Fin 77381) := [⟨19547, by decide⟩,⟨19548, by decide⟩,⟨19549, by decide⟩,⟨19550, by decide⟩,⟨19551, by decide⟩,⟨19552, by decide⟩,⟨19553, by decide⟩,⟨19554, by decide⟩,⟨19555, by decide⟩,⟨19556, by decide⟩,⟨19557, by decide⟩,⟨19558, by decide⟩,⟨19559, by decide⟩,⟨19560, by decide⟩,⟨19561, by decide⟩,⟨19562, by decide⟩]
def part6 : List (Fin 77381) := [⟨19563, by decide⟩,⟨19564, by decide⟩,⟨19565, by decide⟩,⟨19566, by decide⟩,⟨19567, by decide⟩,⟨19568, by decide⟩,⟨19569, by decide⟩,⟨19570, by decide⟩,⟨19571, by decide⟩,⟨19572, by decide⟩,⟨19573, by decide⟩,⟨19574, by decide⟩,⟨19575, by decide⟩,⟨19576, by decide⟩,⟨19577, by decide⟩,⟨19578, by decide⟩]
def part7 : List (Fin 77381) := [⟨19579, by decide⟩,⟨19580, by decide⟩,⟨19581, by decide⟩,⟨19582, by decide⟩,⟨19583, by decide⟩,⟨19584, by decide⟩,⟨19585, by decide⟩,⟨19586, by decide⟩,⟨19587, by decide⟩,⟨19588, by decide⟩,⟨19589, by decide⟩,⟨19590, by decide⟩,⟨19591, by decide⟩,⟨19592, by decide⟩,⟨19593, by decide⟩,⟨19594, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 19467 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 19467 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_19467

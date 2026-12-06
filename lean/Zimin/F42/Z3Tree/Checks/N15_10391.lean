import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_10391`: IDs 10391 … 10518

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 10391 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_10391
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨10391, by decide⟩,⟨10392, by decide⟩,⟨10393, by decide⟩,⟨10394, by decide⟩,⟨10395, by decide⟩,⟨10396, by decide⟩,⟨10397, by decide⟩,⟨10398, by decide⟩,⟨10399, by decide⟩,⟨10400, by decide⟩,⟨10401, by decide⟩,⟨10402, by decide⟩,⟨10403, by decide⟩,⟨10404, by decide⟩,⟨10405, by decide⟩,⟨10406, by decide⟩]
def part1 : List (Fin 77381) := [⟨10407, by decide⟩,⟨10408, by decide⟩,⟨10409, by decide⟩,⟨10410, by decide⟩,⟨10411, by decide⟩,⟨10412, by decide⟩,⟨10413, by decide⟩,⟨10414, by decide⟩,⟨10415, by decide⟩,⟨10416, by decide⟩,⟨10417, by decide⟩,⟨10418, by decide⟩,⟨10419, by decide⟩,⟨10420, by decide⟩,⟨10421, by decide⟩,⟨10422, by decide⟩]
def part2 : List (Fin 77381) := [⟨10423, by decide⟩,⟨10424, by decide⟩,⟨10425, by decide⟩,⟨10426, by decide⟩,⟨10427, by decide⟩,⟨10428, by decide⟩,⟨10429, by decide⟩,⟨10430, by decide⟩,⟨10431, by decide⟩,⟨10432, by decide⟩,⟨10433, by decide⟩,⟨10434, by decide⟩,⟨10435, by decide⟩,⟨10436, by decide⟩,⟨10437, by decide⟩,⟨10438, by decide⟩]
def part3 : List (Fin 77381) := [⟨10439, by decide⟩,⟨10440, by decide⟩,⟨10441, by decide⟩,⟨10442, by decide⟩,⟨10443, by decide⟩,⟨10444, by decide⟩,⟨10445, by decide⟩,⟨10446, by decide⟩,⟨10447, by decide⟩,⟨10448, by decide⟩,⟨10449, by decide⟩,⟨10450, by decide⟩,⟨10451, by decide⟩,⟨10452, by decide⟩,⟨10453, by decide⟩,⟨10454, by decide⟩]
def part4 : List (Fin 77381) := [⟨10455, by decide⟩,⟨10456, by decide⟩,⟨10457, by decide⟩,⟨10458, by decide⟩,⟨10459, by decide⟩,⟨10460, by decide⟩,⟨10461, by decide⟩,⟨10462, by decide⟩,⟨10463, by decide⟩,⟨10464, by decide⟩,⟨10465, by decide⟩,⟨10466, by decide⟩,⟨10467, by decide⟩,⟨10468, by decide⟩,⟨10469, by decide⟩,⟨10470, by decide⟩]
def part5 : List (Fin 77381) := [⟨10471, by decide⟩,⟨10472, by decide⟩,⟨10473, by decide⟩,⟨10474, by decide⟩,⟨10475, by decide⟩,⟨10476, by decide⟩,⟨10477, by decide⟩,⟨10478, by decide⟩,⟨10479, by decide⟩,⟨10480, by decide⟩,⟨10481, by decide⟩,⟨10482, by decide⟩,⟨10483, by decide⟩,⟨10484, by decide⟩,⟨10485, by decide⟩,⟨10486, by decide⟩]
def part6 : List (Fin 77381) := [⟨10487, by decide⟩,⟨10488, by decide⟩,⟨10489, by decide⟩,⟨10490, by decide⟩,⟨10491, by decide⟩,⟨10492, by decide⟩,⟨10493, by decide⟩,⟨10494, by decide⟩,⟨10495, by decide⟩,⟨10496, by decide⟩,⟨10497, by decide⟩,⟨10498, by decide⟩,⟨10499, by decide⟩,⟨10500, by decide⟩,⟨10501, by decide⟩,⟨10502, by decide⟩]
def part7 : List (Fin 77381) := [⟨10503, by decide⟩,⟨10504, by decide⟩,⟨10505, by decide⟩,⟨10506, by decide⟩,⟨10507, by decide⟩,⟨10508, by decide⟩,⟨10509, by decide⟩,⟨10510, by decide⟩,⟨10511, by decide⟩,⟨10512, by decide⟩,⟨10513, by decide⟩,⟨10514, by decide⟩,⟨10515, by decide⟩,⟨10516, by decide⟩,⟨10517, by decide⟩,⟨10518, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 10391 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 10391 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_10391

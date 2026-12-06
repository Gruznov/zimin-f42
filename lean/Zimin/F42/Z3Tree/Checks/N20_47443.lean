import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_47443`: IDs 47443 … 47570

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 47443 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_47443
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨47443, by decide⟩,⟨47444, by decide⟩,⟨47445, by decide⟩,⟨47446, by decide⟩,⟨47447, by decide⟩,⟨47448, by decide⟩,⟨47449, by decide⟩,⟨47450, by decide⟩,⟨47451, by decide⟩,⟨47452, by decide⟩,⟨47453, by decide⟩,⟨47454, by decide⟩,⟨47455, by decide⟩,⟨47456, by decide⟩,⟨47457, by decide⟩,⟨47458, by decide⟩]
def part1 : List (Fin 77381) := [⟨47459, by decide⟩,⟨47460, by decide⟩,⟨47461, by decide⟩,⟨47462, by decide⟩,⟨47463, by decide⟩,⟨47464, by decide⟩,⟨47465, by decide⟩,⟨47466, by decide⟩,⟨47467, by decide⟩,⟨47468, by decide⟩,⟨47469, by decide⟩,⟨47470, by decide⟩,⟨47471, by decide⟩,⟨47472, by decide⟩,⟨47473, by decide⟩,⟨47474, by decide⟩]
def part2 : List (Fin 77381) := [⟨47475, by decide⟩,⟨47476, by decide⟩,⟨47477, by decide⟩,⟨47478, by decide⟩,⟨47479, by decide⟩,⟨47480, by decide⟩,⟨47481, by decide⟩,⟨47482, by decide⟩,⟨47483, by decide⟩,⟨47484, by decide⟩,⟨47485, by decide⟩,⟨47486, by decide⟩,⟨47487, by decide⟩,⟨47488, by decide⟩,⟨47489, by decide⟩,⟨47490, by decide⟩]
def part3 : List (Fin 77381) := [⟨47491, by decide⟩,⟨47492, by decide⟩,⟨47493, by decide⟩,⟨47494, by decide⟩,⟨47495, by decide⟩,⟨47496, by decide⟩,⟨47497, by decide⟩,⟨47498, by decide⟩,⟨47499, by decide⟩,⟨47500, by decide⟩,⟨47501, by decide⟩,⟨47502, by decide⟩,⟨47503, by decide⟩,⟨47504, by decide⟩,⟨47505, by decide⟩,⟨47506, by decide⟩]
def part4 : List (Fin 77381) := [⟨47507, by decide⟩,⟨47508, by decide⟩,⟨47509, by decide⟩,⟨47510, by decide⟩,⟨47511, by decide⟩,⟨47512, by decide⟩,⟨47513, by decide⟩,⟨47514, by decide⟩,⟨47515, by decide⟩,⟨47516, by decide⟩,⟨47517, by decide⟩,⟨47518, by decide⟩,⟨47519, by decide⟩,⟨47520, by decide⟩,⟨47521, by decide⟩,⟨47522, by decide⟩]
def part5 : List (Fin 77381) := [⟨47523, by decide⟩,⟨47524, by decide⟩,⟨47525, by decide⟩,⟨47526, by decide⟩,⟨47527, by decide⟩,⟨47528, by decide⟩,⟨47529, by decide⟩,⟨47530, by decide⟩,⟨47531, by decide⟩,⟨47532, by decide⟩,⟨47533, by decide⟩,⟨47534, by decide⟩,⟨47535, by decide⟩,⟨47536, by decide⟩,⟨47537, by decide⟩,⟨47538, by decide⟩]
def part6 : List (Fin 77381) := [⟨47539, by decide⟩,⟨47540, by decide⟩,⟨47541, by decide⟩,⟨47542, by decide⟩,⟨47543, by decide⟩,⟨47544, by decide⟩,⟨47545, by decide⟩,⟨47546, by decide⟩,⟨47547, by decide⟩,⟨47548, by decide⟩,⟨47549, by decide⟩,⟨47550, by decide⟩,⟨47551, by decide⟩,⟨47552, by decide⟩,⟨47553, by decide⟩,⟨47554, by decide⟩]
def part7 : List (Fin 77381) := [⟨47555, by decide⟩,⟨47556, by decide⟩,⟨47557, by decide⟩,⟨47558, by decide⟩,⟨47559, by decide⟩,⟨47560, by decide⟩,⟨47561, by decide⟩,⟨47562, by decide⟩,⟨47563, by decide⟩,⟨47564, by decide⟩,⟨47565, by decide⟩,⟨47566, by decide⟩,⟨47567, by decide⟩,⟨47568, by decide⟩,⟨47569, by decide⟩,⟨47570, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 47443 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 47443 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_47443

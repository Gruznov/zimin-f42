import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_68443`: IDs 68443 … 68570

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 68443 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_68443
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨68443, by decide⟩,⟨68444, by decide⟩,⟨68445, by decide⟩,⟨68446, by decide⟩,⟨68447, by decide⟩,⟨68448, by decide⟩,⟨68449, by decide⟩,⟨68450, by decide⟩,⟨68451, by decide⟩,⟨68452, by decide⟩,⟨68453, by decide⟩,⟨68454, by decide⟩,⟨68455, by decide⟩,⟨68456, by decide⟩,⟨68457, by decide⟩,⟨68458, by decide⟩]
def part1 : List (Fin 77381) := [⟨68459, by decide⟩,⟨68460, by decide⟩,⟨68461, by decide⟩,⟨68462, by decide⟩,⟨68463, by decide⟩,⟨68464, by decide⟩,⟨68465, by decide⟩,⟨68466, by decide⟩,⟨68467, by decide⟩,⟨68468, by decide⟩,⟨68469, by decide⟩,⟨68470, by decide⟩,⟨68471, by decide⟩,⟨68472, by decide⟩,⟨68473, by decide⟩,⟨68474, by decide⟩]
def part2 : List (Fin 77381) := [⟨68475, by decide⟩,⟨68476, by decide⟩,⟨68477, by decide⟩,⟨68478, by decide⟩,⟨68479, by decide⟩,⟨68480, by decide⟩,⟨68481, by decide⟩,⟨68482, by decide⟩,⟨68483, by decide⟩,⟨68484, by decide⟩,⟨68485, by decide⟩,⟨68486, by decide⟩,⟨68487, by decide⟩,⟨68488, by decide⟩,⟨68489, by decide⟩,⟨68490, by decide⟩]
def part3 : List (Fin 77381) := [⟨68491, by decide⟩,⟨68492, by decide⟩,⟨68493, by decide⟩,⟨68494, by decide⟩,⟨68495, by decide⟩,⟨68496, by decide⟩,⟨68497, by decide⟩,⟨68498, by decide⟩,⟨68499, by decide⟩,⟨68500, by decide⟩,⟨68501, by decide⟩,⟨68502, by decide⟩,⟨68503, by decide⟩,⟨68504, by decide⟩,⟨68505, by decide⟩,⟨68506, by decide⟩]
def part4 : List (Fin 77381) := [⟨68507, by decide⟩,⟨68508, by decide⟩,⟨68509, by decide⟩,⟨68510, by decide⟩,⟨68511, by decide⟩,⟨68512, by decide⟩,⟨68513, by decide⟩,⟨68514, by decide⟩,⟨68515, by decide⟩,⟨68516, by decide⟩,⟨68517, by decide⟩,⟨68518, by decide⟩,⟨68519, by decide⟩,⟨68520, by decide⟩,⟨68521, by decide⟩,⟨68522, by decide⟩]
def part5 : List (Fin 77381) := [⟨68523, by decide⟩,⟨68524, by decide⟩,⟨68525, by decide⟩,⟨68526, by decide⟩,⟨68527, by decide⟩,⟨68528, by decide⟩,⟨68529, by decide⟩,⟨68530, by decide⟩,⟨68531, by decide⟩,⟨68532, by decide⟩,⟨68533, by decide⟩,⟨68534, by decide⟩,⟨68535, by decide⟩,⟨68536, by decide⟩,⟨68537, by decide⟩,⟨68538, by decide⟩]
def part6 : List (Fin 77381) := [⟨68539, by decide⟩,⟨68540, by decide⟩,⟨68541, by decide⟩,⟨68542, by decide⟩,⟨68543, by decide⟩,⟨68544, by decide⟩,⟨68545, by decide⟩,⟨68546, by decide⟩,⟨68547, by decide⟩,⟨68548, by decide⟩,⟨68549, by decide⟩,⟨68550, by decide⟩,⟨68551, by decide⟩,⟨68552, by decide⟩,⟨68553, by decide⟩,⟨68554, by decide⟩]
def part7 : List (Fin 77381) := [⟨68555, by decide⟩,⟨68556, by decide⟩,⟨68557, by decide⟩,⟨68558, by decide⟩,⟨68559, by decide⟩,⟨68560, by decide⟩,⟨68561, by decide⟩,⟨68562, by decide⟩,⟨68563, by decide⟩,⟨68564, by decide⟩,⟨68565, by decide⟩,⟨68566, by decide⟩,⟨68567, by decide⟩,⟨68568, by decide⟩,⟨68569, by decide⟩,⟨68570, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 68443 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 68443 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_68443

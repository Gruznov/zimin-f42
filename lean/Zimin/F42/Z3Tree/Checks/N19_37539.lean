import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_37539`: IDs 37539 … 37666

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 37539 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_37539
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨37539, by decide⟩,⟨37540, by decide⟩,⟨37541, by decide⟩,⟨37542, by decide⟩,⟨37543, by decide⟩,⟨37544, by decide⟩,⟨37545, by decide⟩,⟨37546, by decide⟩,⟨37547, by decide⟩,⟨37548, by decide⟩,⟨37549, by decide⟩,⟨37550, by decide⟩,⟨37551, by decide⟩,⟨37552, by decide⟩,⟨37553, by decide⟩,⟨37554, by decide⟩]
def part1 : List (Fin 77381) := [⟨37555, by decide⟩,⟨37556, by decide⟩,⟨37557, by decide⟩,⟨37558, by decide⟩,⟨37559, by decide⟩,⟨37560, by decide⟩,⟨37561, by decide⟩,⟨37562, by decide⟩,⟨37563, by decide⟩,⟨37564, by decide⟩,⟨37565, by decide⟩,⟨37566, by decide⟩,⟨37567, by decide⟩,⟨37568, by decide⟩,⟨37569, by decide⟩,⟨37570, by decide⟩]
def part2 : List (Fin 77381) := [⟨37571, by decide⟩,⟨37572, by decide⟩,⟨37573, by decide⟩,⟨37574, by decide⟩,⟨37575, by decide⟩,⟨37576, by decide⟩,⟨37577, by decide⟩,⟨37578, by decide⟩,⟨37579, by decide⟩,⟨37580, by decide⟩,⟨37581, by decide⟩,⟨37582, by decide⟩,⟨37583, by decide⟩,⟨37584, by decide⟩,⟨37585, by decide⟩,⟨37586, by decide⟩]
def part3 : List (Fin 77381) := [⟨37587, by decide⟩,⟨37588, by decide⟩,⟨37589, by decide⟩,⟨37590, by decide⟩,⟨37591, by decide⟩,⟨37592, by decide⟩,⟨37593, by decide⟩,⟨37594, by decide⟩,⟨37595, by decide⟩,⟨37596, by decide⟩,⟨37597, by decide⟩,⟨37598, by decide⟩,⟨37599, by decide⟩,⟨37600, by decide⟩,⟨37601, by decide⟩,⟨37602, by decide⟩]
def part4 : List (Fin 77381) := [⟨37603, by decide⟩,⟨37604, by decide⟩,⟨37605, by decide⟩,⟨37606, by decide⟩,⟨37607, by decide⟩,⟨37608, by decide⟩,⟨37609, by decide⟩,⟨37610, by decide⟩,⟨37611, by decide⟩,⟨37612, by decide⟩,⟨37613, by decide⟩,⟨37614, by decide⟩,⟨37615, by decide⟩,⟨37616, by decide⟩,⟨37617, by decide⟩,⟨37618, by decide⟩]
def part5 : List (Fin 77381) := [⟨37619, by decide⟩,⟨37620, by decide⟩,⟨37621, by decide⟩,⟨37622, by decide⟩,⟨37623, by decide⟩,⟨37624, by decide⟩,⟨37625, by decide⟩,⟨37626, by decide⟩,⟨37627, by decide⟩,⟨37628, by decide⟩,⟨37629, by decide⟩,⟨37630, by decide⟩,⟨37631, by decide⟩,⟨37632, by decide⟩,⟨37633, by decide⟩,⟨37634, by decide⟩]
def part6 : List (Fin 77381) := [⟨37635, by decide⟩,⟨37636, by decide⟩,⟨37637, by decide⟩,⟨37638, by decide⟩,⟨37639, by decide⟩,⟨37640, by decide⟩,⟨37641, by decide⟩,⟨37642, by decide⟩,⟨37643, by decide⟩,⟨37644, by decide⟩,⟨37645, by decide⟩,⟨37646, by decide⟩,⟨37647, by decide⟩,⟨37648, by decide⟩,⟨37649, by decide⟩,⟨37650, by decide⟩]
def part7 : List (Fin 77381) := [⟨37651, by decide⟩,⟨37652, by decide⟩,⟨37653, by decide⟩,⟨37654, by decide⟩,⟨37655, by decide⟩,⟨37656, by decide⟩,⟨37657, by decide⟩,⟨37658, by decide⟩,⟨37659, by decide⟩,⟨37660, by decide⟩,⟨37661, by decide⟩,⟨37662, by decide⟩,⟨37663, by decide⟩,⟨37664, by decide⟩,⟨37665, by decide⟩,⟨37666, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 37539 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 37539 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_37539

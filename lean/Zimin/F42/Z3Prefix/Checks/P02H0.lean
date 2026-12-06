import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P02H0`: IDs 512 … 639

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 2 0`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P02H0
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨512, by decide⟩,⟨513, by decide⟩,⟨514, by decide⟩,⟨515, by decide⟩,⟨516, by decide⟩,⟨517, by decide⟩,⟨518, by decide⟩,⟨519, by decide⟩,⟨520, by decide⟩,⟨521, by decide⟩,⟨522, by decide⟩,⟨523, by decide⟩,⟨524, by decide⟩,⟨525, by decide⟩,⟨526, by decide⟩,⟨527, by decide⟩]
def part1 : List (Fin 77381) := [⟨528, by decide⟩,⟨529, by decide⟩,⟨530, by decide⟩,⟨531, by decide⟩,⟨532, by decide⟩,⟨533, by decide⟩,⟨534, by decide⟩,⟨535, by decide⟩,⟨536, by decide⟩,⟨537, by decide⟩,⟨538, by decide⟩,⟨539, by decide⟩,⟨540, by decide⟩,⟨541, by decide⟩,⟨542, by decide⟩,⟨543, by decide⟩]
def part2 : List (Fin 77381) := [⟨544, by decide⟩,⟨545, by decide⟩,⟨546, by decide⟩,⟨547, by decide⟩,⟨548, by decide⟩,⟨549, by decide⟩,⟨550, by decide⟩,⟨551, by decide⟩,⟨552, by decide⟩,⟨553, by decide⟩,⟨554, by decide⟩,⟨555, by decide⟩,⟨556, by decide⟩,⟨557, by decide⟩,⟨558, by decide⟩,⟨559, by decide⟩]
def part3 : List (Fin 77381) := [⟨560, by decide⟩,⟨561, by decide⟩,⟨562, by decide⟩,⟨563, by decide⟩,⟨564, by decide⟩,⟨565, by decide⟩,⟨566, by decide⟩,⟨567, by decide⟩,⟨568, by decide⟩,⟨569, by decide⟩,⟨570, by decide⟩,⟨571, by decide⟩,⟨572, by decide⟩,⟨573, by decide⟩,⟨574, by decide⟩,⟨575, by decide⟩]
def part4 : List (Fin 77381) := [⟨576, by decide⟩,⟨577, by decide⟩,⟨578, by decide⟩,⟨579, by decide⟩,⟨580, by decide⟩,⟨581, by decide⟩,⟨582, by decide⟩,⟨583, by decide⟩,⟨584, by decide⟩,⟨585, by decide⟩,⟨586, by decide⟩,⟨587, by decide⟩,⟨588, by decide⟩,⟨589, by decide⟩,⟨590, by decide⟩,⟨591, by decide⟩]
def part5 : List (Fin 77381) := [⟨592, by decide⟩,⟨593, by decide⟩,⟨594, by decide⟩,⟨595, by decide⟩,⟨596, by decide⟩,⟨597, by decide⟩,⟨598, by decide⟩,⟨599, by decide⟩,⟨600, by decide⟩,⟨601, by decide⟩,⟨602, by decide⟩,⟨603, by decide⟩,⟨604, by decide⟩,⟨605, by decide⟩,⟨606, by decide⟩,⟨607, by decide⟩]
def part6 : List (Fin 77381) := [⟨608, by decide⟩,⟨609, by decide⟩,⟨610, by decide⟩,⟨611, by decide⟩,⟨612, by decide⟩,⟨613, by decide⟩,⟨614, by decide⟩,⟨615, by decide⟩,⟨616, by decide⟩,⟨617, by decide⟩,⟨618, by decide⟩,⟨619, by decide⟩,⟨620, by decide⟩,⟨621, by decide⟩,⟨622, by decide⟩,⟨623, by decide⟩]
def part7 : List (Fin 77381) := [⟨624, by decide⟩,⟨625, by decide⟩,⟨626, by decide⟩,⟨627, by decide⟩,⟨628, by decide⟩,⟨629, by decide⟩,⟨630, by decide⟩,⟨631, by decide⟩,⟨632, by decide⟩,⟨633, by decide⟩,⟨634, by decide⟩,⟨635, by decide⟩,⟨636, by decide⟩,⟨637, by decide⟩,⟨638, by decide⟩,⟨639, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨2, by decide⟩ ⟨0, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨2, by decide⟩ ⟨0, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P02H0

import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_43555`: IDs 43555 … 43682

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 43555 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_43555
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨43555, by decide⟩,⟨43556, by decide⟩,⟨43557, by decide⟩,⟨43558, by decide⟩,⟨43559, by decide⟩,⟨43560, by decide⟩,⟨43561, by decide⟩,⟨43562, by decide⟩,⟨43563, by decide⟩,⟨43564, by decide⟩,⟨43565, by decide⟩,⟨43566, by decide⟩,⟨43567, by decide⟩,⟨43568, by decide⟩,⟨43569, by decide⟩,⟨43570, by decide⟩]
def part1 : List (Fin 77381) := [⟨43571, by decide⟩,⟨43572, by decide⟩,⟨43573, by decide⟩,⟨43574, by decide⟩,⟨43575, by decide⟩,⟨43576, by decide⟩,⟨43577, by decide⟩,⟨43578, by decide⟩,⟨43579, by decide⟩,⟨43580, by decide⟩,⟨43581, by decide⟩,⟨43582, by decide⟩,⟨43583, by decide⟩,⟨43584, by decide⟩,⟨43585, by decide⟩,⟨43586, by decide⟩]
def part2 : List (Fin 77381) := [⟨43587, by decide⟩,⟨43588, by decide⟩,⟨43589, by decide⟩,⟨43590, by decide⟩,⟨43591, by decide⟩,⟨43592, by decide⟩,⟨43593, by decide⟩,⟨43594, by decide⟩,⟨43595, by decide⟩,⟨43596, by decide⟩,⟨43597, by decide⟩,⟨43598, by decide⟩,⟨43599, by decide⟩,⟨43600, by decide⟩,⟨43601, by decide⟩,⟨43602, by decide⟩]
def part3 : List (Fin 77381) := [⟨43603, by decide⟩,⟨43604, by decide⟩,⟨43605, by decide⟩,⟨43606, by decide⟩,⟨43607, by decide⟩,⟨43608, by decide⟩,⟨43609, by decide⟩,⟨43610, by decide⟩,⟨43611, by decide⟩,⟨43612, by decide⟩,⟨43613, by decide⟩,⟨43614, by decide⟩,⟨43615, by decide⟩,⟨43616, by decide⟩,⟨43617, by decide⟩,⟨43618, by decide⟩]
def part4 : List (Fin 77381) := [⟨43619, by decide⟩,⟨43620, by decide⟩,⟨43621, by decide⟩,⟨43622, by decide⟩,⟨43623, by decide⟩,⟨43624, by decide⟩,⟨43625, by decide⟩,⟨43626, by decide⟩,⟨43627, by decide⟩,⟨43628, by decide⟩,⟨43629, by decide⟩,⟨43630, by decide⟩,⟨43631, by decide⟩,⟨43632, by decide⟩,⟨43633, by decide⟩,⟨43634, by decide⟩]
def part5 : List (Fin 77381) := [⟨43635, by decide⟩,⟨43636, by decide⟩,⟨43637, by decide⟩,⟨43638, by decide⟩,⟨43639, by decide⟩,⟨43640, by decide⟩,⟨43641, by decide⟩,⟨43642, by decide⟩,⟨43643, by decide⟩,⟨43644, by decide⟩,⟨43645, by decide⟩,⟨43646, by decide⟩,⟨43647, by decide⟩,⟨43648, by decide⟩,⟨43649, by decide⟩,⟨43650, by decide⟩]
def part6 : List (Fin 77381) := [⟨43651, by decide⟩,⟨43652, by decide⟩,⟨43653, by decide⟩,⟨43654, by decide⟩,⟨43655, by decide⟩,⟨43656, by decide⟩,⟨43657, by decide⟩,⟨43658, by decide⟩,⟨43659, by decide⟩,⟨43660, by decide⟩,⟨43661, by decide⟩,⟨43662, by decide⟩,⟨43663, by decide⟩,⟨43664, by decide⟩,⟨43665, by decide⟩,⟨43666, by decide⟩]
def part7 : List (Fin 77381) := [⟨43667, by decide⟩,⟨43668, by decide⟩,⟨43669, by decide⟩,⟨43670, by decide⟩,⟨43671, by decide⟩,⟨43672, by decide⟩,⟨43673, by decide⟩,⟨43674, by decide⟩,⟨43675, by decide⟩,⟨43676, by decide⟩,⟨43677, by decide⟩,⟨43678, by decide⟩,⟨43679, by decide⟩,⟨43680, by decide⟩,⟨43681, by decide⟩,⟨43682, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 43555 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 43555 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_43555

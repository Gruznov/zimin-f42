import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_27369`: IDs 27369 … 27496

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 27369 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_27369
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨27369, by decide⟩,⟨27370, by decide⟩,⟨27371, by decide⟩,⟨27372, by decide⟩,⟨27373, by decide⟩,⟨27374, by decide⟩,⟨27375, by decide⟩,⟨27376, by decide⟩,⟨27377, by decide⟩,⟨27378, by decide⟩,⟨27379, by decide⟩,⟨27380, by decide⟩,⟨27381, by decide⟩,⟨27382, by decide⟩,⟨27383, by decide⟩,⟨27384, by decide⟩]
def part1 : List (Fin 77381) := [⟨27385, by decide⟩,⟨27386, by decide⟩,⟨27387, by decide⟩,⟨27388, by decide⟩,⟨27389, by decide⟩,⟨27390, by decide⟩,⟨27391, by decide⟩,⟨27392, by decide⟩,⟨27393, by decide⟩,⟨27394, by decide⟩,⟨27395, by decide⟩,⟨27396, by decide⟩,⟨27397, by decide⟩,⟨27398, by decide⟩,⟨27399, by decide⟩,⟨27400, by decide⟩]
def part2 : List (Fin 77381) := [⟨27401, by decide⟩,⟨27402, by decide⟩,⟨27403, by decide⟩,⟨27404, by decide⟩,⟨27405, by decide⟩,⟨27406, by decide⟩,⟨27407, by decide⟩,⟨27408, by decide⟩,⟨27409, by decide⟩,⟨27410, by decide⟩,⟨27411, by decide⟩,⟨27412, by decide⟩,⟨27413, by decide⟩,⟨27414, by decide⟩,⟨27415, by decide⟩,⟨27416, by decide⟩]
def part3 : List (Fin 77381) := [⟨27417, by decide⟩,⟨27418, by decide⟩,⟨27419, by decide⟩,⟨27420, by decide⟩,⟨27421, by decide⟩,⟨27422, by decide⟩,⟨27423, by decide⟩,⟨27424, by decide⟩,⟨27425, by decide⟩,⟨27426, by decide⟩,⟨27427, by decide⟩,⟨27428, by decide⟩,⟨27429, by decide⟩,⟨27430, by decide⟩,⟨27431, by decide⟩,⟨27432, by decide⟩]
def part4 : List (Fin 77381) := [⟨27433, by decide⟩,⟨27434, by decide⟩,⟨27435, by decide⟩,⟨27436, by decide⟩,⟨27437, by decide⟩,⟨27438, by decide⟩,⟨27439, by decide⟩,⟨27440, by decide⟩,⟨27441, by decide⟩,⟨27442, by decide⟩,⟨27443, by decide⟩,⟨27444, by decide⟩,⟨27445, by decide⟩,⟨27446, by decide⟩,⟨27447, by decide⟩,⟨27448, by decide⟩]
def part5 : List (Fin 77381) := [⟨27449, by decide⟩,⟨27450, by decide⟩,⟨27451, by decide⟩,⟨27452, by decide⟩,⟨27453, by decide⟩,⟨27454, by decide⟩,⟨27455, by decide⟩,⟨27456, by decide⟩,⟨27457, by decide⟩,⟨27458, by decide⟩,⟨27459, by decide⟩,⟨27460, by decide⟩,⟨27461, by decide⟩,⟨27462, by decide⟩,⟨27463, by decide⟩,⟨27464, by decide⟩]
def part6 : List (Fin 77381) := [⟨27465, by decide⟩,⟨27466, by decide⟩,⟨27467, by decide⟩,⟨27468, by decide⟩,⟨27469, by decide⟩,⟨27470, by decide⟩,⟨27471, by decide⟩,⟨27472, by decide⟩,⟨27473, by decide⟩,⟨27474, by decide⟩,⟨27475, by decide⟩,⟨27476, by decide⟩,⟨27477, by decide⟩,⟨27478, by decide⟩,⟨27479, by decide⟩,⟨27480, by decide⟩]
def part7 : List (Fin 77381) := [⟨27481, by decide⟩,⟨27482, by decide⟩,⟨27483, by decide⟩,⟨27484, by decide⟩,⟨27485, by decide⟩,⟨27486, by decide⟩,⟨27487, by decide⟩,⟨27488, by decide⟩,⟨27489, by decide⟩,⟨27490, by decide⟩,⟨27491, by decide⟩,⟨27492, by decide⟩,⟨27493, by decide⟩,⟨27494, by decide⟩,⟨27495, by decide⟩,⟨27496, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 27369 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 27369 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_27369

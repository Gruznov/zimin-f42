import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_26473`: IDs 26473 … 26600

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 26473 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_26473
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨26473, by decide⟩,⟨26474, by decide⟩,⟨26475, by decide⟩,⟨26476, by decide⟩,⟨26477, by decide⟩,⟨26478, by decide⟩,⟨26479, by decide⟩,⟨26480, by decide⟩,⟨26481, by decide⟩,⟨26482, by decide⟩,⟨26483, by decide⟩,⟨26484, by decide⟩,⟨26485, by decide⟩,⟨26486, by decide⟩,⟨26487, by decide⟩,⟨26488, by decide⟩]
def part1 : List (Fin 77381) := [⟨26489, by decide⟩,⟨26490, by decide⟩,⟨26491, by decide⟩,⟨26492, by decide⟩,⟨26493, by decide⟩,⟨26494, by decide⟩,⟨26495, by decide⟩,⟨26496, by decide⟩,⟨26497, by decide⟩,⟨26498, by decide⟩,⟨26499, by decide⟩,⟨26500, by decide⟩,⟨26501, by decide⟩,⟨26502, by decide⟩,⟨26503, by decide⟩,⟨26504, by decide⟩]
def part2 : List (Fin 77381) := [⟨26505, by decide⟩,⟨26506, by decide⟩,⟨26507, by decide⟩,⟨26508, by decide⟩,⟨26509, by decide⟩,⟨26510, by decide⟩,⟨26511, by decide⟩,⟨26512, by decide⟩,⟨26513, by decide⟩,⟨26514, by decide⟩,⟨26515, by decide⟩,⟨26516, by decide⟩,⟨26517, by decide⟩,⟨26518, by decide⟩,⟨26519, by decide⟩,⟨26520, by decide⟩]
def part3 : List (Fin 77381) := [⟨26521, by decide⟩,⟨26522, by decide⟩,⟨26523, by decide⟩,⟨26524, by decide⟩,⟨26525, by decide⟩,⟨26526, by decide⟩,⟨26527, by decide⟩,⟨26528, by decide⟩,⟨26529, by decide⟩,⟨26530, by decide⟩,⟨26531, by decide⟩,⟨26532, by decide⟩,⟨26533, by decide⟩,⟨26534, by decide⟩,⟨26535, by decide⟩,⟨26536, by decide⟩]
def part4 : List (Fin 77381) := [⟨26537, by decide⟩,⟨26538, by decide⟩,⟨26539, by decide⟩,⟨26540, by decide⟩,⟨26541, by decide⟩,⟨26542, by decide⟩,⟨26543, by decide⟩,⟨26544, by decide⟩,⟨26545, by decide⟩,⟨26546, by decide⟩,⟨26547, by decide⟩,⟨26548, by decide⟩,⟨26549, by decide⟩,⟨26550, by decide⟩,⟨26551, by decide⟩,⟨26552, by decide⟩]
def part5 : List (Fin 77381) := [⟨26553, by decide⟩,⟨26554, by decide⟩,⟨26555, by decide⟩,⟨26556, by decide⟩,⟨26557, by decide⟩,⟨26558, by decide⟩,⟨26559, by decide⟩,⟨26560, by decide⟩,⟨26561, by decide⟩,⟨26562, by decide⟩,⟨26563, by decide⟩,⟨26564, by decide⟩,⟨26565, by decide⟩,⟨26566, by decide⟩,⟨26567, by decide⟩,⟨26568, by decide⟩]
def part6 : List (Fin 77381) := [⟨26569, by decide⟩,⟨26570, by decide⟩,⟨26571, by decide⟩,⟨26572, by decide⟩,⟨26573, by decide⟩,⟨26574, by decide⟩,⟨26575, by decide⟩,⟨26576, by decide⟩,⟨26577, by decide⟩,⟨26578, by decide⟩,⟨26579, by decide⟩,⟨26580, by decide⟩,⟨26581, by decide⟩,⟨26582, by decide⟩,⟨26583, by decide⟩,⟨26584, by decide⟩]
def part7 : List (Fin 77381) := [⟨26585, by decide⟩,⟨26586, by decide⟩,⟨26587, by decide⟩,⟨26588, by decide⟩,⟨26589, by decide⟩,⟨26590, by decide⟩,⟨26591, by decide⟩,⟨26592, by decide⟩,⟨26593, by decide⟩,⟨26594, by decide⟩,⟨26595, by decide⟩,⟨26596, by decide⟩,⟨26597, by decide⟩,⟨26598, by decide⟩,⟨26599, by decide⟩,⟨26600, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 26473 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 26473 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_26473

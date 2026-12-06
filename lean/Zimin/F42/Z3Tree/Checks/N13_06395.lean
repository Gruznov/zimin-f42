import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_06395`: IDs 6395 … 6522

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 6395 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_06395
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨6395, by decide⟩,⟨6396, by decide⟩,⟨6397, by decide⟩,⟨6398, by decide⟩,⟨6399, by decide⟩,⟨6400, by decide⟩,⟨6401, by decide⟩,⟨6402, by decide⟩,⟨6403, by decide⟩,⟨6404, by decide⟩,⟨6405, by decide⟩,⟨6406, by decide⟩,⟨6407, by decide⟩,⟨6408, by decide⟩,⟨6409, by decide⟩,⟨6410, by decide⟩]
def part1 : List (Fin 77381) := [⟨6411, by decide⟩,⟨6412, by decide⟩,⟨6413, by decide⟩,⟨6414, by decide⟩,⟨6415, by decide⟩,⟨6416, by decide⟩,⟨6417, by decide⟩,⟨6418, by decide⟩,⟨6419, by decide⟩,⟨6420, by decide⟩,⟨6421, by decide⟩,⟨6422, by decide⟩,⟨6423, by decide⟩,⟨6424, by decide⟩,⟨6425, by decide⟩,⟨6426, by decide⟩]
def part2 : List (Fin 77381) := [⟨6427, by decide⟩,⟨6428, by decide⟩,⟨6429, by decide⟩,⟨6430, by decide⟩,⟨6431, by decide⟩,⟨6432, by decide⟩,⟨6433, by decide⟩,⟨6434, by decide⟩,⟨6435, by decide⟩,⟨6436, by decide⟩,⟨6437, by decide⟩,⟨6438, by decide⟩,⟨6439, by decide⟩,⟨6440, by decide⟩,⟨6441, by decide⟩,⟨6442, by decide⟩]
def part3 : List (Fin 77381) := [⟨6443, by decide⟩,⟨6444, by decide⟩,⟨6445, by decide⟩,⟨6446, by decide⟩,⟨6447, by decide⟩,⟨6448, by decide⟩,⟨6449, by decide⟩,⟨6450, by decide⟩,⟨6451, by decide⟩,⟨6452, by decide⟩,⟨6453, by decide⟩,⟨6454, by decide⟩,⟨6455, by decide⟩,⟨6456, by decide⟩,⟨6457, by decide⟩,⟨6458, by decide⟩]
def part4 : List (Fin 77381) := [⟨6459, by decide⟩,⟨6460, by decide⟩,⟨6461, by decide⟩,⟨6462, by decide⟩,⟨6463, by decide⟩,⟨6464, by decide⟩,⟨6465, by decide⟩,⟨6466, by decide⟩,⟨6467, by decide⟩,⟨6468, by decide⟩,⟨6469, by decide⟩,⟨6470, by decide⟩,⟨6471, by decide⟩,⟨6472, by decide⟩,⟨6473, by decide⟩,⟨6474, by decide⟩]
def part5 : List (Fin 77381) := [⟨6475, by decide⟩,⟨6476, by decide⟩,⟨6477, by decide⟩,⟨6478, by decide⟩,⟨6479, by decide⟩,⟨6480, by decide⟩,⟨6481, by decide⟩,⟨6482, by decide⟩,⟨6483, by decide⟩,⟨6484, by decide⟩,⟨6485, by decide⟩,⟨6486, by decide⟩,⟨6487, by decide⟩,⟨6488, by decide⟩,⟨6489, by decide⟩,⟨6490, by decide⟩]
def part6 : List (Fin 77381) := [⟨6491, by decide⟩,⟨6492, by decide⟩,⟨6493, by decide⟩,⟨6494, by decide⟩,⟨6495, by decide⟩,⟨6496, by decide⟩,⟨6497, by decide⟩,⟨6498, by decide⟩,⟨6499, by decide⟩,⟨6500, by decide⟩,⟨6501, by decide⟩,⟨6502, by decide⟩,⟨6503, by decide⟩,⟨6504, by decide⟩,⟨6505, by decide⟩,⟨6506, by decide⟩]
def part7 : List (Fin 77381) := [⟨6507, by decide⟩,⟨6508, by decide⟩,⟨6509, by decide⟩,⟨6510, by decide⟩,⟨6511, by decide⟩,⟨6512, by decide⟩,⟨6513, by decide⟩,⟨6514, by decide⟩,⟨6515, by decide⟩,⟨6516, by decide⟩,⟨6517, by decide⟩,⟨6518, by decide⟩,⟨6519, by decide⟩,⟨6520, by decide⟩,⟨6521, by decide⟩,⟨6522, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 6395 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 6395 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_06395

import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_71387`: IDs 71387 … 71514

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 71387 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_71387
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨71387, by decide⟩,⟨71388, by decide⟩,⟨71389, by decide⟩,⟨71390, by decide⟩,⟨71391, by decide⟩,⟨71392, by decide⟩,⟨71393, by decide⟩,⟨71394, by decide⟩,⟨71395, by decide⟩,⟨71396, by decide⟩,⟨71397, by decide⟩,⟨71398, by decide⟩,⟨71399, by decide⟩,⟨71400, by decide⟩,⟨71401, by decide⟩,⟨71402, by decide⟩]
def part1 : List (Fin 77381) := [⟨71403, by decide⟩,⟨71404, by decide⟩,⟨71405, by decide⟩,⟨71406, by decide⟩,⟨71407, by decide⟩,⟨71408, by decide⟩,⟨71409, by decide⟩,⟨71410, by decide⟩,⟨71411, by decide⟩,⟨71412, by decide⟩,⟨71413, by decide⟩,⟨71414, by decide⟩,⟨71415, by decide⟩,⟨71416, by decide⟩,⟨71417, by decide⟩,⟨71418, by decide⟩]
def part2 : List (Fin 77381) := [⟨71419, by decide⟩,⟨71420, by decide⟩,⟨71421, by decide⟩,⟨71422, by decide⟩,⟨71423, by decide⟩,⟨71424, by decide⟩,⟨71425, by decide⟩,⟨71426, by decide⟩,⟨71427, by decide⟩,⟨71428, by decide⟩,⟨71429, by decide⟩,⟨71430, by decide⟩,⟨71431, by decide⟩,⟨71432, by decide⟩,⟨71433, by decide⟩,⟨71434, by decide⟩]
def part3 : List (Fin 77381) := [⟨71435, by decide⟩,⟨71436, by decide⟩,⟨71437, by decide⟩,⟨71438, by decide⟩,⟨71439, by decide⟩,⟨71440, by decide⟩,⟨71441, by decide⟩,⟨71442, by decide⟩,⟨71443, by decide⟩,⟨71444, by decide⟩,⟨71445, by decide⟩,⟨71446, by decide⟩,⟨71447, by decide⟩,⟨71448, by decide⟩,⟨71449, by decide⟩,⟨71450, by decide⟩]
def part4 : List (Fin 77381) := [⟨71451, by decide⟩,⟨71452, by decide⟩,⟨71453, by decide⟩,⟨71454, by decide⟩,⟨71455, by decide⟩,⟨71456, by decide⟩,⟨71457, by decide⟩,⟨71458, by decide⟩,⟨71459, by decide⟩,⟨71460, by decide⟩,⟨71461, by decide⟩,⟨71462, by decide⟩,⟨71463, by decide⟩,⟨71464, by decide⟩,⟨71465, by decide⟩,⟨71466, by decide⟩]
def part5 : List (Fin 77381) := [⟨71467, by decide⟩,⟨71468, by decide⟩,⟨71469, by decide⟩,⟨71470, by decide⟩,⟨71471, by decide⟩,⟨71472, by decide⟩,⟨71473, by decide⟩,⟨71474, by decide⟩,⟨71475, by decide⟩,⟨71476, by decide⟩,⟨71477, by decide⟩,⟨71478, by decide⟩,⟨71479, by decide⟩,⟨71480, by decide⟩,⟨71481, by decide⟩,⟨71482, by decide⟩]
def part6 : List (Fin 77381) := [⟨71483, by decide⟩,⟨71484, by decide⟩,⟨71485, by decide⟩,⟨71486, by decide⟩,⟨71487, by decide⟩,⟨71488, by decide⟩,⟨71489, by decide⟩,⟨71490, by decide⟩,⟨71491, by decide⟩,⟨71492, by decide⟩,⟨71493, by decide⟩,⟨71494, by decide⟩,⟨71495, by decide⟩,⟨71496, by decide⟩,⟨71497, by decide⟩,⟨71498, by decide⟩]
def part7 : List (Fin 77381) := [⟨71499, by decide⟩,⟨71500, by decide⟩,⟨71501, by decide⟩,⟨71502, by decide⟩,⟨71503, by decide⟩,⟨71504, by decide⟩,⟨71505, by decide⟩,⟨71506, by decide⟩,⟨71507, by decide⟩,⟨71508, by decide⟩,⟨71509, by decide⟩,⟨71510, by decide⟩,⟨71511, by decide⟩,⟨71512, by decide⟩,⟨71513, by decide⟩,⟨71514, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 71387 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 71387 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_71387

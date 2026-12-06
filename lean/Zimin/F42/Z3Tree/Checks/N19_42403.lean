import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_42403`: IDs 42403 … 42530

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 42403 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_42403
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨42403, by decide⟩,⟨42404, by decide⟩,⟨42405, by decide⟩,⟨42406, by decide⟩,⟨42407, by decide⟩,⟨42408, by decide⟩,⟨42409, by decide⟩,⟨42410, by decide⟩,⟨42411, by decide⟩,⟨42412, by decide⟩,⟨42413, by decide⟩,⟨42414, by decide⟩,⟨42415, by decide⟩,⟨42416, by decide⟩,⟨42417, by decide⟩,⟨42418, by decide⟩]
def part1 : List (Fin 77381) := [⟨42419, by decide⟩,⟨42420, by decide⟩,⟨42421, by decide⟩,⟨42422, by decide⟩,⟨42423, by decide⟩,⟨42424, by decide⟩,⟨42425, by decide⟩,⟨42426, by decide⟩,⟨42427, by decide⟩,⟨42428, by decide⟩,⟨42429, by decide⟩,⟨42430, by decide⟩,⟨42431, by decide⟩,⟨42432, by decide⟩,⟨42433, by decide⟩,⟨42434, by decide⟩]
def part2 : List (Fin 77381) := [⟨42435, by decide⟩,⟨42436, by decide⟩,⟨42437, by decide⟩,⟨42438, by decide⟩,⟨42439, by decide⟩,⟨42440, by decide⟩,⟨42441, by decide⟩,⟨42442, by decide⟩,⟨42443, by decide⟩,⟨42444, by decide⟩,⟨42445, by decide⟩,⟨42446, by decide⟩,⟨42447, by decide⟩,⟨42448, by decide⟩,⟨42449, by decide⟩,⟨42450, by decide⟩]
def part3 : List (Fin 77381) := [⟨42451, by decide⟩,⟨42452, by decide⟩,⟨42453, by decide⟩,⟨42454, by decide⟩,⟨42455, by decide⟩,⟨42456, by decide⟩,⟨42457, by decide⟩,⟨42458, by decide⟩,⟨42459, by decide⟩,⟨42460, by decide⟩,⟨42461, by decide⟩,⟨42462, by decide⟩,⟨42463, by decide⟩,⟨42464, by decide⟩,⟨42465, by decide⟩,⟨42466, by decide⟩]
def part4 : List (Fin 77381) := [⟨42467, by decide⟩,⟨42468, by decide⟩,⟨42469, by decide⟩,⟨42470, by decide⟩,⟨42471, by decide⟩,⟨42472, by decide⟩,⟨42473, by decide⟩,⟨42474, by decide⟩,⟨42475, by decide⟩,⟨42476, by decide⟩,⟨42477, by decide⟩,⟨42478, by decide⟩,⟨42479, by decide⟩,⟨42480, by decide⟩,⟨42481, by decide⟩,⟨42482, by decide⟩]
def part5 : List (Fin 77381) := [⟨42483, by decide⟩,⟨42484, by decide⟩,⟨42485, by decide⟩,⟨42486, by decide⟩,⟨42487, by decide⟩,⟨42488, by decide⟩,⟨42489, by decide⟩,⟨42490, by decide⟩,⟨42491, by decide⟩,⟨42492, by decide⟩,⟨42493, by decide⟩,⟨42494, by decide⟩,⟨42495, by decide⟩,⟨42496, by decide⟩,⟨42497, by decide⟩,⟨42498, by decide⟩]
def part6 : List (Fin 77381) := [⟨42499, by decide⟩,⟨42500, by decide⟩,⟨42501, by decide⟩,⟨42502, by decide⟩,⟨42503, by decide⟩,⟨42504, by decide⟩,⟨42505, by decide⟩,⟨42506, by decide⟩,⟨42507, by decide⟩,⟨42508, by decide⟩,⟨42509, by decide⟩,⟨42510, by decide⟩,⟨42511, by decide⟩,⟨42512, by decide⟩,⟨42513, by decide⟩,⟨42514, by decide⟩]
def part7 : List (Fin 77381) := [⟨42515, by decide⟩,⟨42516, by decide⟩,⟨42517, by decide⟩,⟨42518, by decide⟩,⟨42519, by decide⟩,⟨42520, by decide⟩,⟨42521, by decide⟩,⟨42522, by decide⟩,⟨42523, by decide⟩,⟨42524, by decide⟩,⟨42525, by decide⟩,⟨42526, by decide⟩,⟨42527, by decide⟩,⟨42528, by decide⟩,⟨42529, by decide⟩,⟨42530, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 42403 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 42403 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_42403

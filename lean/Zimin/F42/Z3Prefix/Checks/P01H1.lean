import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P01H1`: IDs 384 … 511

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 1 1`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P01H1
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨384, by decide⟩,⟨385, by decide⟩,⟨386, by decide⟩,⟨387, by decide⟩,⟨388, by decide⟩,⟨389, by decide⟩,⟨390, by decide⟩,⟨391, by decide⟩,⟨392, by decide⟩,⟨393, by decide⟩,⟨394, by decide⟩,⟨395, by decide⟩,⟨396, by decide⟩,⟨397, by decide⟩,⟨398, by decide⟩,⟨399, by decide⟩]
def part1 : List (Fin 77381) := [⟨400, by decide⟩,⟨401, by decide⟩,⟨402, by decide⟩,⟨403, by decide⟩,⟨404, by decide⟩,⟨405, by decide⟩,⟨406, by decide⟩,⟨407, by decide⟩,⟨408, by decide⟩,⟨409, by decide⟩,⟨410, by decide⟩,⟨411, by decide⟩,⟨412, by decide⟩,⟨413, by decide⟩,⟨414, by decide⟩,⟨415, by decide⟩]
def part2 : List (Fin 77381) := [⟨416, by decide⟩,⟨417, by decide⟩,⟨418, by decide⟩,⟨419, by decide⟩,⟨420, by decide⟩,⟨421, by decide⟩,⟨422, by decide⟩,⟨423, by decide⟩,⟨424, by decide⟩,⟨425, by decide⟩,⟨426, by decide⟩,⟨427, by decide⟩,⟨428, by decide⟩,⟨429, by decide⟩,⟨430, by decide⟩,⟨431, by decide⟩]
def part3 : List (Fin 77381) := [⟨432, by decide⟩,⟨433, by decide⟩,⟨434, by decide⟩,⟨435, by decide⟩,⟨436, by decide⟩,⟨437, by decide⟩,⟨438, by decide⟩,⟨439, by decide⟩,⟨440, by decide⟩,⟨441, by decide⟩,⟨442, by decide⟩,⟨443, by decide⟩,⟨444, by decide⟩,⟨445, by decide⟩,⟨446, by decide⟩,⟨447, by decide⟩]
def part4 : List (Fin 77381) := [⟨448, by decide⟩,⟨449, by decide⟩,⟨450, by decide⟩,⟨451, by decide⟩,⟨452, by decide⟩,⟨453, by decide⟩,⟨454, by decide⟩,⟨455, by decide⟩,⟨456, by decide⟩,⟨457, by decide⟩,⟨458, by decide⟩,⟨459, by decide⟩,⟨460, by decide⟩,⟨461, by decide⟩,⟨462, by decide⟩,⟨463, by decide⟩]
def part5 : List (Fin 77381) := [⟨464, by decide⟩,⟨465, by decide⟩,⟨466, by decide⟩,⟨467, by decide⟩,⟨468, by decide⟩,⟨469, by decide⟩,⟨470, by decide⟩,⟨471, by decide⟩,⟨472, by decide⟩,⟨473, by decide⟩,⟨474, by decide⟩,⟨475, by decide⟩,⟨476, by decide⟩,⟨477, by decide⟩,⟨478, by decide⟩,⟨479, by decide⟩]
def part6 : List (Fin 77381) := [⟨480, by decide⟩,⟨481, by decide⟩,⟨482, by decide⟩,⟨483, by decide⟩,⟨484, by decide⟩,⟨485, by decide⟩,⟨486, by decide⟩,⟨487, by decide⟩,⟨488, by decide⟩,⟨489, by decide⟩,⟨490, by decide⟩,⟨491, by decide⟩,⟨492, by decide⟩,⟨493, by decide⟩,⟨494, by decide⟩,⟨495, by decide⟩]
def part7 : List (Fin 77381) := [⟨496, by decide⟩,⟨497, by decide⟩,⟨498, by decide⟩,⟨499, by decide⟩,⟨500, by decide⟩,⟨501, by decide⟩,⟨502, by decide⟩,⟨503, by decide⟩,⟨504, by decide⟩,⟨505, by decide⟩,⟨506, by decide⟩,⟨507, by decide⟩,⟨508, by decide⟩,⟨509, by decide⟩,⟨510, by decide⟩,⟨511, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨1, by decide⟩ ⟨1, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨1, by decide⟩ ⟨1, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P01H1

import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_70363`: IDs 70363 … 70490

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 70363 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_70363
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨70363, by decide⟩,⟨70364, by decide⟩,⟨70365, by decide⟩,⟨70366, by decide⟩,⟨70367, by decide⟩,⟨70368, by decide⟩,⟨70369, by decide⟩,⟨70370, by decide⟩,⟨70371, by decide⟩,⟨70372, by decide⟩,⟨70373, by decide⟩,⟨70374, by decide⟩,⟨70375, by decide⟩,⟨70376, by decide⟩,⟨70377, by decide⟩,⟨70378, by decide⟩]
def part1 : List (Fin 77381) := [⟨70379, by decide⟩,⟨70380, by decide⟩,⟨70381, by decide⟩,⟨70382, by decide⟩,⟨70383, by decide⟩,⟨70384, by decide⟩,⟨70385, by decide⟩,⟨70386, by decide⟩,⟨70387, by decide⟩,⟨70388, by decide⟩,⟨70389, by decide⟩,⟨70390, by decide⟩,⟨70391, by decide⟩,⟨70392, by decide⟩,⟨70393, by decide⟩,⟨70394, by decide⟩]
def part2 : List (Fin 77381) := [⟨70395, by decide⟩,⟨70396, by decide⟩,⟨70397, by decide⟩,⟨70398, by decide⟩,⟨70399, by decide⟩,⟨70400, by decide⟩,⟨70401, by decide⟩,⟨70402, by decide⟩,⟨70403, by decide⟩,⟨70404, by decide⟩,⟨70405, by decide⟩,⟨70406, by decide⟩,⟨70407, by decide⟩,⟨70408, by decide⟩,⟨70409, by decide⟩,⟨70410, by decide⟩]
def part3 : List (Fin 77381) := [⟨70411, by decide⟩,⟨70412, by decide⟩,⟨70413, by decide⟩,⟨70414, by decide⟩,⟨70415, by decide⟩,⟨70416, by decide⟩,⟨70417, by decide⟩,⟨70418, by decide⟩,⟨70419, by decide⟩,⟨70420, by decide⟩,⟨70421, by decide⟩,⟨70422, by decide⟩,⟨70423, by decide⟩,⟨70424, by decide⟩,⟨70425, by decide⟩,⟨70426, by decide⟩]
def part4 : List (Fin 77381) := [⟨70427, by decide⟩,⟨70428, by decide⟩,⟨70429, by decide⟩,⟨70430, by decide⟩,⟨70431, by decide⟩,⟨70432, by decide⟩,⟨70433, by decide⟩,⟨70434, by decide⟩,⟨70435, by decide⟩,⟨70436, by decide⟩,⟨70437, by decide⟩,⟨70438, by decide⟩,⟨70439, by decide⟩,⟨70440, by decide⟩,⟨70441, by decide⟩,⟨70442, by decide⟩]
def part5 : List (Fin 77381) := [⟨70443, by decide⟩,⟨70444, by decide⟩,⟨70445, by decide⟩,⟨70446, by decide⟩,⟨70447, by decide⟩,⟨70448, by decide⟩,⟨70449, by decide⟩,⟨70450, by decide⟩,⟨70451, by decide⟩,⟨70452, by decide⟩,⟨70453, by decide⟩,⟨70454, by decide⟩,⟨70455, by decide⟩,⟨70456, by decide⟩,⟨70457, by decide⟩,⟨70458, by decide⟩]
def part6 : List (Fin 77381) := [⟨70459, by decide⟩,⟨70460, by decide⟩,⟨70461, by decide⟩,⟨70462, by decide⟩,⟨70463, by decide⟩,⟨70464, by decide⟩,⟨70465, by decide⟩,⟨70466, by decide⟩,⟨70467, by decide⟩,⟨70468, by decide⟩,⟨70469, by decide⟩,⟨70470, by decide⟩,⟨70471, by decide⟩,⟨70472, by decide⟩,⟨70473, by decide⟩,⟨70474, by decide⟩]
def part7 : List (Fin 77381) := [⟨70475, by decide⟩,⟨70476, by decide⟩,⟨70477, by decide⟩,⟨70478, by decide⟩,⟨70479, by decide⟩,⟨70480, by decide⟩,⟨70481, by decide⟩,⟨70482, by decide⟩,⟨70483, by decide⟩,⟨70484, by decide⟩,⟨70485, by decide⟩,⟨70486, by decide⟩,⟨70487, by decide⟩,⟨70488, by decide⟩,⟨70489, by decide⟩,⟨70490, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 70363 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 70363 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_70363

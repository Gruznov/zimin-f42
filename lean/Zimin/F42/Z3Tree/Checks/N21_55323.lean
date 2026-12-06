import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_55323`: IDs 55323 … 55450

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 55323 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_55323
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨55323, by decide⟩,⟨55324, by decide⟩,⟨55325, by decide⟩,⟨55326, by decide⟩,⟨55327, by decide⟩,⟨55328, by decide⟩,⟨55329, by decide⟩,⟨55330, by decide⟩,⟨55331, by decide⟩,⟨55332, by decide⟩,⟨55333, by decide⟩,⟨55334, by decide⟩,⟨55335, by decide⟩,⟨55336, by decide⟩,⟨55337, by decide⟩,⟨55338, by decide⟩]
def part1 : List (Fin 77381) := [⟨55339, by decide⟩,⟨55340, by decide⟩,⟨55341, by decide⟩,⟨55342, by decide⟩,⟨55343, by decide⟩,⟨55344, by decide⟩,⟨55345, by decide⟩,⟨55346, by decide⟩,⟨55347, by decide⟩,⟨55348, by decide⟩,⟨55349, by decide⟩,⟨55350, by decide⟩,⟨55351, by decide⟩,⟨55352, by decide⟩,⟨55353, by decide⟩,⟨55354, by decide⟩]
def part2 : List (Fin 77381) := [⟨55355, by decide⟩,⟨55356, by decide⟩,⟨55357, by decide⟩,⟨55358, by decide⟩,⟨55359, by decide⟩,⟨55360, by decide⟩,⟨55361, by decide⟩,⟨55362, by decide⟩,⟨55363, by decide⟩,⟨55364, by decide⟩,⟨55365, by decide⟩,⟨55366, by decide⟩,⟨55367, by decide⟩,⟨55368, by decide⟩,⟨55369, by decide⟩,⟨55370, by decide⟩]
def part3 : List (Fin 77381) := [⟨55371, by decide⟩,⟨55372, by decide⟩,⟨55373, by decide⟩,⟨55374, by decide⟩,⟨55375, by decide⟩,⟨55376, by decide⟩,⟨55377, by decide⟩,⟨55378, by decide⟩,⟨55379, by decide⟩,⟨55380, by decide⟩,⟨55381, by decide⟩,⟨55382, by decide⟩,⟨55383, by decide⟩,⟨55384, by decide⟩,⟨55385, by decide⟩,⟨55386, by decide⟩]
def part4 : List (Fin 77381) := [⟨55387, by decide⟩,⟨55388, by decide⟩,⟨55389, by decide⟩,⟨55390, by decide⟩,⟨55391, by decide⟩,⟨55392, by decide⟩,⟨55393, by decide⟩,⟨55394, by decide⟩,⟨55395, by decide⟩,⟨55396, by decide⟩,⟨55397, by decide⟩,⟨55398, by decide⟩,⟨55399, by decide⟩,⟨55400, by decide⟩,⟨55401, by decide⟩,⟨55402, by decide⟩]
def part5 : List (Fin 77381) := [⟨55403, by decide⟩,⟨55404, by decide⟩,⟨55405, by decide⟩,⟨55406, by decide⟩,⟨55407, by decide⟩,⟨55408, by decide⟩,⟨55409, by decide⟩,⟨55410, by decide⟩,⟨55411, by decide⟩,⟨55412, by decide⟩,⟨55413, by decide⟩,⟨55414, by decide⟩,⟨55415, by decide⟩,⟨55416, by decide⟩,⟨55417, by decide⟩,⟨55418, by decide⟩]
def part6 : List (Fin 77381) := [⟨55419, by decide⟩,⟨55420, by decide⟩,⟨55421, by decide⟩,⟨55422, by decide⟩,⟨55423, by decide⟩,⟨55424, by decide⟩,⟨55425, by decide⟩,⟨55426, by decide⟩,⟨55427, by decide⟩,⟨55428, by decide⟩,⟨55429, by decide⟩,⟨55430, by decide⟩,⟨55431, by decide⟩,⟨55432, by decide⟩,⟨55433, by decide⟩,⟨55434, by decide⟩]
def part7 : List (Fin 77381) := [⟨55435, by decide⟩,⟨55436, by decide⟩,⟨55437, by decide⟩,⟨55438, by decide⟩,⟨55439, by decide⟩,⟨55440, by decide⟩,⟨55441, by decide⟩,⟨55442, by decide⟩,⟨55443, by decide⟩,⟨55444, by decide⟩,⟨55445, by decide⟩,⟨55446, by decide⟩,⟨55447, by decide⟩,⟨55448, by decide⟩,⟨55449, by decide⟩,⟨55450, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 55323 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 55323 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_55323

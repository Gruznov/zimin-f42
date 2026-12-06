import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_56347`: IDs 56347 … 56474

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 56347 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_56347
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨56347, by decide⟩,⟨56348, by decide⟩,⟨56349, by decide⟩,⟨56350, by decide⟩,⟨56351, by decide⟩,⟨56352, by decide⟩,⟨56353, by decide⟩,⟨56354, by decide⟩,⟨56355, by decide⟩,⟨56356, by decide⟩,⟨56357, by decide⟩,⟨56358, by decide⟩,⟨56359, by decide⟩,⟨56360, by decide⟩,⟨56361, by decide⟩,⟨56362, by decide⟩]
def part1 : List (Fin 77381) := [⟨56363, by decide⟩,⟨56364, by decide⟩,⟨56365, by decide⟩,⟨56366, by decide⟩,⟨56367, by decide⟩,⟨56368, by decide⟩,⟨56369, by decide⟩,⟨56370, by decide⟩,⟨56371, by decide⟩,⟨56372, by decide⟩,⟨56373, by decide⟩,⟨56374, by decide⟩,⟨56375, by decide⟩,⟨56376, by decide⟩,⟨56377, by decide⟩,⟨56378, by decide⟩]
def part2 : List (Fin 77381) := [⟨56379, by decide⟩,⟨56380, by decide⟩,⟨56381, by decide⟩,⟨56382, by decide⟩,⟨56383, by decide⟩,⟨56384, by decide⟩,⟨56385, by decide⟩,⟨56386, by decide⟩,⟨56387, by decide⟩,⟨56388, by decide⟩,⟨56389, by decide⟩,⟨56390, by decide⟩,⟨56391, by decide⟩,⟨56392, by decide⟩,⟨56393, by decide⟩,⟨56394, by decide⟩]
def part3 : List (Fin 77381) := [⟨56395, by decide⟩,⟨56396, by decide⟩,⟨56397, by decide⟩,⟨56398, by decide⟩,⟨56399, by decide⟩,⟨56400, by decide⟩,⟨56401, by decide⟩,⟨56402, by decide⟩,⟨56403, by decide⟩,⟨56404, by decide⟩,⟨56405, by decide⟩,⟨56406, by decide⟩,⟨56407, by decide⟩,⟨56408, by decide⟩,⟨56409, by decide⟩,⟨56410, by decide⟩]
def part4 : List (Fin 77381) := [⟨56411, by decide⟩,⟨56412, by decide⟩,⟨56413, by decide⟩,⟨56414, by decide⟩,⟨56415, by decide⟩,⟨56416, by decide⟩,⟨56417, by decide⟩,⟨56418, by decide⟩,⟨56419, by decide⟩,⟨56420, by decide⟩,⟨56421, by decide⟩,⟨56422, by decide⟩,⟨56423, by decide⟩,⟨56424, by decide⟩,⟨56425, by decide⟩,⟨56426, by decide⟩]
def part5 : List (Fin 77381) := [⟨56427, by decide⟩,⟨56428, by decide⟩,⟨56429, by decide⟩,⟨56430, by decide⟩,⟨56431, by decide⟩,⟨56432, by decide⟩,⟨56433, by decide⟩,⟨56434, by decide⟩,⟨56435, by decide⟩,⟨56436, by decide⟩,⟨56437, by decide⟩,⟨56438, by decide⟩,⟨56439, by decide⟩,⟨56440, by decide⟩,⟨56441, by decide⟩,⟨56442, by decide⟩]
def part6 : List (Fin 77381) := [⟨56443, by decide⟩,⟨56444, by decide⟩,⟨56445, by decide⟩,⟨56446, by decide⟩,⟨56447, by decide⟩,⟨56448, by decide⟩,⟨56449, by decide⟩,⟨56450, by decide⟩,⟨56451, by decide⟩,⟨56452, by decide⟩,⟨56453, by decide⟩,⟨56454, by decide⟩,⟨56455, by decide⟩,⟨56456, by decide⟩,⟨56457, by decide⟩,⟨56458, by decide⟩]
def part7 : List (Fin 77381) := [⟨56459, by decide⟩,⟨56460, by decide⟩,⟨56461, by decide⟩,⟨56462, by decide⟩,⟨56463, by decide⟩,⟨56464, by decide⟩,⟨56465, by decide⟩,⟨56466, by decide⟩,⟨56467, by decide⟩,⟨56468, by decide⟩,⟨56469, by decide⟩,⟨56470, by decide⟩,⟨56471, by decide⟩,⟨56472, by decide⟩,⟨56473, by decide⟩,⟨56474, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 56347 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 56347 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_56347

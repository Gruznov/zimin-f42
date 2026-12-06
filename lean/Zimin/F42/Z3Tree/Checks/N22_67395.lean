import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_67395`: IDs 67395 … 67522

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 67395 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_67395
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨67395, by decide⟩,⟨67396, by decide⟩,⟨67397, by decide⟩,⟨67398, by decide⟩,⟨67399, by decide⟩,⟨67400, by decide⟩,⟨67401, by decide⟩,⟨67402, by decide⟩,⟨67403, by decide⟩,⟨67404, by decide⟩,⟨67405, by decide⟩,⟨67406, by decide⟩,⟨67407, by decide⟩,⟨67408, by decide⟩,⟨67409, by decide⟩,⟨67410, by decide⟩]
def part1 : List (Fin 77381) := [⟨67411, by decide⟩,⟨67412, by decide⟩,⟨67413, by decide⟩,⟨67414, by decide⟩,⟨67415, by decide⟩,⟨67416, by decide⟩,⟨67417, by decide⟩,⟨67418, by decide⟩,⟨67419, by decide⟩,⟨67420, by decide⟩,⟨67421, by decide⟩,⟨67422, by decide⟩,⟨67423, by decide⟩,⟨67424, by decide⟩,⟨67425, by decide⟩,⟨67426, by decide⟩]
def part2 : List (Fin 77381) := [⟨67427, by decide⟩,⟨67428, by decide⟩,⟨67429, by decide⟩,⟨67430, by decide⟩,⟨67431, by decide⟩,⟨67432, by decide⟩,⟨67433, by decide⟩,⟨67434, by decide⟩,⟨67435, by decide⟩,⟨67436, by decide⟩,⟨67437, by decide⟩,⟨67438, by decide⟩,⟨67439, by decide⟩,⟨67440, by decide⟩,⟨67441, by decide⟩,⟨67442, by decide⟩]
def part3 : List (Fin 77381) := [⟨67443, by decide⟩,⟨67444, by decide⟩,⟨67445, by decide⟩,⟨67446, by decide⟩,⟨67447, by decide⟩,⟨67448, by decide⟩,⟨67449, by decide⟩,⟨67450, by decide⟩,⟨67451, by decide⟩,⟨67452, by decide⟩,⟨67453, by decide⟩,⟨67454, by decide⟩,⟨67455, by decide⟩,⟨67456, by decide⟩,⟨67457, by decide⟩,⟨67458, by decide⟩]
def part4 : List (Fin 77381) := [⟨67459, by decide⟩,⟨67460, by decide⟩,⟨67461, by decide⟩,⟨67462, by decide⟩,⟨67463, by decide⟩,⟨67464, by decide⟩,⟨67465, by decide⟩,⟨67466, by decide⟩,⟨67467, by decide⟩,⟨67468, by decide⟩,⟨67469, by decide⟩,⟨67470, by decide⟩,⟨67471, by decide⟩,⟨67472, by decide⟩,⟨67473, by decide⟩,⟨67474, by decide⟩]
def part5 : List (Fin 77381) := [⟨67475, by decide⟩,⟨67476, by decide⟩,⟨67477, by decide⟩,⟨67478, by decide⟩,⟨67479, by decide⟩,⟨67480, by decide⟩,⟨67481, by decide⟩,⟨67482, by decide⟩,⟨67483, by decide⟩,⟨67484, by decide⟩,⟨67485, by decide⟩,⟨67486, by decide⟩,⟨67487, by decide⟩,⟨67488, by decide⟩,⟨67489, by decide⟩,⟨67490, by decide⟩]
def part6 : List (Fin 77381) := [⟨67491, by decide⟩,⟨67492, by decide⟩,⟨67493, by decide⟩,⟨67494, by decide⟩,⟨67495, by decide⟩,⟨67496, by decide⟩,⟨67497, by decide⟩,⟨67498, by decide⟩,⟨67499, by decide⟩,⟨67500, by decide⟩,⟨67501, by decide⟩,⟨67502, by decide⟩,⟨67503, by decide⟩,⟨67504, by decide⟩,⟨67505, by decide⟩,⟨67506, by decide⟩]
def part7 : List (Fin 77381) := [⟨67507, by decide⟩,⟨67508, by decide⟩,⟨67509, by decide⟩,⟨67510, by decide⟩,⟨67511, by decide⟩,⟨67512, by decide⟩,⟨67513, by decide⟩,⟨67514, by decide⟩,⟨67515, by decide⟩,⟨67516, by decide⟩,⟨67517, by decide⟩,⟨67518, by decide⟩,⟨67519, by decide⟩,⟨67520, by decide⟩,⟨67521, by decide⟩,⟨67522, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 67395 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 67395 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_67395

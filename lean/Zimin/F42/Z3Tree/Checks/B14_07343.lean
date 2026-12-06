import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B14_07343`: parents 7343 … 7470

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 15115
(`brOkD desc 15115`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 15115 7343 7471` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B14_07343
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨11113, by decide⟩, .live ⟨11114, by decide⟩),
  (.live ⟨11115, by decide⟩, .live ⟨11116, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨11117, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,true,true,false], .live ⟨11118, by decide⟩),
  (.live ⟨11119, by decide⟩, .live ⟨11120, by decide⟩),
  (.live ⟨11121, by decide⟩, .live ⟨11122, by decide⟩),
  (.live ⟨11123, by decide⟩, .live ⟨11124, by decide⟩),
  (.live ⟨11125, by decide⟩, .live ⟨11126, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨11127, by decide⟩),
  (.live ⟨11128, by decide⟩, .live ⟨11129, by decide⟩),
  (.live ⟨11130, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨11131, by decide⟩),
  (.live ⟨11132, by decide⟩, .live ⟨11133, by decide⟩),
  (.live ⟨11134, by decide⟩, .live ⟨11135, by decide⟩),
  (.live ⟨11136, by decide⟩, .live ⟨11137, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨11138, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,false]⟩ [false,true,true,false,false,true,false,true,false,false,false,true,true,false], .live ⟨11139, by decide⟩),
  (.live ⟨11140, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨11141, by decide⟩, .live ⟨11142, by decide⟩),
  (.live ⟨11143, by decide⟩, .live ⟨11144, by decide⟩),
  (.live ⟨11145, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨11146, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨11147, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨11148, by decide⟩),
  (.live ⟨11149, by decide⟩, .live ⟨11150, by decide⟩),
  (.live ⟨11151, by decide⟩, .live ⟨11152, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨11153, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false]⟩ [true,false,false,true,true,false,false,false,true,false,false,true]),
  (.live ⟨11154, by decide⟩, .live ⟨11155, by decide⟩),
  (.live ⟨11156, by decide⟩, .live ⟨11157, by decide⟩),
  (.live ⟨11158, by decide⟩, .live ⟨11159, by decide⟩),
  (.live ⟨11160, by decide⟩, .live ⟨11161, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .live ⟨11162, by decide⟩),
  (.live ⟨11163, by decide⟩, .live ⟨11164, by decide⟩),
  (.live ⟨11165, by decide⟩, .live ⟨11166, by decide⟩),
  (.live ⟨11167, by decide⟩, .live ⟨11168, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨11169, by decide⟩),
  (.live ⟨11170, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨11171, by decide⟩, .live ⟨11172, by decide⟩),
  (.live ⟨11173, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨11174, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨11175, by decide⟩, .live ⟨11176, by decide⟩),
  (.live ⟨11177, by decide⟩, .live ⟨11178, by decide⟩),
  (.live ⟨11179, by decide⟩, .live ⟨11180, by decide⟩),
  (.live ⟨11181, by decide⟩, .live ⟨11182, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨11183, by decide⟩, .live ⟨11184, by decide⟩),
  (.live ⟨11185, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,true]⟩ [false,true,true,false,false,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.live ⟨11186, by decide⟩, .live ⟨11187, by decide⟩),
  (.live ⟨11188, by decide⟩, .live ⟨11189, by decide⟩),
  (.live ⟨11190, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,false]⟩ [true,false,false,true,true,true,true,false,true,false,false,true]),
  (.live ⟨11191, by decide⟩, .live ⟨11192, by decide⟩),
  (.live ⟨11193, by decide⟩, .live ⟨11194, by decide⟩),
  (.live ⟨11195, by decide⟩, .live ⟨11196, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨11197, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨11198, by decide⟩, .live ⟨11199, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,false], .live ⟨11200, by decide⟩),
  (.live ⟨11201, by decide⟩, .live ⟨11202, by decide⟩),
  (.live ⟨11203, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨11204, by decide⟩, .live ⟨11205, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨11206, by decide⟩),
  (.live ⟨11207, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨11208, by decide⟩, .live ⟨11209, by decide⟩),
  (.live ⟨11210, by decide⟩, .live ⟨11211, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨11212, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,false,true,true,false], .live ⟨11213, by decide⟩),
  (.live ⟨11214, by decide⟩, .live ⟨11215, by decide⟩),
  (.live ⟨11216, by decide⟩, .live ⟨11217, by decide⟩),
  (.live ⟨11218, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨11219, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨11220, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨11221, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨11222, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,false,true,true,false], .live ⟨11223, by decide⟩),
  (.live ⟨11224, by decide⟩, .live ⟨11225, by decide⟩),
  (.live ⟨11226, by decide⟩, .cut ⟨[true], [false], [false,false,true,true]⟩ [true,false,true,false,false,true,true,true,false,true]),
  (.live ⟨11227, by decide⟩, .live ⟨11228, by decide⟩),
  (.live ⟨11229, by decide⟩, .live ⟨11230, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,false,true,false], .live ⟨11231, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,false]⟩ [false,true,true,false,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨11232, by decide⟩, .live ⟨11233, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,false], .live ⟨11234, by decide⟩),
  (.live ⟨11235, by decide⟩, .live ⟨11236, by decide⟩),
  (.live ⟨11237, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨11238, by decide⟩, .live ⟨11239, by decide⟩),
  (.live ⟨11240, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨11241, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨11242, by decide⟩),
  (.live ⟨11243, by decide⟩, .live ⟨11244, by decide⟩),
  (.live ⟨11245, by decide⟩, .live ⟨11246, by decide⟩),
  (.live ⟨11247, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨11248, by decide⟩, .live ⟨11249, by decide⟩),
  (.live ⟨11250, by decide⟩, .live ⟨11251, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨11252, by decide⟩),
  (.live ⟨11253, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .live ⟨11254, by decide⟩),
  (.live ⟨11255, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨11256, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨11257, by decide⟩, .live ⟨11258, by decide⟩),
  (.live ⟨11259, by decide⟩, .live ⟨11260, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨11261, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false]⟩ [false,true,true,false,true,false,false,false,true,true,false], .live ⟨11262, by decide⟩),
  (.live ⟨11263, by decide⟩, .live ⟨11264, by decide⟩),
  (.live ⟨11265, by decide⟩, .live ⟨11266, by decide⟩),
  (.live ⟨11267, by decide⟩, .live ⟨11268, by decide⟩),
  (.live ⟨11269, by decide⟩, .live ⟨11270, by decide⟩),
  (.live ⟨11271, by decide⟩, .live ⟨11272, by decide⟩),
  (.live ⟨11273, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨11274, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨11275, by decide⟩),
  (.live ⟨11276, by decide⟩, .live ⟨11277, by decide⟩),
  (.live ⟨11278, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false]⟩ [true,false,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨11279, by decide⟩),
  (.live ⟨11280, by decide⟩, .live ⟨11281, by decide⟩),
  (.live ⟨11282, by decide⟩, .live ⟨11283, by decide⟩),
  (.live ⟨11284, by decide⟩, .live ⟨11285, by decide⟩),
  (.live ⟨11286, by decide⟩, .live ⟨11287, by decide⟩),
  (.live ⟨11288, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨11289, by decide⟩, .live ⟨11290, by decide⟩),
  (.live ⟨11291, by decide⟩, .live ⟨11292, by decide⟩),
  (.live ⟨11293, by decide⟩, .live ⟨11294, by decide⟩),
  (.live ⟨11295, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨11296, by decide⟩, .live ⟨11297, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 7343 < data.size then data[k - 7343]'h else (.missing, .missing)
def part0 : List ℕ := [7343, 7344, 7345, 7346, 7347, 7348, 7349, 7350, 7351, 7352, 7353, 7354, 7355, 7356, 7357, 7358]
def part1 : List ℕ := [7359, 7360, 7361, 7362, 7363, 7364, 7365, 7366, 7367, 7368, 7369, 7370, 7371, 7372, 7373, 7374]
def part2 : List ℕ := [7375, 7376, 7377, 7378, 7379, 7380, 7381, 7382, 7383, 7384, 7385, 7386, 7387, 7388, 7389, 7390]
def part3 : List ℕ := [7391, 7392, 7393, 7394, 7395, 7396, 7397, 7398, 7399, 7400, 7401, 7402, 7403, 7404, 7405, 7406]
def part4 : List ℕ := [7407, 7408, 7409, 7410, 7411, 7412, 7413, 7414, 7415, 7416, 7417, 7418, 7419, 7420, 7421, 7422]
def part5 : List ℕ := [7423, 7424, 7425, 7426, 7427, 7428, 7429, 7430, 7431, 7432, 7433, 7434, 7435, 7436, 7437, 7438]
def part6 : List ℕ := [7439, 7440, 7441, 7442, 7443, 7444, 7445, 7446, 7447, 7448, 7449, 7450, 7451, 7452, 7453, 7454]
def part7 : List ℕ := [7455, 7456, 7457, 7458, 7459, 7460, 7461, 7462, 7463, 7464, 7465, 7466, 7467, 7468, 7469, 7470]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 7343 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 15115) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 15115) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 15115) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 15115) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 15115) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 15115) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 15115) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 15115) = true := by decide +kernel
theorem chunk_checked : (List.range' 7343 128).all (brOkD desc 15115) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 15115) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 15115) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 15115) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 15115) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 15115) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 15115) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 15115) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 15115 7343 7471 := isem_of_all desc 15115 7343 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B14_07343

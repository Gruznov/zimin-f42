import Zimin.F42.Z3Full.Rows303

/-!
# Full tree — order / length checks `O19_41251`: IDs 41251 … 41506

`chunk_checked`: the length of `wordAt3 k` equals its class `lenOf3 k` and, below 77380, the shortlex key strictly
increases from `k` to `k + 1` (`ordOk3`), over `List.range' 41251 256`, in 16 explicit parts of at most 16 IDs
by `decide +kernel` (kernel reduction only) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.O19_41251
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Full
def part0 : List ℕ := [41251, 41252, 41253, 41254, 41255, 41256, 41257, 41258, 41259, 41260, 41261, 41262, 41263, 41264, 41265, 41266]
def part1 : List ℕ := [41267, 41268, 41269, 41270, 41271, 41272, 41273, 41274, 41275, 41276, 41277, 41278, 41279, 41280, 41281, 41282]
def part2 : List ℕ := [41283, 41284, 41285, 41286, 41287, 41288, 41289, 41290, 41291, 41292, 41293, 41294, 41295, 41296, 41297, 41298]
def part3 : List ℕ := [41299, 41300, 41301, 41302, 41303, 41304, 41305, 41306, 41307, 41308, 41309, 41310, 41311, 41312, 41313, 41314]
def part4 : List ℕ := [41315, 41316, 41317, 41318, 41319, 41320, 41321, 41322, 41323, 41324, 41325, 41326, 41327, 41328, 41329, 41330]
def part5 : List ℕ := [41331, 41332, 41333, 41334, 41335, 41336, 41337, 41338, 41339, 41340, 41341, 41342, 41343, 41344, 41345, 41346]
def part6 : List ℕ := [41347, 41348, 41349, 41350, 41351, 41352, 41353, 41354, 41355, 41356, 41357, 41358, 41359, 41360, 41361, 41362]
def part7 : List ℕ := [41363, 41364, 41365, 41366, 41367, 41368, 41369, 41370, 41371, 41372, 41373, 41374, 41375, 41376, 41377, 41378]
def part8 : List ℕ := [41379, 41380, 41381, 41382, 41383, 41384, 41385, 41386, 41387, 41388, 41389, 41390, 41391, 41392, 41393, 41394]
def part9 : List ℕ := [41395, 41396, 41397, 41398, 41399, 41400, 41401, 41402, 41403, 41404, 41405, 41406, 41407, 41408, 41409, 41410]
def part10 : List ℕ := [41411, 41412, 41413, 41414, 41415, 41416, 41417, 41418, 41419, 41420, 41421, 41422, 41423, 41424, 41425, 41426]
def part11 : List ℕ := [41427, 41428, 41429, 41430, 41431, 41432, 41433, 41434, 41435, 41436, 41437, 41438, 41439, 41440, 41441, 41442]
def part12 : List ℕ := [41443, 41444, 41445, 41446, 41447, 41448, 41449, 41450, 41451, 41452, 41453, 41454, 41455, 41456, 41457, 41458]
def part13 : List ℕ := [41459, 41460, 41461, 41462, 41463, 41464, 41465, 41466, 41467, 41468, 41469, 41470, 41471, 41472, 41473, 41474]
def part14 : List ℕ := [41475, 41476, 41477, 41478, 41479, 41480, 41481, 41482, 41483, 41484, 41485, 41486, 41487, 41488, 41489, 41490]
def part15 : List ℕ := [41491, 41492, 41493, 41494, 41495, 41496, 41497, 41498, 41499, 41500, 41501, 41502, 41503, 41504, 41505, 41506]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem parts_exact : allParts = List.range' 41251 256 := by decide +kernel
theorem part0_checked : part0.all ordOk3 = true := by decide +kernel
theorem part1_checked : part1.all ordOk3 = true := by decide +kernel
theorem part2_checked : part2.all ordOk3 = true := by decide +kernel
theorem part3_checked : part3.all ordOk3 = true := by decide +kernel
theorem part4_checked : part4.all ordOk3 = true := by decide +kernel
theorem part5_checked : part5.all ordOk3 = true := by decide +kernel
theorem part6_checked : part6.all ordOk3 = true := by decide +kernel
theorem part7_checked : part7.all ordOk3 = true := by decide +kernel
theorem part8_checked : part8.all ordOk3 = true := by decide +kernel
theorem part9_checked : part9.all ordOk3 = true := by decide +kernel
theorem part10_checked : part10.all ordOk3 = true := by decide +kernel
theorem part11_checked : part11.all ordOk3 = true := by decide +kernel
theorem part12_checked : part12.all ordOk3 = true := by decide +kernel
theorem part13_checked : part13.all ordOk3 = true := by decide +kernel
theorem part14_checked : part14.all ordOk3 = true := by decide +kernel
theorem part15_checked : part15.all ordOk3 = true := by decide +kernel
theorem chunk_checked : (List.range' 41251 256).all ordOk3 = true := by
  rw [← parts_exact]
  exact (all_append_true ordOk3 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true ordOk3 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true ordOk3 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true ordOk3 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true ordOk3 part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true ordOk3 part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true ordOk3 part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true ordOk3 part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true ordOk3 part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true ordOk3 part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true ordOk3 part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true ordOk3 part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true ordOk3 part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true ordOk3 part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true ordOk3 part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.O19_41251

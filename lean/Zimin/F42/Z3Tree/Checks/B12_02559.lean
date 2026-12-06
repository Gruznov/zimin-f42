import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B12_02559`: parents 2559 … 2686

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 6703
(`brOkD desc 6703`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 6703 2559 2687` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B12_02559
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨4219, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨4220, by decide⟩),
  (.live ⟨4221, by decide⟩, .live ⟨4222, by decide⟩),
  (.live ⟨4223, by decide⟩, .live ⟨4224, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨4225, by decide⟩),
  (.live ⟨4226, by decide⟩, .live ⟨4227, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .live ⟨4228, by decide⟩),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨4229, by decide⟩),
  (.live ⟨4230, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨4231, by decide⟩, .live ⟨4232, by decide⟩),
  (.live ⟨4233, by decide⟩, .live ⟨4234, by decide⟩),
  (.live ⟨4235, by decide⟩, .live ⟨4236, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .live ⟨4237, by decide⟩),
  (.live ⟨4238, by decide⟩, .live ⟨4239, by decide⟩),
  (.live ⟨4240, by decide⟩, .live ⟨4241, by decide⟩),
  (.live ⟨4242, by decide⟩, .live ⟨4243, by decide⟩),
  (.live ⟨4244, by decide⟩, .live ⟨4245, by decide⟩),
  (.live ⟨4246, by decide⟩, .live ⟨4247, by decide⟩),
  (.live ⟨4248, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨4249, by decide⟩),
  (.live ⟨4250, by decide⟩, .live ⟨4251, by decide⟩),
  (.live ⟨4252, by decide⟩, .live ⟨4253, by decide⟩),
  (.live ⟨4254, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨4255, by decide⟩),
  (.live ⟨4256, by decide⟩, .live ⟨4257, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨4258, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨4259, by decide⟩),
  (.live ⟨4260, by decide⟩, .live ⟨4261, by decide⟩),
  (.live ⟨4262, by decide⟩, .live ⟨4263, by decide⟩),
  (.live ⟨4264, by decide⟩, .live ⟨4265, by decide⟩),
  (.live ⟨4266, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨4267, by decide⟩, .live ⟨4268, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨4269, by decide⟩),
  (.live ⟨4270, by decide⟩, .live ⟨4271, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .live ⟨4272, by decide⟩),
  (.live ⟨4273, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨4274, by decide⟩, .live ⟨4275, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨4276, by decide⟩),
  (.live ⟨4277, by decide⟩, .live ⟨4278, by decide⟩),
  (.live ⟨4279, by decide⟩, .live ⟨4280, by decide⟩),
  (.live ⟨4281, by decide⟩, .live ⟨4282, by decide⟩),
  (.live ⟨4283, by decide⟩, .live ⟨4284, by decide⟩),
  (.live ⟨4285, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .live ⟨4286, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨4287, by decide⟩),
  (.live ⟨4288, by decide⟩, .live ⟨4289, by decide⟩),
  (.live ⟨4290, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨4291, by decide⟩, .live ⟨4292, by decide⟩),
  (.live ⟨4293, by decide⟩, .live ⟨4294, by decide⟩),
  (.live ⟨4295, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .live ⟨4296, by decide⟩),
  (.live ⟨4297, by decide⟩, .live ⟨4298, by decide⟩),
  (.live ⟨4299, by decide⟩, .live ⟨4300, by decide⟩),
  (.live ⟨4301, by decide⟩, .live ⟨4302, by decide⟩),
  (.live ⟨4303, by decide⟩, .live ⟨4304, by decide⟩),
  (.live ⟨4305, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨4306, by decide⟩),
  (.live ⟨4307, by decide⟩, .live ⟨4308, by decide⟩),
  (.live ⟨4309, by decide⟩, .live ⟨4310, by decide⟩),
  (.live ⟨4311, by decide⟩, .live ⟨4312, by decide⟩),
  (.live ⟨4313, by decide⟩, .live ⟨4314, by decide⟩),
  (.live ⟨4315, by decide⟩, .live ⟨4316, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨4317, by decide⟩),
  (.live ⟨4318, by decide⟩, .live ⟨4319, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨4320, by decide⟩),
  (.live ⟨4321, by decide⟩, .live ⟨4322, by decide⟩),
  (.live ⟨4323, by decide⟩, .live ⟨4324, by decide⟩),
  (.live ⟨4325, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨4326, by decide⟩, .live ⟨4327, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .live ⟨4328, by decide⟩),
  (.live ⟨4329, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨4330, by decide⟩, .live ⟨4331, by decide⟩),
  (.live ⟨4332, by decide⟩, .live ⟨4333, by decide⟩),
  (.live ⟨4334, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨4335, by decide⟩, .live ⟨4336, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,false], .live ⟨4337, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,false], .live ⟨4338, by decide⟩),
  (.live ⟨4339, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨4340, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨4341, by decide⟩, .live ⟨4342, by decide⟩),
  (.live ⟨4343, by decide⟩, .live ⟨4344, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .live ⟨4345, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨4346, by decide⟩),
  (.live ⟨4347, by decide⟩, .live ⟨4348, by decide⟩),
  (.live ⟨4349, by decide⟩, .live ⟨4350, by decide⟩),
  (.live ⟨4351, by decide⟩, .live ⟨4352, by decide⟩),
  (.live ⟨4353, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .live ⟨4354, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .live ⟨4355, by decide⟩),
  (.live ⟨4356, by decide⟩, .live ⟨4357, by decide⟩),
  (.live ⟨4358, by decide⟩, .live ⟨4359, by decide⟩),
  (.live ⟨4360, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨4361, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .live ⟨4362, by decide⟩),
  (.live ⟨4363, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨4364, by decide⟩, .live ⟨4365, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨4366, by decide⟩),
  (.live ⟨4367, by decide⟩, .live ⟨4368, by decide⟩),
  (.live ⟨4369, by decide⟩, .live ⟨4370, by decide⟩),
  (.live ⟨4371, by decide⟩, .live ⟨4372, by decide⟩),
  (.live ⟨4373, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨4374, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .live ⟨4375, by decide⟩),
  (.live ⟨4376, by decide⟩, .live ⟨4377, by decide⟩),
  (.live ⟨4378, by decide⟩, .live ⟨4379, by decide⟩),
  (.live ⟨4380, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,false], .live ⟨4381, by decide⟩),
  (.live ⟨4382, by decide⟩, .live ⟨4383, by decide⟩),
  (.live ⟨4384, by decide⟩, .live ⟨4385, by decide⟩),
  (.live ⟨4386, by decide⟩, .live ⟨4387, by decide⟩),
  (.live ⟨4388, by decide⟩, .live ⟨4389, by decide⟩),
  (.live ⟨4390, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨4391, by decide⟩),
  (.live ⟨4392, by decide⟩, .live ⟨4393, by decide⟩),
  (.live ⟨4394, by decide⟩, .live ⟨4395, by decide⟩),
  (.live ⟨4396, by decide⟩, .live ⟨4397, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨4398, by decide⟩),
  (.live ⟨4399, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨4400, by decide⟩, .live ⟨4401, by decide⟩),
  (.live ⟨4402, by decide⟩, .live ⟨4403, by decide⟩),
  (.live ⟨4404, by decide⟩, .live ⟨4405, by decide⟩),
  (.live ⟨4406, by decide⟩, .live ⟨4407, by decide⟩),
  (.live ⟨4408, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨4409, by decide⟩),
  (.live ⟨4410, by decide⟩, .live ⟨4411, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 2559 < data.size then data[k - 2559]'h else (.missing, .missing)
def part0 : List ℕ := [2559, 2560, 2561, 2562, 2563, 2564, 2565, 2566, 2567, 2568, 2569, 2570, 2571, 2572, 2573, 2574]
def part1 : List ℕ := [2575, 2576, 2577, 2578, 2579, 2580, 2581, 2582, 2583, 2584, 2585, 2586, 2587, 2588, 2589, 2590]
def part2 : List ℕ := [2591, 2592, 2593, 2594, 2595, 2596, 2597, 2598, 2599, 2600, 2601, 2602, 2603, 2604, 2605, 2606]
def part3 : List ℕ := [2607, 2608, 2609, 2610, 2611, 2612, 2613, 2614, 2615, 2616, 2617, 2618, 2619, 2620, 2621, 2622]
def part4 : List ℕ := [2623, 2624, 2625, 2626, 2627, 2628, 2629, 2630, 2631, 2632, 2633, 2634, 2635, 2636, 2637, 2638]
def part5 : List ℕ := [2639, 2640, 2641, 2642, 2643, 2644, 2645, 2646, 2647, 2648, 2649, 2650, 2651, 2652, 2653, 2654]
def part6 : List ℕ := [2655, 2656, 2657, 2658, 2659, 2660, 2661, 2662, 2663, 2664, 2665, 2666, 2667, 2668, 2669, 2670]
def part7 : List ℕ := [2671, 2672, 2673, 2674, 2675, 2676, 2677, 2678, 2679, 2680, 2681, 2682, 2683, 2684, 2685, 2686]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 2559 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 6703) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 6703) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 6703) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 6703) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 6703) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 6703) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 6703) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 6703) = true := by decide +kernel
theorem chunk_checked : (List.range' 2559 128).all (brOkD desc 6703) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 6703) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 6703) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 6703) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 6703) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 6703) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 6703) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 6703) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 6703 2559 2687 := isem_of_all desc 6703 2559 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B12_02559

import Zimin.F42.Z3Full.Rows303

/-!
# Full tree — order / length checks `O19_43555`: IDs 43555 … 43810

`chunk_checked`: the length of `wordAt3 k` equals its class `lenOf3 k` and, below 77380, the shortlex key strictly
increases from `k` to `k + 1` (`ordOk3`), over `List.range' 43555 256`, in 16 explicit parts of at most 16 IDs
by `decide +kernel` (kernel reduction only) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.O19_43555
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Full
def part0 : List ℕ := [43555, 43556, 43557, 43558, 43559, 43560, 43561, 43562, 43563, 43564, 43565, 43566, 43567, 43568, 43569, 43570]
def part1 : List ℕ := [43571, 43572, 43573, 43574, 43575, 43576, 43577, 43578, 43579, 43580, 43581, 43582, 43583, 43584, 43585, 43586]
def part2 : List ℕ := [43587, 43588, 43589, 43590, 43591, 43592, 43593, 43594, 43595, 43596, 43597, 43598, 43599, 43600, 43601, 43602]
def part3 : List ℕ := [43603, 43604, 43605, 43606, 43607, 43608, 43609, 43610, 43611, 43612, 43613, 43614, 43615, 43616, 43617, 43618]
def part4 : List ℕ := [43619, 43620, 43621, 43622, 43623, 43624, 43625, 43626, 43627, 43628, 43629, 43630, 43631, 43632, 43633, 43634]
def part5 : List ℕ := [43635, 43636, 43637, 43638, 43639, 43640, 43641, 43642, 43643, 43644, 43645, 43646, 43647, 43648, 43649, 43650]
def part6 : List ℕ := [43651, 43652, 43653, 43654, 43655, 43656, 43657, 43658, 43659, 43660, 43661, 43662, 43663, 43664, 43665, 43666]
def part7 : List ℕ := [43667, 43668, 43669, 43670, 43671, 43672, 43673, 43674, 43675, 43676, 43677, 43678, 43679, 43680, 43681, 43682]
def part8 : List ℕ := [43683, 43684, 43685, 43686, 43687, 43688, 43689, 43690, 43691, 43692, 43693, 43694, 43695, 43696, 43697, 43698]
def part9 : List ℕ := [43699, 43700, 43701, 43702, 43703, 43704, 43705, 43706, 43707, 43708, 43709, 43710, 43711, 43712, 43713, 43714]
def part10 : List ℕ := [43715, 43716, 43717, 43718, 43719, 43720, 43721, 43722, 43723, 43724, 43725, 43726, 43727, 43728, 43729, 43730]
def part11 : List ℕ := [43731, 43732, 43733, 43734, 43735, 43736, 43737, 43738, 43739, 43740, 43741, 43742, 43743, 43744, 43745, 43746]
def part12 : List ℕ := [43747, 43748, 43749, 43750, 43751, 43752, 43753, 43754, 43755, 43756, 43757, 43758, 43759, 43760, 43761, 43762]
def part13 : List ℕ := [43763, 43764, 43765, 43766, 43767, 43768, 43769, 43770, 43771, 43772, 43773, 43774, 43775, 43776, 43777, 43778]
def part14 : List ℕ := [43779, 43780, 43781, 43782, 43783, 43784, 43785, 43786, 43787, 43788, 43789, 43790, 43791, 43792, 43793, 43794]
def part15 : List ℕ := [43795, 43796, 43797, 43798, 43799, 43800, 43801, 43802, 43803, 43804, 43805, 43806, 43807, 43808, 43809, 43810]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem parts_exact : allParts = List.range' 43555 256 := by decide +kernel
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
theorem chunk_checked : (List.range' 43555 256).all ordOk3 = true := by
  rw [← parts_exact]
  exact (all_append_true ordOk3 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true ordOk3 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true ordOk3 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true ordOk3 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true ordOk3 part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true ordOk3 part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true ordOk3 part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true ordOk3 part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true ordOk3 part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true ordOk3 part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true ordOk3 part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true ordOk3 part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true ordOk3 part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true ordOk3 part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true ordOk3 part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.O19_43555

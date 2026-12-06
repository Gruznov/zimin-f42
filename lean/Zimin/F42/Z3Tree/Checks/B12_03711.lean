import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B12_03711`: parents 3711 … 3838

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 6703
(`brOkD desc 6703`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 6703 3711 3839` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B12_03711
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨5940, by decide⟩, .live ⟨5941, by decide⟩),
  (.live ⟨5942, by decide⟩, .live ⟨5943, by decide⟩),
  (.live ⟨5944, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨5945, by decide⟩),
  (.live ⟨5946, by decide⟩, .live ⟨5947, by decide⟩),
  (.live ⟨5948, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨5949, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨5950, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨5951, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨5952, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,false], .live ⟨5953, by decide⟩),
  (.live ⟨5954, by decide⟩, .live ⟨5955, by decide⟩),
  (.live ⟨5956, by decide⟩, .live ⟨5957, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨5958, by decide⟩),
  (.live ⟨5959, by decide⟩, .cut ⟨[true], [false], [false,false,true,true]⟩ [true,false,true,false,false,true,true,true,false,true]),
  (.live ⟨5960, by decide⟩, .live ⟨5961, by decide⟩),
  (.live ⟨5962, by decide⟩, .live ⟨5963, by decide⟩),
  (.live ⟨5964, by decide⟩, .live ⟨5965, by decide⟩),
  (.live ⟨5966, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨5967, by decide⟩),
  (.live ⟨5968, by decide⟩, .live ⟨5969, by decide⟩),
  (.live ⟨5970, by decide⟩, .live ⟨5971, by decide⟩),
  (.live ⟨5972, by decide⟩, .live ⟨5973, by decide⟩),
  (.live ⟨5974, by decide⟩, .live ⟨5975, by decide⟩),
  (.live ⟨5976, by decide⟩, .cut ⟨[true], [false], [true,true,false,false]⟩ [true,false,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨5977, by decide⟩, .live ⟨5978, by decide⟩),
  (.live ⟨5979, by decide⟩, .live ⟨5980, by decide⟩),
  (.live ⟨5981, by decide⟩, .live ⟨5982, by decide⟩),
  (.live ⟨5983, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨5984, by decide⟩, .live ⟨5985, by decide⟩),
  (.live ⟨5986, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,true,false,true]),
  (.live ⟨5987, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨5988, by decide⟩),
  (.live ⟨5989, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,true,true,false,true]),
  (.live ⟨5990, by decide⟩, .live ⟨5991, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨5992, by decide⟩),
  (.live ⟨5993, by decide⟩, .live ⟨5994, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨5995, by decide⟩),
  (.live ⟨5996, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,true,false,false,true,false,true]),
  (.live ⟨5997, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨5998, by decide⟩, .live ⟨5999, by decide⟩),
  (.live ⟨6000, by decide⟩, .live ⟨6001, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨6002, by decide⟩),
  (.live ⟨6003, by decide⟩, .live ⟨6004, by decide⟩),
  (.live ⟨6005, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,true,false,true]),
  (.live ⟨6006, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨6007, by decide⟩),
  (.live ⟨6008, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨6009, by decide⟩, .live ⟨6010, by decide⟩),
  (.live ⟨6011, by decide⟩, .live ⟨6012, by decide⟩),
  (.live ⟨6013, by decide⟩, .live ⟨6014, by decide⟩),
  (.live ⟨6015, by decide⟩, .live ⟨6016, by decide⟩),
  (.live ⟨6017, by decide⟩, .live ⟨6018, by decide⟩),
  (.live ⟨6019, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,true,false,true]),
  (.live ⟨6020, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨6021, by decide⟩, .live ⟨6022, by decide⟩),
  (.live ⟨6023, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨6024, by decide⟩, .live ⟨6025, by decide⟩),
  (.live ⟨6026, by decide⟩, .live ⟨6027, by decide⟩),
  (.live ⟨6028, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,true,false,true]),
  (.live ⟨6029, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨6030, by decide⟩, .live ⟨6031, by decide⟩),
  (.live ⟨6032, by decide⟩, .live ⟨6033, by decide⟩),
  (.live ⟨6034, by decide⟩, .live ⟨6035, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨6036, by decide⟩),
  (.live ⟨6037, by decide⟩, .live ⟨6038, by decide⟩),
  (.live ⟨6039, by decide⟩, .live ⟨6040, by decide⟩),
  (.live ⟨6041, by decide⟩, .live ⟨6042, by decide⟩),
  (.live ⟨6043, by decide⟩, .live ⟨6044, by decide⟩),
  (.live ⟨6045, by decide⟩, .live ⟨6046, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨6047, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨6048, by decide⟩),
  (.live ⟨6049, by decide⟩, .live ⟨6050, by decide⟩),
  (.live ⟨6051, by decide⟩, .live ⟨6052, by decide⟩),
  (.live ⟨6053, by decide⟩, .live ⟨6054, by decide⟩),
  (.live ⟨6055, by decide⟩, .live ⟨6056, by decide⟩),
  (.live ⟨6057, by decide⟩, .live ⟨6058, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨6059, by decide⟩),
  (.live ⟨6060, by decide⟩, .live ⟨6061, by decide⟩),
  (.live ⟨6062, by decide⟩, .live ⟨6063, by decide⟩),
  (.live ⟨6064, by decide⟩, .live ⟨6065, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨6066, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨6067, by decide⟩),
  (.live ⟨6068, by decide⟩, .live ⟨6069, by decide⟩),
  (.live ⟨6070, by decide⟩, .live ⟨6071, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨6072, by decide⟩),
  (.live ⟨6073, by decide⟩, .live ⟨6074, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .live ⟨6075, by decide⟩),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨6076, by decide⟩),
  (.live ⟨6077, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨6078, by decide⟩, .live ⟨6079, by decide⟩),
  (.live ⟨6080, by decide⟩, .live ⟨6081, by decide⟩),
  (.live ⟨6082, by decide⟩, .live ⟨6083, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .live ⟨6084, by decide⟩),
  (.live ⟨6085, by decide⟩, .live ⟨6086, by decide⟩),
  (.live ⟨6087, by decide⟩, .live ⟨6088, by decide⟩),
  (.live ⟨6089, by decide⟩, .live ⟨6090, by decide⟩),
  (.live ⟨6091, by decide⟩, .live ⟨6092, by decide⟩),
  (.live ⟨6093, by decide⟩, .live ⟨6094, by decide⟩),
  (.live ⟨6095, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨6096, by decide⟩),
  (.live ⟨6097, by decide⟩, .live ⟨6098, by decide⟩),
  (.live ⟨6099, by decide⟩, .live ⟨6100, by decide⟩),
  (.live ⟨6101, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨6102, by decide⟩),
  (.live ⟨6103, by decide⟩, .live ⟨6104, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨6105, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨6106, by decide⟩),
  (.live ⟨6107, by decide⟩, .live ⟨6108, by decide⟩),
  (.live ⟨6109, by decide⟩, .live ⟨6110, by decide⟩),
  (.live ⟨6111, by decide⟩, .live ⟨6112, by decide⟩),
  (.live ⟨6113, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨6114, by decide⟩, .live ⟨6115, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨6116, by decide⟩),
  (.live ⟨6117, by decide⟩, .live ⟨6118, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .live ⟨6119, by decide⟩),
  (.live ⟨6120, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨6121, by decide⟩, .live ⟨6122, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨6123, by decide⟩),
  (.live ⟨6124, by decide⟩, .live ⟨6125, by decide⟩),
  (.live ⟨6126, by decide⟩, .live ⟨6127, by decide⟩),
  (.live ⟨6128, by decide⟩, .live ⟨6129, by decide⟩),
  (.live ⟨6130, by decide⟩, .live ⟨6131, by decide⟩),
  (.live ⟨6132, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .live ⟨6133, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨6134, by decide⟩),
  (.live ⟨6135, by decide⟩, .live ⟨6136, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 3711 < data.size then data[k - 3711]'h else (.missing, .missing)
def part0 : List ℕ := [3711, 3712, 3713, 3714, 3715, 3716, 3717, 3718, 3719, 3720, 3721, 3722, 3723, 3724, 3725, 3726]
def part1 : List ℕ := [3727, 3728, 3729, 3730, 3731, 3732, 3733, 3734, 3735, 3736, 3737, 3738, 3739, 3740, 3741, 3742]
def part2 : List ℕ := [3743, 3744, 3745, 3746, 3747, 3748, 3749, 3750, 3751, 3752, 3753, 3754, 3755, 3756, 3757, 3758]
def part3 : List ℕ := [3759, 3760, 3761, 3762, 3763, 3764, 3765, 3766, 3767, 3768, 3769, 3770, 3771, 3772, 3773, 3774]
def part4 : List ℕ := [3775, 3776, 3777, 3778, 3779, 3780, 3781, 3782, 3783, 3784, 3785, 3786, 3787, 3788, 3789, 3790]
def part5 : List ℕ := [3791, 3792, 3793, 3794, 3795, 3796, 3797, 3798, 3799, 3800, 3801, 3802, 3803, 3804, 3805, 3806]
def part6 : List ℕ := [3807, 3808, 3809, 3810, 3811, 3812, 3813, 3814, 3815, 3816, 3817, 3818, 3819, 3820, 3821, 3822]
def part7 : List ℕ := [3823, 3824, 3825, 3826, 3827, 3828, 3829, 3830, 3831, 3832, 3833, 3834, 3835, 3836, 3837, 3838]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 3711 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 6703) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 6703) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 6703) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 6703) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 6703) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 6703) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 6703) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 6703) = true := by decide +kernel
theorem chunk_checked : (List.range' 3711 128).all (brOkD desc 6703) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 6703) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 6703) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 6703) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 6703) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 6703) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 6703) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 6703) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 6703 3711 3839 := isem_of_all desc 6703 3711 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B12_03711

import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B12_03839`: parents 3839 … 3966

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 6703
(`brOkD desc 6703`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 6703 3839 3967` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B12_03839
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨6137, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨6138, by decide⟩, .live ⟨6139, by decide⟩),
  (.live ⟨6140, by decide⟩, .live ⟨6141, by decide⟩),
  (.live ⟨6142, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .live ⟨6143, by decide⟩),
  (.live ⟨6144, by decide⟩, .live ⟨6145, by decide⟩),
  (.live ⟨6146, by decide⟩, .live ⟨6147, by decide⟩),
  (.live ⟨6148, by decide⟩, .live ⟨6149, by decide⟩),
  (.live ⟨6150, by decide⟩, .live ⟨6151, by decide⟩),
  (.live ⟨6152, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨6153, by decide⟩),
  (.live ⟨6154, by decide⟩, .live ⟨6155, by decide⟩),
  (.live ⟨6156, by decide⟩, .live ⟨6157, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨6158, by decide⟩),
  (.live ⟨6159, by decide⟩, .live ⟨6160, by decide⟩),
  (.live ⟨6161, by decide⟩, .live ⟨6162, by decide⟩),
  (.live ⟨6163, by decide⟩, .live ⟨6164, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true]⟩ [false,true,false,false,false,true,true,false,true,false], .live ⟨6165, by decide⟩),
  (.live ⟨6166, by decide⟩, .live ⟨6167, by decide⟩),
  (.live ⟨6168, by decide⟩, .live ⟨6169, by decide⟩),
  (.live ⟨6170, by decide⟩, .live ⟨6171, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨6172, by decide⟩),
  (.live ⟨6173, by decide⟩, .live ⟨6174, by decide⟩),
  (.live ⟨6175, by decide⟩, .live ⟨6176, by decide⟩),
  (.live ⟨6177, by decide⟩, .live ⟨6178, by decide⟩),
  (.live ⟨6179, by decide⟩, .live ⟨6180, by decide⟩),
  (.live ⟨6181, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨6182, by decide⟩),
  (.live ⟨6183, by decide⟩, .live ⟨6184, by decide⟩),
  (.live ⟨6185, by decide⟩, .live ⟨6186, by decide⟩),
  (.live ⟨6187, by decide⟩, .live ⟨6188, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨6189, by decide⟩),
  (.live ⟨6190, by decide⟩, .live ⟨6191, by decide⟩),
  (.live ⟨6192, by decide⟩, .cut ⟨[true], [false,false], [false,true,false,true]⟩ [true,false,false,true,false,true,false,true,true,false,false,true]),
  (.live ⟨6193, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨6194, by decide⟩, .live ⟨6195, by decide⟩),
  (.live ⟨6196, by decide⟩, .live ⟨6197, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨6198, by decide⟩),
  (.live ⟨6199, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨6200, by decide⟩, .live ⟨6201, by decide⟩),
  (.live ⟨6202, by decide⟩, .live ⟨6203, by decide⟩),
  (.live ⟨6204, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨6205, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨6206, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨6207, by decide⟩),
  (.live ⟨6208, by decide⟩, .live ⟨6209, by decide⟩),
  (.live ⟨6210, by decide⟩, .live ⟨6211, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨6212, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false]⟩ [true,false,false,true,true,false,false,false,true,false,false,true]),
  (.live ⟨6213, by decide⟩, .live ⟨6214, by decide⟩),
  (.live ⟨6215, by decide⟩, .live ⟨6216, by decide⟩),
  (.live ⟨6217, by decide⟩, .live ⟨6218, by decide⟩),
  (.live ⟨6219, by decide⟩, .live ⟨6220, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .live ⟨6221, by decide⟩),
  (.live ⟨6222, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨6223, by decide⟩, .live ⟨6224, by decide⟩),
  (.live ⟨6225, by decide⟩, .live ⟨6226, by decide⟩),
  (.live ⟨6227, by decide⟩, .live ⟨6228, by decide⟩),
  (.live ⟨6229, by decide⟩, .live ⟨6230, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨6231, by decide⟩),
  (.live ⟨6232, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨6233, by decide⟩, .live ⟨6234, by decide⟩),
  (.live ⟨6235, by decide⟩, .live ⟨6236, by decide⟩),
  (.live ⟨6237, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨6238, by decide⟩),
  (.live ⟨6239, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨6240, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨6241, by decide⟩, .live ⟨6242, by decide⟩),
  (.live ⟨6243, by decide⟩, .live ⟨6244, by decide⟩),
  (.live ⟨6245, by decide⟩, .live ⟨6246, by decide⟩),
  (.live ⟨6247, by decide⟩, .live ⟨6248, by decide⟩),
  (.live ⟨6249, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨6250, by decide⟩, .live ⟨6251, by decide⟩),
  (.live ⟨6252, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨6253, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.live ⟨6254, by decide⟩, .cut ⟨[true], [false,false], [true,true,false,true]⟩ [true,false,false,true,true,true,false,true,true,false,false,true]),
  (.live ⟨6255, by decide⟩, .live ⟨6256, by decide⟩),
  (.live ⟨6257, by decide⟩, .live ⟨6258, by decide⟩),
  (.live ⟨6259, by decide⟩, .live ⟨6260, by decide⟩),
  (.live ⟨6261, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,false]⟩ [true,false,false,true,true,true,true,false,true,false,false,true]),
  (.live ⟨6262, by decide⟩, .live ⟨6263, by decide⟩),
  (.live ⟨6264, by decide⟩, .live ⟨6265, by decide⟩),
  (.live ⟨6266, by decide⟩, .live ⟨6267, by decide⟩),
  (.live ⟨6268, by decide⟩, .live ⟨6269, by decide⟩),
  (.live ⟨6270, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨6271, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨6272, by decide⟩, .live ⟨6273, by decide⟩),
  (.live ⟨6274, by decide⟩, .live ⟨6275, by decide⟩),
  (.live ⟨6276, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,true]),
  (.live ⟨6277, by decide⟩, .live ⟨6278, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨6279, by decide⟩),
  (.live ⟨6280, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨6281, by decide⟩, .live ⟨6282, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false]⟩ [false,true,false,false,false,true,true,false,false,true,false], .live ⟨6283, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨6284, by decide⟩),
  (.live ⟨6285, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨6286, by decide⟩, .live ⟨6287, by decide⟩),
  (.live ⟨6288, by decide⟩, .live ⟨6289, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨6290, by decide⟩),
  (.live ⟨6291, by decide⟩, .live ⟨6292, by decide⟩),
  (.live ⟨6293, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true]⟩ [true,false,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨6294, by decide⟩, .live ⟨6295, by decide⟩),
  (.live ⟨6296, by decide⟩, .live ⟨6297, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨6298, by decide⟩),
  (.live ⟨6299, by decide⟩, .live ⟨6300, by decide⟩),
  (.live ⟨6301, by decide⟩, .live ⟨6302, by decide⟩),
  (.live ⟨6303, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨6304, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨6305, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨6306, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨6307, by decide⟩),
  (.live ⟨6308, by decide⟩, .live ⟨6309, by decide⟩),
  (.live ⟨6310, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨6311, by decide⟩, .live ⟨6312, by decide⟩),
  (.live ⟨6313, by decide⟩, .live ⟨6314, by decide⟩),
  (.live ⟨6315, by decide⟩, .cut ⟨[true], [false], [false,false,true,true]⟩ [true,false,true,false,false,true,true,true,false,true]),
  (.live ⟨6316, by decide⟩, .live ⟨6317, by decide⟩),
  (.live ⟨6318, by decide⟩, .live ⟨6319, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,true,false], .live ⟨6320, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨6321, by decide⟩),
  (.live ⟨6322, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨6323, by decide⟩, .live ⟨6324, by decide⟩),
  (.live ⟨6325, by decide⟩, .live ⟨6326, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,false,true,false], .live ⟨6327, by decide⟩),
  (.live ⟨6328, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨6329, by decide⟩, .live ⟨6330, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,false], .live ⟨6331, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 3839 < data.size then data[k - 3839]'h else (.missing, .missing)
def part0 : List ℕ := [3839, 3840, 3841, 3842, 3843, 3844, 3845, 3846, 3847, 3848, 3849, 3850, 3851, 3852, 3853, 3854]
def part1 : List ℕ := [3855, 3856, 3857, 3858, 3859, 3860, 3861, 3862, 3863, 3864, 3865, 3866, 3867, 3868, 3869, 3870]
def part2 : List ℕ := [3871, 3872, 3873, 3874, 3875, 3876, 3877, 3878, 3879, 3880, 3881, 3882, 3883, 3884, 3885, 3886]
def part3 : List ℕ := [3887, 3888, 3889, 3890, 3891, 3892, 3893, 3894, 3895, 3896, 3897, 3898, 3899, 3900, 3901, 3902]
def part4 : List ℕ := [3903, 3904, 3905, 3906, 3907, 3908, 3909, 3910, 3911, 3912, 3913, 3914, 3915, 3916, 3917, 3918]
def part5 : List ℕ := [3919, 3920, 3921, 3922, 3923, 3924, 3925, 3926, 3927, 3928, 3929, 3930, 3931, 3932, 3933, 3934]
def part6 : List ℕ := [3935, 3936, 3937, 3938, 3939, 3940, 3941, 3942, 3943, 3944, 3945, 3946, 3947, 3948, 3949, 3950]
def part7 : List ℕ := [3951, 3952, 3953, 3954, 3955, 3956, 3957, 3958, 3959, 3960, 3961, 3962, 3963, 3964, 3965, 3966]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 3839 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 6703) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 6703) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 6703) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 6703) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 6703) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 6703) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 6703) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 6703) = true := by decide +kernel
theorem chunk_checked : (List.range' 3839 128).all (brOkD desc 6703) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 6703) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 6703) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 6703) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 6703) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 6703) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 6703) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 6703) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 6703 3839 3967 := isem_of_all desc 6703 3839 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B12_03839

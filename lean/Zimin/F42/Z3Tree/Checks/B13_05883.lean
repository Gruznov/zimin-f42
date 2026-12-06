import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B13_05883`: parents 5883 … 6010

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 10263
(`brOkD desc 10263`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 10263 5883 6011` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B13_05883
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨9090, by decide⟩),
  (.live ⟨9091, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨9092, by decide⟩, .live ⟨9093, by decide⟩),
  (.live ⟨9094, by decide⟩, .live ⟨9095, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨9096, by decide⟩),
  (.live ⟨9097, by decide⟩, .live ⟨9098, by decide⟩),
  (.live ⟨9099, by decide⟩, .live ⟨9100, by decide⟩),
  (.live ⟨9101, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨9102, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨9103, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨9104, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨9105, by decide⟩),
  (.live ⟨9106, by decide⟩, .live ⟨9107, by decide⟩),
  (.live ⟨9108, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨9109, by decide⟩, .live ⟨9110, by decide⟩),
  (.live ⟨9111, by decide⟩, .live ⟨9112, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨9113, by decide⟩),
  (.live ⟨9114, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨9115, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨9116, by decide⟩, .live ⟨9117, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨9118, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,true,false], .live ⟨9119, by decide⟩),
  (.live ⟨9120, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨9121, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨9122, by decide⟩, .live ⟨9123, by decide⟩),
  (.live ⟨9124, by decide⟩, .live ⟨9125, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,true,false], .live ⟨9126, by decide⟩),
  (.live ⟨9127, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨9128, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨9129, by decide⟩, .live ⟨9130, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,true,false], .live ⟨9131, by decide⟩),
  (.live ⟨9132, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨9133, by decide⟩, .live ⟨9134, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,false], .live ⟨9135, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨9136, by decide⟩),
  (.live ⟨9137, by decide⟩, .live ⟨9138, by decide⟩),
  (.live ⟨9139, by decide⟩, .live ⟨9140, by decide⟩),
  (.live ⟨9141, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨9142, by decide⟩, .live ⟨9143, by decide⟩),
  (.live ⟨9144, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,false,false,true,true,false], .live ⟨9145, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨9146, by decide⟩),
  (.live ⟨9147, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨9148, by decide⟩, .live ⟨9149, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨9150, by decide⟩),
  (.live ⟨9151, by decide⟩, .live ⟨9152, by decide⟩),
  (.live ⟨9153, by decide⟩, .live ⟨9154, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨9155, by decide⟩),
  (.live ⟨9156, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨9157, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨9158, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨9159, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,true,true,false], .live ⟨9160, by decide⟩),
  (.live ⟨9161, by decide⟩, .live ⟨9162, by decide⟩),
  (.live ⟨9163, by decide⟩, .live ⟨9164, by decide⟩),
  (.live ⟨9165, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨9166, by decide⟩, .live ⟨9167, by decide⟩),
  (.live ⟨9168, by decide⟩, .live ⟨9169, by decide⟩),
  (.live ⟨9170, by decide⟩, .live ⟨9171, by decide⟩),
  (.live ⟨9172, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨9173, by decide⟩),
  (.live ⟨9174, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨9175, by decide⟩, .live ⟨9176, by decide⟩),
  (.live ⟨9177, by decide⟩, .live ⟨9178, by decide⟩),
  (.live ⟨9179, by decide⟩, .live ⟨9180, by decide⟩),
  (.live ⟨9181, by decide⟩, .live ⟨9182, by decide⟩),
  (.live ⟨9183, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨9184, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨9185, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,false], .live ⟨9186, by decide⟩),
  (.live ⟨9187, by decide⟩, .live ⟨9188, by decide⟩),
  (.live ⟨9189, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true]⟩ [true,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨9190, by decide⟩, .live ⟨9191, by decide⟩),
  (.live ⟨9192, by decide⟩, .live ⟨9193, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨9194, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .live ⟨9195, by decide⟩),
  (.live ⟨9196, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨9197, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨9198, by decide⟩, .live ⟨9199, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨9200, by decide⟩),
  (.live ⟨9201, by decide⟩, .live ⟨9202, by decide⟩),
  (.live ⟨9203, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨9204, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨9205, by decide⟩),
  (.live ⟨9206, by decide⟩, .live ⟨9207, by decide⟩),
  (.live ⟨9208, by decide⟩, .live ⟨9209, by decide⟩),
  (.live ⟨9210, by decide⟩, .live ⟨9211, by decide⟩),
  (.live ⟨9212, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨9213, by decide⟩, .live ⟨9214, by decide⟩),
  (.live ⟨9215, by decide⟩, .live ⟨9216, by decide⟩),
  (.live ⟨9217, by decide⟩, .live ⟨9218, by decide⟩),
  (.live ⟨9219, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false]⟩ [true,false,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨9220, by decide⟩, .live ⟨9221, by decide⟩),
  (.live ⟨9222, by decide⟩, .live ⟨9223, by decide⟩),
  (.live ⟨9224, by decide⟩, .live ⟨9225, by decide⟩),
  (.live ⟨9226, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false]⟩ [true,false,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨9227, by decide⟩, .live ⟨9228, by decide⟩),
  (.live ⟨9229, by decide⟩, .live ⟨9230, by decide⟩),
  (.live ⟨9231, by decide⟩, .live ⟨9232, by decide⟩),
  (.live ⟨9233, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.live ⟨9234, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨9235, by decide⟩),
  (.live ⟨9236, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.live ⟨9237, by decide⟩, .live ⟨9238, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨9239, by decide⟩),
  (.live ⟨9240, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,false,true,false,false,true,false,true]),
  (.live ⟨9241, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.live ⟨9242, by decide⟩, .live ⟨9243, by decide⟩),
  (.live ⟨9244, by decide⟩, .live ⟨9245, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨9246, by decide⟩),
  (.live ⟨9247, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨9248, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨9249, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,false,false,true]⟩ [true,false,true,true,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨9250, by decide⟩, .live ⟨9251, by decide⟩),
  (.live ⟨9252, by decide⟩, .live ⟨9253, by decide⟩),
  (.live ⟨9254, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,true,false,false]⟩ [true,false,true,true,true,false,false,true,true,false,false,true,false,true]),
  (.live ⟨9255, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨9256, by decide⟩, .live ⟨9257, by decide⟩),
  (.live ⟨9258, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.live ⟨9259, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨9260, by decide⟩),
  (.live ⟨9261, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.live ⟨9262, by decide⟩, .live ⟨9263, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨9264, by decide⟩),
  (.live ⟨9265, by decide⟩, .live ⟨9266, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨9267, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 5883 < data.size then data[k - 5883]'h else (.missing, .missing)
def part0 : List ℕ := [5883, 5884, 5885, 5886, 5887, 5888, 5889, 5890, 5891, 5892, 5893, 5894, 5895, 5896, 5897, 5898]
def part1 : List ℕ := [5899, 5900, 5901, 5902, 5903, 5904, 5905, 5906, 5907, 5908, 5909, 5910, 5911, 5912, 5913, 5914]
def part2 : List ℕ := [5915, 5916, 5917, 5918, 5919, 5920, 5921, 5922, 5923, 5924, 5925, 5926, 5927, 5928, 5929, 5930]
def part3 : List ℕ := [5931, 5932, 5933, 5934, 5935, 5936, 5937, 5938, 5939, 5940, 5941, 5942, 5943, 5944, 5945, 5946]
def part4 : List ℕ := [5947, 5948, 5949, 5950, 5951, 5952, 5953, 5954, 5955, 5956, 5957, 5958, 5959, 5960, 5961, 5962]
def part5 : List ℕ := [5963, 5964, 5965, 5966, 5967, 5968, 5969, 5970, 5971, 5972, 5973, 5974, 5975, 5976, 5977, 5978]
def part6 : List ℕ := [5979, 5980, 5981, 5982, 5983, 5984, 5985, 5986, 5987, 5988, 5989, 5990, 5991, 5992, 5993, 5994]
def part7 : List ℕ := [5995, 5996, 5997, 5998, 5999, 6000, 6001, 6002, 6003, 6004, 6005, 6006, 6007, 6008, 6009, 6010]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 5883 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 10263) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 10263) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 10263) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 10263) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 10263) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 10263) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 10263) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 10263) = true := by decide +kernel
theorem chunk_checked : (List.range' 5883 128).all (brOkD desc 10263) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 10263) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 10263) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 10263) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 10263) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 10263) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 10263) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 10263) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 10263 5883 6011 := isem_of_all desc 10263 5883 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B13_05883

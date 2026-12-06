import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_73927`: IDs 73927 … 74054

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 73927 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_73927
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨73927, by decide⟩,⟨73928, by decide⟩,⟨73929, by decide⟩,⟨73930, by decide⟩,⟨73931, by decide⟩,⟨73932, by decide⟩,⟨73933, by decide⟩,⟨73934, by decide⟩,⟨73935, by decide⟩,⟨73936, by decide⟩,⟨73937, by decide⟩,⟨73938, by decide⟩,⟨73939, by decide⟩,⟨73940, by decide⟩,⟨73941, by decide⟩,⟨73942, by decide⟩]
def part1 : List (Fin 77381) := [⟨73943, by decide⟩,⟨73944, by decide⟩,⟨73945, by decide⟩,⟨73946, by decide⟩,⟨73947, by decide⟩,⟨73948, by decide⟩,⟨73949, by decide⟩,⟨73950, by decide⟩,⟨73951, by decide⟩,⟨73952, by decide⟩,⟨73953, by decide⟩,⟨73954, by decide⟩,⟨73955, by decide⟩,⟨73956, by decide⟩,⟨73957, by decide⟩,⟨73958, by decide⟩]
def part2 : List (Fin 77381) := [⟨73959, by decide⟩,⟨73960, by decide⟩,⟨73961, by decide⟩,⟨73962, by decide⟩,⟨73963, by decide⟩,⟨73964, by decide⟩,⟨73965, by decide⟩,⟨73966, by decide⟩,⟨73967, by decide⟩,⟨73968, by decide⟩,⟨73969, by decide⟩,⟨73970, by decide⟩,⟨73971, by decide⟩,⟨73972, by decide⟩,⟨73973, by decide⟩,⟨73974, by decide⟩]
def part3 : List (Fin 77381) := [⟨73975, by decide⟩,⟨73976, by decide⟩,⟨73977, by decide⟩,⟨73978, by decide⟩,⟨73979, by decide⟩,⟨73980, by decide⟩,⟨73981, by decide⟩,⟨73982, by decide⟩,⟨73983, by decide⟩,⟨73984, by decide⟩,⟨73985, by decide⟩,⟨73986, by decide⟩,⟨73987, by decide⟩,⟨73988, by decide⟩,⟨73989, by decide⟩,⟨73990, by decide⟩]
def part4 : List (Fin 77381) := [⟨73991, by decide⟩,⟨73992, by decide⟩,⟨73993, by decide⟩,⟨73994, by decide⟩,⟨73995, by decide⟩,⟨73996, by decide⟩,⟨73997, by decide⟩,⟨73998, by decide⟩,⟨73999, by decide⟩,⟨74000, by decide⟩,⟨74001, by decide⟩,⟨74002, by decide⟩,⟨74003, by decide⟩,⟨74004, by decide⟩,⟨74005, by decide⟩,⟨74006, by decide⟩]
def part5 : List (Fin 77381) := [⟨74007, by decide⟩,⟨74008, by decide⟩,⟨74009, by decide⟩,⟨74010, by decide⟩,⟨74011, by decide⟩,⟨74012, by decide⟩,⟨74013, by decide⟩,⟨74014, by decide⟩,⟨74015, by decide⟩,⟨74016, by decide⟩,⟨74017, by decide⟩,⟨74018, by decide⟩,⟨74019, by decide⟩,⟨74020, by decide⟩,⟨74021, by decide⟩,⟨74022, by decide⟩]
def part6 : List (Fin 77381) := [⟨74023, by decide⟩,⟨74024, by decide⟩,⟨74025, by decide⟩,⟨74026, by decide⟩,⟨74027, by decide⟩,⟨74028, by decide⟩,⟨74029, by decide⟩,⟨74030, by decide⟩,⟨74031, by decide⟩,⟨74032, by decide⟩,⟨74033, by decide⟩,⟨74034, by decide⟩,⟨74035, by decide⟩,⟨74036, by decide⟩,⟨74037, by decide⟩,⟨74038, by decide⟩]
def part7 : List (Fin 77381) := [⟨74039, by decide⟩,⟨74040, by decide⟩,⟨74041, by decide⟩,⟨74042, by decide⟩,⟨74043, by decide⟩,⟨74044, by decide⟩,⟨74045, by decide⟩,⟨74046, by decide⟩,⟨74047, by decide⟩,⟨74048, by decide⟩,⟨74049, by decide⟩,⟨74050, by decide⟩,⟨74051, by decide⟩,⟨74052, by decide⟩,⟨74053, by decide⟩,⟨74054, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 73927 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 73927 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_73927

import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_07983`: IDs 7983 … 8110

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 7983 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_07983
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨7983, by decide⟩,⟨7984, by decide⟩,⟨7985, by decide⟩,⟨7986, by decide⟩,⟨7987, by decide⟩,⟨7988, by decide⟩,⟨7989, by decide⟩,⟨7990, by decide⟩,⟨7991, by decide⟩,⟨7992, by decide⟩,⟨7993, by decide⟩,⟨7994, by decide⟩,⟨7995, by decide⟩,⟨7996, by decide⟩,⟨7997, by decide⟩,⟨7998, by decide⟩]
def part1 : List (Fin 77381) := [⟨7999, by decide⟩,⟨8000, by decide⟩,⟨8001, by decide⟩,⟨8002, by decide⟩,⟨8003, by decide⟩,⟨8004, by decide⟩,⟨8005, by decide⟩,⟨8006, by decide⟩,⟨8007, by decide⟩,⟨8008, by decide⟩,⟨8009, by decide⟩,⟨8010, by decide⟩,⟨8011, by decide⟩,⟨8012, by decide⟩,⟨8013, by decide⟩,⟨8014, by decide⟩]
def part2 : List (Fin 77381) := [⟨8015, by decide⟩,⟨8016, by decide⟩,⟨8017, by decide⟩,⟨8018, by decide⟩,⟨8019, by decide⟩,⟨8020, by decide⟩,⟨8021, by decide⟩,⟨8022, by decide⟩,⟨8023, by decide⟩,⟨8024, by decide⟩,⟨8025, by decide⟩,⟨8026, by decide⟩,⟨8027, by decide⟩,⟨8028, by decide⟩,⟨8029, by decide⟩,⟨8030, by decide⟩]
def part3 : List (Fin 77381) := [⟨8031, by decide⟩,⟨8032, by decide⟩,⟨8033, by decide⟩,⟨8034, by decide⟩,⟨8035, by decide⟩,⟨8036, by decide⟩,⟨8037, by decide⟩,⟨8038, by decide⟩,⟨8039, by decide⟩,⟨8040, by decide⟩,⟨8041, by decide⟩,⟨8042, by decide⟩,⟨8043, by decide⟩,⟨8044, by decide⟩,⟨8045, by decide⟩,⟨8046, by decide⟩]
def part4 : List (Fin 77381) := [⟨8047, by decide⟩,⟨8048, by decide⟩,⟨8049, by decide⟩,⟨8050, by decide⟩,⟨8051, by decide⟩,⟨8052, by decide⟩,⟨8053, by decide⟩,⟨8054, by decide⟩,⟨8055, by decide⟩,⟨8056, by decide⟩,⟨8057, by decide⟩,⟨8058, by decide⟩,⟨8059, by decide⟩,⟨8060, by decide⟩,⟨8061, by decide⟩,⟨8062, by decide⟩]
def part5 : List (Fin 77381) := [⟨8063, by decide⟩,⟨8064, by decide⟩,⟨8065, by decide⟩,⟨8066, by decide⟩,⟨8067, by decide⟩,⟨8068, by decide⟩,⟨8069, by decide⟩,⟨8070, by decide⟩,⟨8071, by decide⟩,⟨8072, by decide⟩,⟨8073, by decide⟩,⟨8074, by decide⟩,⟨8075, by decide⟩,⟨8076, by decide⟩,⟨8077, by decide⟩,⟨8078, by decide⟩]
def part6 : List (Fin 77381) := [⟨8079, by decide⟩,⟨8080, by decide⟩,⟨8081, by decide⟩,⟨8082, by decide⟩,⟨8083, by decide⟩,⟨8084, by decide⟩,⟨8085, by decide⟩,⟨8086, by decide⟩,⟨8087, by decide⟩,⟨8088, by decide⟩,⟨8089, by decide⟩,⟨8090, by decide⟩,⟨8091, by decide⟩,⟨8092, by decide⟩,⟨8093, by decide⟩,⟨8094, by decide⟩]
def part7 : List (Fin 77381) := [⟨8095, by decide⟩,⟨8096, by decide⟩,⟨8097, by decide⟩,⟨8098, by decide⟩,⟨8099, by decide⟩,⟨8100, by decide⟩,⟨8101, by decide⟩,⟨8102, by decide⟩,⟨8103, by decide⟩,⟨8104, by decide⟩,⟨8105, by decide⟩,⟨8106, by decide⟩,⟨8107, by decide⟩,⟨8108, by decide⟩,⟨8109, by decide⟩,⟨8110, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 7983 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 7983 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_07983

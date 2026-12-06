import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_52051`: IDs 52051 … 52178

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 52051 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_52051
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨52051, by decide⟩,⟨52052, by decide⟩,⟨52053, by decide⟩,⟨52054, by decide⟩,⟨52055, by decide⟩,⟨52056, by decide⟩,⟨52057, by decide⟩,⟨52058, by decide⟩,⟨52059, by decide⟩,⟨52060, by decide⟩,⟨52061, by decide⟩,⟨52062, by decide⟩,⟨52063, by decide⟩,⟨52064, by decide⟩,⟨52065, by decide⟩,⟨52066, by decide⟩]
def part1 : List (Fin 77381) := [⟨52067, by decide⟩,⟨52068, by decide⟩,⟨52069, by decide⟩,⟨52070, by decide⟩,⟨52071, by decide⟩,⟨52072, by decide⟩,⟨52073, by decide⟩,⟨52074, by decide⟩,⟨52075, by decide⟩,⟨52076, by decide⟩,⟨52077, by decide⟩,⟨52078, by decide⟩,⟨52079, by decide⟩,⟨52080, by decide⟩,⟨52081, by decide⟩,⟨52082, by decide⟩]
def part2 : List (Fin 77381) := [⟨52083, by decide⟩,⟨52084, by decide⟩,⟨52085, by decide⟩,⟨52086, by decide⟩,⟨52087, by decide⟩,⟨52088, by decide⟩,⟨52089, by decide⟩,⟨52090, by decide⟩,⟨52091, by decide⟩,⟨52092, by decide⟩,⟨52093, by decide⟩,⟨52094, by decide⟩,⟨52095, by decide⟩,⟨52096, by decide⟩,⟨52097, by decide⟩,⟨52098, by decide⟩]
def part3 : List (Fin 77381) := [⟨52099, by decide⟩,⟨52100, by decide⟩,⟨52101, by decide⟩,⟨52102, by decide⟩,⟨52103, by decide⟩,⟨52104, by decide⟩,⟨52105, by decide⟩,⟨52106, by decide⟩,⟨52107, by decide⟩,⟨52108, by decide⟩,⟨52109, by decide⟩,⟨52110, by decide⟩,⟨52111, by decide⟩,⟨52112, by decide⟩,⟨52113, by decide⟩,⟨52114, by decide⟩]
def part4 : List (Fin 77381) := [⟨52115, by decide⟩,⟨52116, by decide⟩,⟨52117, by decide⟩,⟨52118, by decide⟩,⟨52119, by decide⟩,⟨52120, by decide⟩,⟨52121, by decide⟩,⟨52122, by decide⟩,⟨52123, by decide⟩,⟨52124, by decide⟩,⟨52125, by decide⟩,⟨52126, by decide⟩,⟨52127, by decide⟩,⟨52128, by decide⟩,⟨52129, by decide⟩,⟨52130, by decide⟩]
def part5 : List (Fin 77381) := [⟨52131, by decide⟩,⟨52132, by decide⟩,⟨52133, by decide⟩,⟨52134, by decide⟩,⟨52135, by decide⟩,⟨52136, by decide⟩,⟨52137, by decide⟩,⟨52138, by decide⟩,⟨52139, by decide⟩,⟨52140, by decide⟩,⟨52141, by decide⟩,⟨52142, by decide⟩,⟨52143, by decide⟩,⟨52144, by decide⟩,⟨52145, by decide⟩,⟨52146, by decide⟩]
def part6 : List (Fin 77381) := [⟨52147, by decide⟩,⟨52148, by decide⟩,⟨52149, by decide⟩,⟨52150, by decide⟩,⟨52151, by decide⟩,⟨52152, by decide⟩,⟨52153, by decide⟩,⟨52154, by decide⟩,⟨52155, by decide⟩,⟨52156, by decide⟩,⟨52157, by decide⟩,⟨52158, by decide⟩,⟨52159, by decide⟩,⟨52160, by decide⟩,⟨52161, by decide⟩,⟨52162, by decide⟩]
def part7 : List (Fin 77381) := [⟨52163, by decide⟩,⟨52164, by decide⟩,⟨52165, by decide⟩,⟨52166, by decide⟩,⟨52167, by decide⟩,⟨52168, by decide⟩,⟨52169, by decide⟩,⟨52170, by decide⟩,⟨52171, by decide⟩,⟨52172, by decide⟩,⟨52173, by decide⟩,⟨52174, by decide⟩,⟨52175, by decide⟩,⟨52176, by decide⟩,⟨52177, by decide⟩,⟨52178, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 52051 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 52051 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_52051

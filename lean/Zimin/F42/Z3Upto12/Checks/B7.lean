import Zimin.F42.Z3Upto12.Rows12

/-!
# Z3Upto12 — check module `B7`: IDs 2395 … 2522

`chunk_checked`: both branches of every ID by `ShortCircuit.branch` (= `checkBranch`) on the extended table
and every live child below 4219 (`brOkQN`), over `List.range' 2395 128`, proved in 8 explicit parts of at most 16 IDs
by plain `decide` (checked by the kernel; no native evaluation) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto12.Checks.B7
open Words Z3Core Z3Table Z3Prefix Z3Upto11

def part0 : List ℕ := [2395, 2396, 2397, 2398, 2399, 2400, 2401, 2402, 2403, 2404, 2405, 2406, 2407, 2408, 2409, 2410]
def part1 : List ℕ := [2411, 2412, 2413, 2414, 2415, 2416, 2417, 2418, 2419, 2420, 2421, 2422, 2423, 2424, 2425, 2426]
def part2 : List ℕ := [2427, 2428, 2429, 2430, 2431, 2432, 2433, 2434, 2435, 2436, 2437, 2438, 2439, 2440, 2441, 2442]
def part3 : List ℕ := [2443, 2444, 2445, 2446, 2447, 2448, 2449, 2450, 2451, 2452, 2453, 2454, 2455, 2456, 2457, 2458]
def part4 : List ℕ := [2459, 2460, 2461, 2462, 2463, 2464, 2465, 2466, 2467, 2468, 2469, 2470, 2471, 2472, 2473, 2474]
def part5 : List ℕ := [2475, 2476, 2477, 2478, 2479, 2480, 2481, 2482, 2483, 2484, 2485, 2486, 2487, 2488, 2489, 2490]
def part6 : List ℕ := [2491, 2492, 2493, 2494, 2495, 2496, 2497, 2498, 2499, 2500, 2501, 2502, 2503, 2504, 2505, 2506]
def part7 : List ℕ := [2507, 2508, 2509, 2510, 2511, 2512, 2513, 2514, 2515, 2516, 2517, 2518, 2519, 2520, 2521, 2522]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 2395 128 := by decide
theorem part0_checked : part0.all brOkQN = true := by decide
theorem part1_checked : part1.all brOkQN = true := by decide
theorem part2_checked : part2.all brOkQN = true := by decide
theorem part3_checked : part3.all brOkQN = true := by decide
theorem part4_checked : part4.all brOkQN = true := by decide
theorem part5_checked : part5.all brOkQN = true := by decide
theorem part6_checked : part6.all brOkQN = true := by decide
theorem part7_checked : part7.all brOkQN = true := by decide
theorem chunk_checked : (List.range' 2395 128).all brOkQN = true := by
  rw [← parts_exact]
  exact (all_append_true brOkQN part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true brOkQN part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true brOkQN part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true brOkQN part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true brOkQN part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true brOkQN part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true brOkQN part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Upto12.Checks.B7

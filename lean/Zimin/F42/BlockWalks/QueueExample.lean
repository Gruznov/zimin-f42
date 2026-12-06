import Zimin.F42.BlockWalks.Automaton
import Zimin.F42.BlockWalks.BlockExample

/-!
# Examples: the queues of `(01)⁷` (§4.3) and the block walk of `0¹⁴` (Example 4.14(2))

For `(01)⁷` the arrival flags and queues of the eight links are the table of §4.3 of the paper; a flagged triple is
shown there as `x^φ` (target `x`, flag `φ`), here as `(x, φ)`. At the paper's link `2` the queue `(a¹)` and
`L̄oop(b, 2) = (a⁰, b¹)` agree and merge to the departure queue `(a¹, b¹)`.

For `0¹⁴` the block walk has seven open roles with `d = 1` and a final role; it is a block walk for every `κ` with
`κ(0⁷) ≥ 8`, in particular for the capacity, which is at least `8` (`cap_z0`).
-/

namespace Zimin.F42.BlockWalks
open Words

/-- The arrival flags and the queues of `(01)⁷`, by target and flag; all advances are `1`. -/
theorem example_queues01 :
    (List.range 8).map (arrFlag L01) = [false, false, true, true, true, true, true, true] ∧
    (List.range 8).map (fun m => (arrQ L01 m).map fun e => (e.1.2.1, e.2)) =
      [[], [(a01, true)], [(b01, true)], [(a01, true)], [(b01, true)], [(a01, true)], [(b01, true)], []] ∧
    (List.range 8).map (fun m => (depQ L01 m).map fun e => (e.1.2.1, e.2)) =
      [[(b01, false), (a01, true)], [(a01, true), (b01, true)], [(b01, true), (a01, true)],
        [(a01, true), (b01, true)], [(b01, true), (a01, true)], [(a01, true), (b01, true)], [(b01, true)], []] ∧
    ((List.range 8).flatMap fun m => (depQ L01 m).map fun e => e.1.2.2).all (· = 1) := by
  decide

/-- At the paper's link `2`: `(a¹)` and `L̄oop(b, 2) = (a⁰, b¹)` agree and merge to `(a¹, b¹)`, the departure queue. -/
theorem example_merge01 :
    Agree (arrQ L01 1) (flagLast [(b01, a01, 1), (a01, b01, 1)]) ∧
      merge (arrQ L01 1) (flagLast [(b01, a01, 1), (a01, b01, 1)]) = depQ L01 1 :=
  ⟨by unfold Agree; decide, by decide⟩

/-- The capacity of `0⁷` is at least `8`: `D = {0, …, 7}`. -/
theorem cap_z0 : Cap z0 8 := by
  refine ⟨List.range 8, ⟨List.nodup_range, by simp, fun a ha => ?_, fun a ha b hb hab => ?_⟩, by simp⟩
  · simp at ha; simp; omega
  · simp at ha hb; exact dist_z0 (by omega) (by omega)

/-- The block walk of `0¹⁴`: seven open roles with `d = 1`, then a final role. -/
def walkZ0 : List Step := (List.range 8).map fun i =>
  if i < 7 then ⟨z0, [], decide (0 < i), .opn 1, [((z0, z0, 1), true)]⟩ else ⟨z0, [], true, .final, []⟩

theorem walkZ0_forced : ∀ i (hi : i + 1 < walkZ0.length),
    walkZ0[i].sigma = ((walkZ0[i].w, walkZ0[i + 1].w, 1), walkZ0[i + 1].f) :: walkZ0[i + 1].rho := by
  intro i hi
  have h8 : walkZ0.length = 8 := rfl
  have hi7 : i < 7 := by omega
  simp only [walkZ0, List.getElem_map, List.getElem_range, if_pos hi7]
  by_cases h : i + 1 < 7
  · simp [h]
  · simp [h]

theorem walkZ0_W1 : W1 walkZ0 := by unfold W1; decide

theorem arrivals_of_all {W : List Step} {z : Word} (h : ∀ s ∈ W, s.w = z) (u : Word) :
    arrivals W u = if u = z then W else [] := by
  by_cases hu : u = z
  · rw [if_pos hu, arrivals, List.filter_eq_self]; intro s hs; simp [h s hs, hu]
  · rw [if_neg hu, arrivals, List.filter_eq_nil_iff]; intro s hs; simp [h s hs, Ne.symm hu]

/-- Example 4.14(2): for every `κ` with `κ(0⁷) ≥ 8`, `walkZ0` is a block walk with entry and exit label `0⁷`, length `8`
and internal advance `7`. -/
theorem example_walk_z0 (κ : Word → ℕ) (hκ : 8 ≤ κ z0) :
    IsBlockWalk κ z0 walkZ0 ∧ walkZ0.length = 8 ∧ exitLabel walkZ0 = some z0 ∧ advance walkZ0 = 7 := by
  have hT : IsLoop z0 1 [(z0, z0, 1)] := (example_loop_z0 le_rfl (by omega)).2
  have htri : IsTriple z0 z0 1 := (loop_triples hT).1 _ (List.mem_singleton_self _)
  have hall : ∀ s ∈ walkZ0, s.w = z0 := by
    intro s hs; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs; split <;> rfl
  refine ⟨⟨rfl, fun s hs => ?_, fun i hi => ⟨1, ?_⟩, rfl, ?_⟩, rfl, rfl, by decide⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
    have hq : QueueAt z0 [] := ⟨⟨by simp, by simp⟩, by simp⟩
    split
    · refine ⟨z0_minimal, hq, ⟨⟨by simpa using htri, by simp⟩, by simp⟩, (ret_z0 1).mpr rfl, _, hT, by simp, ?_, by simp,
        fun h => by have h2 := h.2; rw [h2] at hκ; omega, rfl⟩
      simp [Agree]
    · exact ⟨z0_minimal, hq, hq, by simp, rfl⟩
  · exact walkZ0_forced i hi
  · have hfin : (walkZ0.filter fun s => s.role = .final).length = 1 := by decide
    have hopen : (walkZ0.filter fun s => s.role.isOpen).length = 7 := by decide
    have hdist : (walkZ0.map fun s => s.role.dist).sum = 7 := by decide
    refine ⟨walkZ0_W1, fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩ <;>
      rw [arrivals_of_all hall u] <;> split <;> (simp_all [walkZ0]; try omega)

/-- The search on `0¹⁴`: every initial part of `walkZ0` is a kept node; the first one is not finished (its departure
queue is not empty), so the depth bound `kept_length_le` covers unfinished nodes too. -/
theorem example_kept_z0 (κ : Word → ℕ) (hκ : 8 ≤ κ z0) :
    (∀ n, 0 < n → n ≤ 8 → Kept κ z0 (walkZ0.take n)) ∧ ¬ Recorded κ z0 (walkZ0.take 1) :=
  ⟨fun n hn h8 => walk_prefix_kept (example_walk_z0 κ hκ).1 n hn h8, fun h => absurd h.2 (by decide)⟩

end Zimin.F42.BlockWalks

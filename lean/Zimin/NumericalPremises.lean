import Zimin.Bridge
import Zimin.Data.Small

/-!
Facts about the two tables `d0`, `d1`, the cut and the mandatory arc (arc 0), with examples on the small graph of
`Zimin.Data.Small`. `phi` of the full graph and the check of all arcs are premises of `conditional_upper`;
`GraphCheck.Complete` establishes them.
-/
namespace Zimin.NumericalPremises
open Checker Certificates Bridge Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def start : Fin cut.size := ⟨7004, by decide⟩
def finish : Fin cut.size := ⟨7005, by decide⟩
def mandatoryArc : Arc := ⟨0, 0, 3502, 7, [0]⟩

theorem dimensions : cut.size = 7006 ∧ d0.potential.size = 7006 ∧
    d1.potential.size = 7006 ∧ d0.price.size = 3502 ∧ d1.price.size = 3502 := by decide

theorem scales : d0.scale = 1 ∧ d1.scale = 100000000 := by decide

theorem prices_nonnegative : (∀ i, 0 ≤ d0.price.get i) ∧ (∀ i, 0 ≤ d1.price.get i) :=
  (tables_sound tables_ok).2.2.2.2.2

/-- The potentials of START (vertex 7004) and END (vertex 7005) in the two tables. -/
theorem boundary_potentials :
    d0.potential.get 7004 = -38 ∧ d0.potential.get 7005 = 0 ∧
    d1.potential.get 7004 = -3800000000 ∧ d1.potential.get 7005 = 0 := by decide

theorem start_out : start ∉ cutSet cut := by
  change cut.get 7004 ≠ true
  decide

theorem mandatory_tail : cut.get mandatoryArc.src = true := by decide

theorem mandatory_omission : Bridge.omission d0 mandatoryArc = 25 := by decide

/-- The mandatory arc is the record at position 0 of `Small.arcs`. -/
theorem actual_record : Small.arcs.get ⟨0, by decide⟩ = mandatoryArc := rfl

abbrev smallGraph := graph (shape_of_check Small.accepted)
abbrev smallD0 := table0 (check_sound Small.accepted).1
abbrev smallD1 := table1 (check_sound Small.accepted).1

theorem small_edge_omission : smallGraph.omission smallD0 ⟨0, by decide⟩ = 25 := by
  unfold smallGraph smallD0 table0
  rw [Bridge.omission_eq]
  rw [actual_record]
  exact mandatory_omission

theorem small_cut : ∀ i, smallGraph.src i ∉ cutSet cut → smallGraph.dst i ∈ cutSet cut →
    1 < smallGraph.slack smallD0 i ∨ 100000083 < smallGraph.slack smallD1 i :=
  Bridge.checked_cut Small.accepted

/-- An example: the record at position 24 of `Small.arcs` enters the cut. -/
theorem entering_example : Enters cut (Small.arcs.get ⟨24, by decide⟩) := by decide

theorem entering_example_slack :
    1 < smallGraph.slack smallD0 ⟨24, by decide⟩ ∨
    100000083 < smallGraph.slack smallD1 ⟨24, by decide⟩ := by
  have hi := (enters_iff (shape_of_check Small.accepted) _).mp entering_example
  exact small_cut _ hi.1 hi.2

/-- An example of a valid path in the small graph: the single edge 0. -/
theorem small_walk : smallGraph.Valid (smallGraph.src ⟨0, by decide⟩)
    (smallGraph.dst ⟨0, by decide⟩) [⟨0, by decide⟩] := by
  refine ⟨Graph.Walk.cons _ (Graph.Walk.nil _), by simp, ?_⟩
  intro t
  rw [Bridge.coverage_eq _ _ (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  split <;> omega

theorem small_value : smallGraph.value [⟨0, by decide⟩] = 7 := by
  rw [Bridge.value_eq _ _ (by simp)]
  decide

/-- `phi` of the small graph of 32 arcs (not of the full graph of 139 834 arcs). -/
theorem selected_phi0 : Bridge.phi d0 Small.arcs 7004 7005 = 18069 := by decide

theorem small_graph_phi0 : smallGraph.phi smallD0 start finish = 18069 := by
  unfold smallGraph smallD0 table0
  rw [Bridge.phi_eq]
  exact selected_phi0

/-- A path from START to END in the small graph: the records at the positions 24, 0, 29 of `Small.arcs`. -/
def completePath : List (Fin Small.arcs.length) :=
  [⟨24, by decide⟩, ⟨0, by decide⟩, ⟨29, by decide⟩]

theorem completePath_valid : smallGraph.Valid start finish completePath := by
  refine ⟨?_, by decide, ?_⟩
  · exact Graph.Walk.cons ⟨24, by decide⟩ (Graph.Walk.cons ⟨0, by decide⟩
      (Graph.Walk.cons ⟨29, by decide⟩ (Graph.Walk.nil _)))
  · intro t
    rw [Bridge.coverage_eq _ _ (by decide)]
    change (if t.val ∈ ([] : List Nat) then (1 : Int) else 0) +
      ((if t.val ∈ [0] then 1 else 0) +
      ((if t.val ∈ ([] : List Nat) then 1 else 0) + 0)) ≤ 1
    simp only [List.not_mem_nil, List.mem_singleton, ite_false, zero_add, add_zero]
    split <;> omega

theorem completePath_value : smallGraph.value completePath = 54 := by
  rw [Bridge.value_eq _ _ (by decide)]
  decide

/-- The loss identity on this path of the small graph: 18069 − 54 = 18015. An example only. -/
theorem completePath_loss : Bridge.loss d0 Small.arcs completePath = 18015 := by
  have hi := smallGraph.loss_identity smallD0 completePath_valid
  rw [completePath_value, small_graph_phi0] at hi
  unfold smallD0 table0 at hi
  rw [Bridge.loss_eq _ _ _ _ _ _ _ (by decide)] at hi
  change 1 * 54 = 18069 - Bridge.loss d0 Small.arcs completePath at hi
  omega

/-- For every checked list of records that contains the mandatory arc: if `phi` of the list has the two given values,
then every valid path from START to END has weight at most 18614. For the full graph the two equalities are
`GraphCheck.Complete.phi0` and `GraphCheck.Complete.phi1`. -/
theorem conditional_upper {xs : List Arc} (checked : check d0 d1 cut xs = true)
    (j : Fin xs.length) (hj : xs.get j = mandatoryArc)
    (phi0 : Bridge.phi d0 xs 7004 7005 = 18616)
    (phi1 : Bridge.phi d1 xs 7004 7005 = 1861600000083)
    {es : List (Fin xs.length)}
    (valid : (graph (shape_of_check checked)).Valid start finish es) :
    (es.map (fun i => (xs.get i).weight)).sum ≤ 18614 := by
  apply Bridge.bound_of_checked (V := 18615) checked valid j start_out
  · change cut.get (xs.get j).src = true
    rw [hj]
    exact mandatory_tail
  · change Bridge.phi d0 xs 7004 7005 - d0.scale * 18615 ≤ 1
    rw [phi0, scales.1]
    decide
  · change Bridge.phi d1 xs 7004 7005 - d1.scale * 18615 ≤ 100000083
    rw [phi1, scales.2]
    decide
  · change Bridge.phi d0 xs 7004 7005 - d0.scale * 18615 < Bridge.omission d0 (xs.get j)
    rw [phi0, scales.1, hj, mandatory_omission]
    decide

end Zimin.NumericalPremises

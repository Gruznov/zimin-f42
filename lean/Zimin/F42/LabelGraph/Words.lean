import Zimin.F42.LabelGraph.Vertex
import Zimin.F42.LabelTables.GRange.Greatest
import Zimin.F42.LabelTables.TailRange.Greatest
import Zimin.F42.LabelTables.TripleCover.ZeroExact

/-! Canonical numbers and weights for the non-block arcs of Definition 5.1. -/

namespace Zimin.F42.LabelGraph
open Zimin.Words LabelDictionary LabelTables

/-- The resource number of a minimal label is its index in the ordered dictionary.
The value at a nonlabel supplies the total function required by `BlockWalks.Realizes`. -/
noncomputable def res (z : Word) : Fin 3502 := by
  classical
  exact if h : ∃ i : Fin 3502, labelOf i = z then h.choose else 0

theorem labelOf_res {z : Word} (h : FactorMinimal3 z) : labelOf (res z) = z := by
  classical
  have hex := (labelOf_covers z h).exists
  unfold res
  rw [dif_pos hex]
  exact hex.choose_spec

@[simp] theorem res_labelOf (i : Fin 3502) : res (labelOf i) = i :=
  labelOf_injective (labelOf_res (labelOf_minimal i))

theorem res_inj {u v : Word} (hu : FactorMinimal3 u) (hv : FactorMinimal3 v)
    (h : res u = res v) : u = v :=
  (labelOf_res hu).symm.trans ((congrArg labelOf h).trans (labelOf_res hv))

/-- The START, END, IN and OUT vertices using the canonical resource index. -/
noncomputable def vtx : BlockWalks.Vtx → Fin 7006 := vertexNumber res

theorem vtx_numbers (i : Fin 3502) :
    (vtx .start).val = 7004 ∧ (vtx .finish).val = 7005 ∧
    (vtx (.inn (labelOf i))).val = i.val ∧ (vtx (.out (labelOf i))).val = 3502 + i.val := by
  simp only [vtx, vertexNumber, res_labelOf, and_self]

theorem vtx_inj {x y : BlockWalks.Vtx} (hx : x.IsLabel) (hy : y.IsLabel) (h : vtx x = vtx y) : x = y :=
  vertexNumber_inj res (fun ha hb eq => res_inj ha hb eq) hx hy h

noncomputable def firstWeight (z : Word) : Nat := gTab (res z)
noncomputable def lastWeight (z : Word) : Nat := tTab (res z)

theorem first_greatest {z : Word} (hz : FactorMinimal3 z) : Greatest (Adv z) (firstWeight z) := by
  simpa only [labelOf_res hz, firstWeight] using g_greatest (res z)

theorem last_greatest {z : Word} (hz : FactorMinimal3 z) : Greatest (TailLen z) (lastWeight z) := by
  simpa only [labelOf_res hz, lastWeight] using tail_greatest (res z)

theorem first_bound (z : Word) (hz : FactorMinimal3 z) (B : Word) (hb : Boundary3 B)
    (hs : ShortestSuffix3 B z) : B.length - z.length + 1 ≤ firstWeight z :=
  (first_greatest hz).2 _ ⟨B, hb, hs, rfl⟩

theorem last_bound (z : Word) (hz : FactorMinimal3 z) (u : Word) (hu : Free 3 u)
    (hp : z.tail <+: u) : u.length ≤ lastWeight z :=
  (last_greatest hz).2 _ ⟨u, hu, hp, rfl⟩

theorem transition_table (a b : Fin 3502) (d : Nat) :
    BlockWalks.IsTriple (labelOf a) (labelOf b) d ↔ (a.val,b.val,d) ∈ tripList :=
  triple_iff a b d

end Zimin.F42.LabelGraph

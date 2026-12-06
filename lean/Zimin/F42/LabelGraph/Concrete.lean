import Zimin.F42.LabelGraph.Correspondence

/-!
The weighted graph `weightedGraph`: its four fields are the projections of the arc records of
`Zimin.Data.Full.arcs`. The shape certificate `concreteShape` is proved here from the rows of the arcs.
-/

namespace Zimin.F42.LabelGraph
open Zimin.Words LabelDictionary LabelTables

private theorem row_shape (r : Row) (h : AtArc r) :
    r.src < 7006 ∧ r.dst < 7006 ∧ (∀ k ∈ r.labels, k < 3502) ∧ r.labels.Nodup := by
  rcases (arc_families r).1 h with hb | ⟨a,b,d,_,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · have hs := (blockRows_shape _ hb).1
    have hd := (blockRows_shape _ hb).2.2.1
    exact ⟨by omega,by omega,blockRows_labels _ hb⟩
  · have ha := a.isLt
    have hb := b.isLt
    change 3502 + a.val < 7006 ∧ b.val < 7006 ∧ (∀ k ∈ ([] : List Nat), k < 3502) ∧ ([] : List Nat).Nodup
    exact ⟨by omega,by omega,by simp,by simp⟩
  · have hi := i.isLt
    change 7004 < 7006 ∧ i.val < 7006 ∧ (∀ k ∈ ([] : List Nat), k < 3502) ∧ ([] : List Nat).Nodup
    exact ⟨by decide,by omega,by simp,by simp⟩
  · have hi := i.isLt
    change 3502 + i.val < 7006 ∧ 7005 < 7006 ∧ (∀ k ∈ ([] : List Nat), k < 3502) ∧ ([] : List Nat).Nodup
    exact ⟨by omega,by decide,by simp,by simp⟩

private theorem at_of_mem {e : Zimin.Checker.Arc} (h : e ∈ Zimin.Data.Full.arcs) : AtArc (toRow e) := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨i,hi⟩,congrArg toRow he⟩

/-- Every endpoint and every resource of the actual export is in range. Every
arc's resource list has no duplicates, including all 55,814 block arcs. -/
theorem concreteShape : Zimin.Bridge.Shape 7006 3502 Zimin.Data.Full.arcs where
  src e h := (row_shape (toRow e) (at_of_mem h)).1
  dst e h := (row_shape (toRow e) (at_of_mem h)).2.1
  labels e h := (row_shape (toRow e) (at_of_mem h)).2.2.1
  nodup e h := (row_shape (toRow e) (at_of_mem h)).2.2.2

abbrev weightedGraph := Zimin.Bridge.graph concreteShape

/-- Any shape proof, in particular the one used by the weighted graph's upper bound,
supplies definitionally the very same graph. -/
theorem weightedGraph_proof_irrel (shape : Zimin.Bridge.Shape 7006 3502 Zimin.Data.Full.arcs) :
    weightedGraph = Zimin.Bridge.graph shape := rfl

/-- An actual positional arc with these endpoints, no resources and this weight. -/
def GraphArc (src dst : Fin 7006) (weight : Int) : Prop :=
  ∃ e : Fin Zimin.Data.Full.arcs.length,
    weightedGraph.src e = src ∧ weightedGraph.dst e = dst ∧ weightedGraph.labels e = ∅ ∧ weightedGraph.weight e = weight

private theorem stored_labels_nil (e : Fin Zimin.Data.Full.arcs.length) (h : weightedGraph.labels e = ∅) :
    (Zimin.Data.Full.arcs.get e).labels = [] := by
  cases hc : (Zimin.Data.Full.arcs.get e).labels with
  | nil => rfl
  | cons k ks =>
    have hk : k ∈ (Zimin.Data.Full.arcs.get e).labels := by
      rw [hc]
      exact List.mem_cons_self
    let u : Fin 3502 := ⟨k,concreteShape.labels _ (List.get_mem _ e) k hk⟩
    have hu : u ∈ weightedGraph.labels e := (Zimin.Bridge.mem_labels concreteShape e u).2 hk
    exfalso
    rw [h] at hu
    simpa using hu

theorem graphArc_iff_row (s t : Fin 7006) (w : Int) :
    GraphArc s t w ↔ AtArc ⟨s.val,t.val,w,[]⟩ := by
  constructor
  · rintro ⟨e,hs,ht,hl,hw⟩
    have es : (Zimin.Data.Full.arcs.get e).src = s.val := congrArg Fin.val hs
    have et : (Zimin.Data.Full.arcs.get e).dst = t.val := congrArg Fin.val ht
    have ew : (Zimin.Data.Full.arcs.get e).weight = w := hw
    have el := stored_labels_nil e hl
    exact ⟨e, by simp only [toRow, es, et, ew, el]⟩
  · rintro ⟨e,he⟩
    refine ⟨e, Fin.ext (congrArg Row.src he), Fin.ext (congrArg Row.dst he), ?_, congrArg Row.weight he⟩
    have hl : (Zimin.Data.Full.arcs.get e).labels = [] := congrArg Row.labels he
    apply Finset.ext
    intro k
    rw [Zimin.Bridge.mem_labels, hl]
    simp

theorem start_weightedGraph (i : Fin 3502) (w : Nat) :
    GraphArc (vtx .start) (vtx (.inn (labelOf i))) (w : Int) ↔ w = gTab i := by
  rw [graphArc_iff_row]
  simpa only [startRow, vtx, vertexNumber, res_labelOf] using start_at i w

theorem end_weightedGraph (i : Fin 3502) (w : Nat) :
    GraphArc (vtx (.out (labelOf i))) (vtx .finish) (w : Int) ↔ w = tTab i := by
  rw [graphArc_iff_row]
  simpa only [endRow, vtx, vertexNumber, res_labelOf] using end_at i w

theorem triple_weightedGraph (a b : Fin 3502) (d : Nat) :
    BlockWalks.IsTriple (labelOf a) (labelOf b) d ↔
      GraphArc (vtx (.out (labelOf a))) (vtx (.inn (labelOf b))) (d : Int) := by
  rw [graphArc_iff_row]
  simpa only [tripleRow, vtx, vertexNumber, res_labelOf] using triple_at a b d

theorem concrete_nonblock_graph_arc {κ : Word → Nat} (Lam : Word × Option Word × (Word → Prop) → Nat)
    {j : BlockWalks.GArc} (hj : j.IsArc κ) (hn : NonBlock j) :
    ∃ e : Fin Zimin.Data.Full.arcs.length,
      weightedGraph.src e = vtx j.src ∧ weightedGraph.dst e = vtx j.dst ∧ weightedGraph.labels e = ∅ ∧
      weightedGraph.weight e = (j.wt Lam firstWeight lastWeight : Int) :=
  nonblock_graph_arc concreteShape Lam hj hn

end Zimin.F42.LabelGraph

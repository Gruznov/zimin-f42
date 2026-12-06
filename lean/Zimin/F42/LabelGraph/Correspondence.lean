import Zimin.F42.LabelGraph.Numeric
import Zimin.F42.LabelGraph.Words
import Zimin.Bridge

/-!
The three non-block families of the weighted graph, in the `LabelDictionary.labelOf` numbering. The block rows are
the fourth family, here with their numerical shape only. Their relation to the block walks is proved in
`BlockCatalogue`, in one direction: every block walk has a block row with its key and a weight at least its advance
(`BlockCatalogue.catalogue_covers`). The upper bound needs only this direction.
-/

namespace Zimin.F42.LabelGraph
open Zimin.Words LabelDictionary LabelTables

/-- A row occurs at an actual position in the immutable arc list of the weighted graph.
The exported arc identifier is metadata; Lean paths in the weighted graph use these positions. -/
def AtArc (r : Row) : Prop :=
  ∃ i : Fin Zimin.Data.Full.arcs.length, toRow (Zimin.Data.Full.arcs.get i) = r

private theorem atArc_iff_mem {r : Row} :
    AtArc r ↔ r ∈ Zimin.Data.Full.arcs.map toRow := by
  constructor
  · rintro ⟨i, hi⟩
    exact List.mem_map.mpr ⟨_, List.get_mem _ i, hi⟩
  · intro hr
    obtain ⟨e,he,her⟩ := List.mem_map.mp hr
    obtain ⟨i,hl,hi⟩ := List.mem_iff_getElem.mp he
    exact ⟨⟨i,hl⟩, (congrArg toRow hi).trans her⟩

private theorem triple_rows_iff_word {r : Row} :
    r ∈ tripList.map tripleRow ↔ ∃ (a b : Fin 3502) (d : Nat),
      BlockWalks.IsTriple (labelOf a) (labelOf b) d ∧ r = tripleRow (a.val,b.val,d) := by
  constructor
  · intro hr
    obtain ⟨⟨a,b,d⟩,hab,he⟩ := List.mem_map.mp hr
    obtain ⟨ha,hb⟩ := trip_bounds (a,b,d) hab
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,d,(transition_table ⟨a,ha⟩ ⟨b,hb⟩ d).2 hab,he.symm⟩
  · rintro ⟨a,b,d,h,rfl⟩
    exact List.mem_map.mpr ⟨_,(transition_table a b d).1 h,rfl⟩

private theorem start_rows_iff_word {r : Row} :
    r ∈ (List.range 3502).map (fun t => startRow t (gList.getD t 0)) ↔
    ∃ i : Fin 3502, r = startRow i.val (firstWeight (labelOf i)) := by
  constructor
  · intro hr
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hr
    refine ⟨⟨i,List.mem_range.mp hi⟩,?_⟩
    simpa only [firstWeight, res_labelOf, gTab] using he.symm
  · rintro ⟨i,rfl⟩
    exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt, by simp only [firstWeight, res_labelOf, gTab]⟩

private theorem end_rows_iff_word {r : Row} :
    r ∈ (List.range 3502).map (fun t => endRow t (tList.getD t 0)) ↔
    ∃ i : Fin 3502, r = endRow i.val (lastWeight (labelOf i)) := by
  constructor
  · intro hr
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hr
    refine ⟨⟨i,List.mem_range.mp hi⟩,?_⟩
    simpa only [lastWeight, res_labelOf, tTab] using he.symm
  · rintro ⟨i,rfl⟩
    exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt, by simp only [lastWeight, res_labelOf, tTab]⟩

/-- The four families exhaust the graph; the right side describes each numerical
row with its endpoints, weight and full resource list. -/
theorem arc_families (r : Row) :
    AtArc r ↔ r ∈ blockRows ∨
      (∃ (a b : Fin 3502) (d : Nat), BlockWalks.IsTriple (labelOf a) (labelOf b) d ∧
        r = tripleRow (a.val,b.val,d)) ∨
      (∃ i : Fin 3502, r = startRow i.val (firstWeight (labelOf i))) ∨
      (∃ i : Fin 3502, r = endRow i.val (lastWeight (labelOf i))) := by
  rw [atArc_iff_mem, numeric_rows]
  simp only [List.mem_append, or_assoc, triple_rows_iff_word, start_rows_iff_word, end_rows_iff_word]

theorem start_family (r : Row) (h : r.src = 7004) :
    AtArc r ↔ ∃ i : Fin 3502, r = startRow i.val (firstWeight (labelOf i)) := by
  constructor
  · intro hr
    rcases (arc_families r).1 hr with hb | ⟨a,b,d,_,rfl⟩ | hs | ⟨i,rfl⟩
    · have := (blockRows_shape _ hb).1
      omega
    · change 3502 + a.val = 7004 at h
      have := a.isLt
      omega
    · exact hs
    · change 3502 + i.val = 7004 at h
      have := i.isLt
      omega
  · exact fun hs => (arc_families _).2 (Or.inr (Or.inr (Or.inl hs)))

theorem end_family (r : Row) (h : r.dst = 7005) :
    AtArc r ↔ ∃ i : Fin 3502, r = endRow i.val (lastWeight (labelOf i)) := by
  constructor
  · intro hr
    rcases (arc_families r).1 hr with hb | ⟨a,b,d,_,rfl⟩ | ⟨i,rfl⟩ | he
    · have := (blockRows_shape _ hb).2.2.1
      omega
    · change b.val = 7005 at h
      have := b.isLt
      omega
    · change i.val = 7005 at h
      have := i.isLt
      omega
    · exact he
  · exact fun he => (arc_families _).2 (Or.inr (Or.inr (Or.inr he)))

/-- For this particular dictionary index the only starting weight is its table value. -/
theorem start_at (i : Fin 3502) (w : Nat) : AtArc (startRow i.val w) ↔ w = gTab i := by
  constructor
  · intro h
    obtain ⟨j,he⟩ := (start_family _ rfl).1 h
    have hij : i = j := Fin.ext (congrArg Row.dst he)
    subst j
    have hw : (w : Int) = (firstWeight (labelOf i) : Int) := congrArg Row.weight he
    have hw' : w = firstWeight (labelOf i) := Int.ofNat.inj hw
    simpa only [firstWeight, res_labelOf] using hw'
  · rintro rfl
    exact (start_family _ rfl).2 ⟨i, by simp only [firstWeight, res_labelOf]⟩

/-- For this particular dictionary index the only ending weight is its table value. -/
theorem end_at (i : Fin 3502) (w : Nat) : AtArc (endRow i.val w) ↔ w = tTab i := by
  constructor
  · intro h
    obtain ⟨j,he⟩ := (end_family _ rfl).1 h
    have hij : i = j := by
      apply Fin.ext
      have hv := congrArg Row.src he
      change 3502 + i.val = 3502 + j.val at hv
      omega
    subst j
    have hw : (w : Int) = (lastWeight (labelOf i) : Int) := congrArg Row.weight he
    have hw' : w = lastWeight (labelOf i) := Int.ofNat.inj hw
    simpa only [lastWeight, res_labelOf] using hw'
  · rintro rfl
    exact (end_family _ rfl).2 ⟨i, by simp only [lastWeight, res_labelOf]⟩

theorem triple_family (r : Row) (hs : 3502 ≤ r.src) (hu : r.src < 7004) (hd : r.dst < 3502) :
    AtArc r ↔ ∃ (a b : Fin 3502) (d : Nat), BlockWalks.IsTriple (labelOf a) (labelOf b) d ∧
      r = tripleRow (a.val,b.val,d) := by
  constructor
  · intro hr
    rcases (arc_families r).1 hr with hb | ht | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · have := (blockRows_shape _ hb).1
      omega
    · exact ht
    · change 7004 < 7004 at hu
      omega
    · change 7005 < 3502 at hd
      omega
  · exact fun ht => (arc_families _).2 (Or.inr (Or.inl ht))

theorem triple_at (a b : Fin 3502) (d : Nat) :
    BlockWalks.IsTriple (labelOf a) (labelOf b) d ↔ AtArc (tripleRow (a.val,b.val,d)) := by
  constructor
  · intro ht
    exact (arc_families _).2 (Or.inr (Or.inl ⟨a,b,d,ht,rfl⟩))
  · intro hr
    have hs : 3502 ≤ (tripleRow (a.val,b.val,d)).src := by change 3502 ≤ 3502 + a.val; omega
    have hu : (tripleRow (a.val,b.val,d)).src < 7004 := by
      change 3502 + a.val < 7004
      have := a.isLt
      omega
    obtain ⟨x,y,k,ht,e⟩ := (triple_family _ hs hu b.isLt).1 hr
    have ha : a = x := by
      apply Fin.ext
      have eq := congrArg Row.src e
      change 3502 + a.val = 3502 + x.val at eq
      omega
    have hb : b = y := Fin.ext (congrArg Row.dst e)
    have hk : d = k := by
      have he := congrArg Row.weight e
      change (d : Int) = (k : Int) at he
      exact Int.ofNat.inj he
    simpa only [ha,hb,hk] using ht

/-- The sizes of the four families. That every block walk has a block row with its key and a weight at least its
advance is `BlockCatalogue.catalogue_covers`. -/
theorem family_cardinalities :
    blockRows.length = 55814 ∧ (tripList.map tripleRow).length = 77016 ∧
    ((List.range 3502).map (fun t => startRow t (gList.getD t 0))).length = 3502 ∧
    ((List.range 3502).map (fun t => endRow t (tList.getD t 0))).length = 3502 := by
  simp only [blockRows_length, List.length_map, tripList_length, List.length_range, and_self]

def NonBlock : BlockWalks.GArc → Prop
  | .block _ _ _ => False
  | _ => True

/-- The positional row needed by the three non-block cases of `BlockWalks.Realizes`. -/
noncomputable def wordRow (Lam : Word × Option Word × (Word → Prop) → Nat) (j : BlockWalks.GArc) : Row :=
  ⟨(vtx j.src).val, (vtx j.dst).val, (j.wt Lam firstWeight lastWeight : Int), []⟩

theorem nonblock_at {κ : Word → Nat} (Lam : Word × Option Word × (Word → Prop) → Nat)
    {j : BlockWalks.GArc} (hj : j.IsArc κ) (hn : NonBlock j) : AtArc (wordRow Lam j) := by
  cases j with
  | block a b S => exact False.elim hn
  | first z =>
    obtain ⟨i, rfl, _⟩ := labelOf_covers z hj
    exact (arc_families _).2 (Or.inr (Or.inr (Or.inl ⟨i,by simp only [wordRow, BlockWalks.GArc.src, BlockWalks.GArc.dst,
        BlockWalks.GArc.wt, vtx, vertexNumber, res_labelOf, startRow]⟩)))
  | last z =>
    obtain ⟨i, rfl, _⟩ := labelOf_covers z hj
    exact (arc_families _).2 (Or.inr (Or.inr (Or.inr ⟨i,by simp only [wordRow, BlockWalks.GArc.src, BlockWalks.GArc.dst,
        BlockWalks.GArc.wt, vtx, vertexNumber, res_labelOf, endRow]⟩)))
  | triple y z d =>
    obtain ⟨a,b,rfl,rfl⟩ := triple_labels y z d hj
    simpa only [wordRow, BlockWalks.GArc.src, BlockWalks.GArc.dst, BlockWalks.GArc.wt, vtx, vertexNumber, res_labelOf,
      tripleRow] using (triple_at a b d).1 hj

/-- The three families supply the four numerical-arc fields of the transfer.
The shape proof fixes only the dependent types of the vertices and resources. -/
theorem nonblock_graph_arc (shape : Zimin.Bridge.Shape 7006 3502 Zimin.Data.Full.arcs)
    {κ : Word → Nat} (Lam : Word × Option Word × (Word → Prop) → Nat)
    {j : BlockWalks.GArc} (hj : j.IsArc κ) (hn : NonBlock j) :
    ∃ e : Fin Zimin.Data.Full.arcs.length,
      (Zimin.Bridge.graph shape).src e = vtx j.src ∧
      (Zimin.Bridge.graph shape).dst e = vtx j.dst ∧
      (Zimin.Bridge.graph shape).labels e = ∅ ∧
      (Zimin.Bridge.graph shape).weight e = (j.wt Lam firstWeight lastWeight : Int) := by
  obtain ⟨i,hi⟩ := nonblock_at Lam hj hn
  refine ⟨i, Fin.ext (congrArg Row.src hi), Fin.ext (congrArg Row.dst hi), ?_, congrArg Row.weight hi⟩
  have hlabels : (Zimin.Data.Full.arcs.get i).labels = [] := congrArg Row.labels hi
  apply Finset.ext
  intro t
  rw [Zimin.Bridge.mem_labels, hlabels]
  simp

end Zimin.F42.LabelGraph

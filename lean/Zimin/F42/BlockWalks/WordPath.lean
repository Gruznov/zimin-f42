import Zimin.F42.BlockWalks.Embedding

/-!
# From words to weighted paths (paper, Corollary 4.18, Definition 5.1, Proposition 5.2, Corollary 5.3)

**The block graph (Definition 5.1).** The vertices are `in(z)`, `out(z)` for labels `z` and `START`, `END` (`Vtx`). An
arc (`GArc`) is a block arc `in(a) → out(b)` with label set `S` for a key `(a, b, S)` of a block walk, a triple arc
`out(y) → in(z)` for a transition triple `(y, z, λ)`, a start arc `START → in(z)` or an end arc `out(y) → END` for a
label; arcs are distinct by their data, so arcs with the same endpoints are distinct arcs. `GArc.IsArc κ` says which
data give arcs of `G`: the keys `𝒦` (Definition 4.17, `Keys κ`), the triples `𝒯` (`IsTriple`) and the labels
`𝒵` (`FactorMinimal3`). A valid path (`ValidPath`) is a path from `START` to `END` of arcs of `G` that visits no vertex
twice and whose block arcs have pairwise disjoint label sets.

**Weights.** As for the capacity `κ`, the weights enter as upper bounds: `Lam` for `Λ^max`, `g` and `tl`
for `g` and `tail`. The theorems assume only that `Lam` bounds the internal advance of every block walk with the key,
and that `g`, `tl` bound the values of Definition 3.10 (`|B| - |z| + 1` of the boundary words `B` with label `z`, the
lengths of the `Z₃`-free words with prefix `z♭`). The paper's `Λ^max`, `g` and `tail` are the least such bounds.

**The path of a word (Proposition 5.2).** With the cut points `0 = c₀ < c₁ < ⋯ < c_K = r` (`cuts L`), `P(W)` is the
start arc of `z₁`, the block arcs of the blocks and the triple arcs `τ_{c_{i-1}+1}` between them, and the end arc of
`z_r` (`pathOf`). Positions are zero-based as in `BlockWalks`: the block `{c+1, …, c'}` is the positions `c, …, c' - 1`,
its block arc is `blockArc L c c'` (the key of `blockWalk L c c'`), and the triple arc entering the block that starts at
position `c` is `joinArc L c`, the triple `τ` of position `c`.
-/

namespace Zimin.F42.BlockWalks
open Words

/-! ## Corollary 4.18 and Definition 5.1 -/

/-- The keys `𝒦` of the block walks (Definition 4.17), for the automaton with bound `κ`. -/
def Keys (κ : Word → ℕ) (k : Word × Option Word × (Word → Prop)) : Prop := ∃ x ω, IsBlockWalk κ x ω ∧ key x ω = k

/-- The vertices of the block graph. -/
inductive Vtx where
  | start
  | finish
  | inn (z : Word)
  | out (z : Word)
deriving DecidableEq

/-- The arcs of the block graph, by their data. -/
inductive GArc where
  | block (a b : Word) (S : Word → Prop)
  | triple (y z : Word) (lam : ℕ)
  | first (z : Word)
  | last (y : Word)

namespace GArc

def src : GArc → Vtx
  | block a _ _ => .inn a
  | triple y _ _ => .out y
  | first _ => .start
  | last y => .out y

def dst : GArc → Vtx
  | block _ b _ => .out b
  | triple _ z _ => .inn z
  | first z => .inn z
  | last _ => .finish

/-- The label set: `S` for a block arc, empty for the other arcs. -/
def labels : GArc → Word → Prop
  | block _ _ S => S
  | triple _ _ _ => fun _ => False
  | first _ => fun _ => False
  | last _ => fun _ => False

/-- The weight: `Λ^max(a, b, S)`, `λ`, `g(z)`, `tail(y)` (here the bounds `Lam`, `g`, `tl`). -/
def wt (Lam : Word × Option Word × (Word → Prop) → ℕ) (g tl : Word → ℕ) : GArc → ℕ
  | block a b S => Lam (a, some b, S)
  | triple _ _ lam => lam
  | first z => g z
  | last y => tl y

/-- The arcs of `G`: one block arc for each key of `𝒦`, one triple arc for each triple of `𝒯`, one start and one end
arc for each label. -/
def IsArc (κ : Word → ℕ) : GArc → Prop
  | block a b S => Keys κ (a, some b, S)
  | triple y z lam => IsTriple y z lam
  | first z => FactorMinimal3 z
  | last y => FactorMinimal3 y

end GArc

/-- `P` is a directed path from `u` to `v`. -/
def IsPathFrom : Vtx → List GArc → Vtx → Prop
  | u, [], v => u = v
  | u, j :: P, v => j.src = u ∧ IsPathFrom j.dst P v

/-- The vertices visited by a path from `u`, in order. -/
def visits (u : Vtx) (P : List GArc) : List Vtx := u :: P.map GArc.dst

/-- Definition 5.1: a valid path — a path from `START` to `END` of arcs of `G` that visits no vertex twice and whose
block arcs have pairwise disjoint label sets (the other arcs have empty label sets). -/
def ValidPath (κ : Word → ℕ) (P : List GArc) : Prop :=
  (∀ j ∈ P, j.IsArc κ) ∧ IsPathFrom .start P .finish ∧ (visits .start P).Nodup ∧
    P.Pairwise fun j j' => ∀ u, j.labels u → ¬ j'.labels u

/-- The value `val(P)`, the sum of the weights of the arcs. -/
def value (Lam : Word × Option Word × (Word → Prop) → ℕ) (g tl : Word → ℕ) (P : List GArc) : ℕ :=
  (P.map (GArc.wt Lam g tl)).sum

/-! ## The path of a word -/

/-- The block arc of the block of positions `c, …, c' - 1`: the key of its walk (`block_embedding`). -/
def blockArc (L : List Link) (c c' : ℕ) : GArc := .block (lab L c) (lab L (c' - 1)) (labelSet (blockWalk L c c'))

/-- The triple arc entering the block that starts at position `c`: `τ` of position `c` (`tau_lab`). -/
def joinArc (L : List Link) (c : ℕ) : GArc := .triple (lab L (c - 1)) (lab L c) (advAt L c)

/-- The block and triple arcs along consecutive cut points `c, c', c'', …`. -/
def chain (L : List Link) : ℕ → List ℕ → List GArc
  | _, [] => []
  | c, [c'] => [blockArc L c c']
  | c, c' :: c'' :: cs => blockArc L c c' :: joinArc L c' :: chain L c' (c'' :: cs)

/-- `P(W)`: the start arc of `z₁`, the block arcs and the triple arcs along the cut points, the end arc of `z_r`. -/
def pathOf (L : List Link) : List GArc :=
  .first (lab L 0) :: (chain L 0 (cuts L).tail ++ [.last (lab L (L.length - 1))])

/-! ## Corollary 4.18 -/

/-- Corollary 4.18 (completeness of the catalogue): the key of a block of a `Z₄`-free word is in `𝒦`, and its internal
advance is at most `Lam` of the key, for every `Lam` that bounds the internal advances of the block walks with that key
(in particular `Λ^max`). -/
theorem catalogue_complete {W : Word} {L : List Link} (h : IsScan W L) (hW : Free 4 W) {κ : Word → ℕ}
    (hκ : ∀ z, FactorMinimal3 z → ∀ D, CapSet z D → D.length ≤ κ z) {Lam : Word × Option Word × (Word → Prop) → ℕ}
    (hLam : ∀ x ω, IsBlockWalk κ x ω → advance ω ≤ Lam (key x ω)) {c c' : ℕ} (hc : IsCut L c) (hc' : IsCut L c')
    (hcc' : c < c') (hno : ∀ m, c < m → m < c' → ¬ IsCut L m) :
    Keys κ (lab L c, some (lab L (c' - 1)), labelSet (blockWalk L c c')) ∧
      ((List.range' (c + 1) (c' - c - 1)).map (advAt L)).sum ≤
        Lam (lab L c, some (lab L (c' - 1)), labelSet (blockWalk L c c')) := by
  obtain ⟨hw, hexit, -, hadv⟩ := block_embedding h hW hκ hc hc' hcc' hno
  have hkey : key (lab L c) (blockWalk L c c') = (lab L c, some (lab L (c' - 1)), labelSet (blockWalk L c c')) := by
    rw [key, hexit]
  refine ⟨⟨_, _, hw, hkey⟩, ?_⟩
  rw [← hadv, ← hkey]; exact hLam _ _ hw

/-! ## Cut points -/

theorem cuts_cons (L : List Link) : cuts L = 0 :: (cuts L).tail := by
  have : cuts L = 0 :: ((List.range L.length).map Nat.succ).filter fun m => decide (J L m = m) := by
    rw [cuts, List.range_succ_eq_map, List.filter_cons_of_pos (by simpa using (isCut_zero L).2)]
  rw [this]; rfl

/-- In an increasing list, nothing lies strictly between two adjacent elements. -/
theorem adjacent_no_between {l pre : List ℕ} {a b : ℕ} {rest : List ℕ} (hl : l.Pairwise (· < ·))
    (he : pre ++ a :: b :: rest = l) : ∀ m ∈ l, ¬ (a < m ∧ m < b) := by
  subst he
  intro m hm hab
  rw [List.pairwise_append] at hl
  rcases List.mem_append.mp hm with hm | hm
  · have := hl.2.2 m hm a (List.mem_cons_self ..); omega
  rcases List.mem_cons.mp hm with rfl | hm
  · omega
  rcases List.mem_cons.mp hm with rfl | hm
  · omega
  · have := List.rel_of_pairwise_cons (List.Pairwise.of_cons hl.2.1) hm; omega

/-- Adjacent elements of a suffix of the cut points are consecutive cut points. -/
theorem consec_of_suffix {L : List Link} {c c' : ℕ} {cs : List ℕ} (hs : c :: c' :: cs <:+ cuts L) :
    IsCut L c ∧ IsCut L c' ∧ c < c' ∧ ∀ m, c < m → m < c' → ¬ IsCut L m := by
  obtain ⟨pre, hpre⟩ := hs
  have hmem : ∀ x ∈ c :: c' :: cs, x ∈ cuts L := fun x hx => by rw [← hpre]; exact List.mem_append_right _ hx
  have hsort := cuts_sorted L
  have hlt : c < c' := by
    have := (List.pairwise_append.mp (hpre ▸ hsort)).2.1
    exact List.rel_of_pairwise_cons this (List.mem_cons_self ..)
  refine ⟨mem_cuts.mp (hmem c (List.mem_cons_self ..)), mem_cuts.mp (hmem c' (by simp)), hlt, fun m h1 h2 hm => ?_⟩
  exact adjacent_no_between hsort hpre m (mem_cuts.mpr hm) ⟨h1, h2⟩

/-- The last element of a suffix of the cut points is `r`. -/
theorem last_of_suffix {L : List Link} {c : ℕ} (hs : [c] <:+ cuts L) : c = L.length := by
  obtain ⟨pre, hpre⟩ := hs
  have hr : L.length ∈ cuts L := mem_cuts.mpr (isCut_length L)
  have hc : IsCut L c := mem_cuts.mp (by rw [← hpre]; simp)
  rw [← hpre] at hr
  rcases List.mem_append.mp hr with hr | hr
  · have := (List.pairwise_append.mp (hpre ▸ cuts_sorted L)).2.2 _ hr c (List.mem_singleton_self _)
    have := hc.1; omega
  · exact (List.mem_singleton.mp hr).symm

theorem suffix_tail {L : List Link} {c c' : ℕ} {cs : List ℕ} (hs : c :: c' :: cs <:+ cuts L) : c' :: cs <:+ cuts L :=
  (List.suffix_cons c _).trans hs

/-- Labels at positions on both sides of a cut point differ (Lemma 4.8(b)). -/
theorem lab_ne_of_cut {L : List Link} {a b m : ℕ} (ham : a < m) (hmb : m ≤ b) (hb : b < L.length) (hm : IsCut L m) :
    lab L a ≠ lab L b := by
  intro he
  rw [lab_eq (by omega), lab_eq hb] at he
  have := same_label_no_cut (by omega) hb he m hm
  omega

/-! ## The arcs of `P(W)` -/

theorem blockArc_isArc {W : Word} {L : List Link} (h : IsScan W L) (hW : Free 4 W) {κ : Word → ℕ}
    (hκ : ∀ z, FactorMinimal3 z → ∀ D, CapSet z D → D.length ≤ κ z) {c c' : ℕ} (hc : IsCut L c) (hc' : IsCut L c')
    (hcc' : c < c') (hno : ∀ m, c < m → m < c' → ¬ IsCut L m) : (blockArc L c c').IsArc κ := by
  obtain ⟨hw, hexit, -, -⟩ := block_embedding h hW hκ hc hc' hcc' hno
  exact ⟨_, _, hw, by rw [key, hexit]⟩

/-- Lemma 3.13: the triple arc at a position `c`, `0 < c < r`, is an arc of `G`. -/
theorem joinArc_isArc {W : Word} {L : List Link} (h : IsScan W L) {κ : Word → ℕ} {c : ℕ} (h0 : 0 < c)
    (hc : c < L.length) : (joinArc L c).IsArc κ := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  have ht := scan_triples h d hc
  show IsTriple (lab L (d + 1 - 1)) (lab L (d + 1)) (advAt L (d + 1))
  rw [show d + 1 - 1 = d by omega, lab_eq (by omega), lab_eq hc, advAt_eq hc]
  exact ht

theorem blockArc_labels {L : List Link} {c c' : ℕ} {u : Word} (hu : (blockArc L c c').labels u) :
    ∃ m, c ≤ m ∧ m < c' ∧ lab L m = u := by
  obtain ⟨s, hs, rfl⟩ := hu
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hs
  rw [List.mem_range'_1] at hm
  exact ⟨m, hm.1, by omega, rfl⟩

theorem chain_arcs {W : Word} {L : List Link} (h : IsScan W L) (hW : Free 4 W) {κ : Word → ℕ}
    (hκ : ∀ z, FactorMinimal3 z → ∀ D, CapSet z D → D.length ≤ κ z) :
    ∀ cs c, c :: cs <:+ cuts L → ∀ j ∈ chain L c cs, j.IsArc κ := by
  intro cs
  induction cs with
  | nil => intro c _ j hj; simp [chain] at hj
  | cons c' t ih =>
    intro c hs j hj
    obtain ⟨hc, hc', hcc', hno⟩ := consec_of_suffix hs
    cases t with
    | nil =>
      simp only [chain, List.mem_singleton] at hj; subst hj
      exact blockArc_isArc h hW hκ hc hc' hcc' hno
    | cons c'' t' =>
      have hc'' := (consec_of_suffix (suffix_tail hs)).2.1
      have := (consec_of_suffix (suffix_tail hs)).2.2.1
      simp only [chain, List.mem_cons] at hj
      rcases hj with rfl | rfl | hj
      · exact blockArc_isArc h hW hκ hc hc' hcc' hno
      · exact joinArc_isArc h (by omega) (by have := hc''.1; omega)
      · exact ih c' (suffix_tail hs) j hj

theorem chain_path {L : List Link} : ∀ cs c, c :: cs <:+ cuts L → cs ≠ [] →
    IsPathFrom (.inn (lab L c)) (chain L c cs) (.out (lab L (L.length - 1))) := by
  intro cs
  induction cs with
  | nil => intro c _ hne; exact absurd rfl hne
  | cons c' t ih =>
    intro c hs _
    cases t with
    | nil =>
      have := last_of_suffix ((List.suffix_cons c _).trans hs)
      exact ⟨rfl, by rw [this]; rfl⟩
    | cons c'' t' => exact ⟨rfl, rfl, ih c' (suffix_tail hs) (List.cons_ne_nil _ _)⟩

theorem chain_dst {L : List Link} : ∀ cs c, c :: cs <:+ cuts L → ∀ x ∈ (chain L c cs).map GArc.dst,
    (∃ d, c < d ∧ d < L.length ∧ IsCut L d ∧ x = .inn (lab L d)) ∨ (∃ d, c < d ∧ IsCut L d ∧ x = .out (lab L (d - 1))) := by
  intro cs
  induction cs with
  | nil => intro c _ x hx; simp [chain] at hx
  | cons c' t ih =>
    intro c hs x hx
    obtain ⟨-, hc', hcc', -⟩ := consec_of_suffix hs
    cases t with
    | nil =>
      simp only [chain, List.map_cons, List.map_nil, List.mem_singleton] at hx
      exact Or.inr ⟨c', hcc', hc', hx⟩
    | cons c'' t' =>
      have hc'' := (consec_of_suffix (suffix_tail hs)).2.1
      have := (consec_of_suffix (suffix_tail hs)).2.2.1
      simp only [chain, List.map_cons, List.mem_cons] at hx
      rcases hx with hx | hx | hx
      · exact Or.inr ⟨c', hcc', hc', hx⟩
      · exact Or.inl ⟨c', hcc', by have := hc''.1; omega, hc', hx⟩
      · rcases ih c' (suffix_tail hs) x hx with ⟨d, h1, h2, h3, h4⟩ | ⟨d, h1, h2, h3⟩
        · exact Or.inl ⟨d, by omega, h2, h3, h4⟩
        · exact Or.inr ⟨d, by omega, h2, h3⟩

theorem chain_nodup {L : List Link} : ∀ cs c, c :: cs <:+ cuts L → (visits (.inn (lab L c)) (chain L c cs)).Nodup := by
  intro cs
  induction cs with
  | nil => intro c _; simp [visits, chain]
  | cons c' t ih =>
    intro c hs
    obtain ⟨-, hc', hcc', -⟩ := consec_of_suffix hs
    cases t with
    | nil => simp [visits, chain, blockArc, GArc.dst]
    | cons c'' t' =>
      have hc'' := (consec_of_suffix (suffix_tail hs)).2.1
      have := (consec_of_suffix (suffix_tail hs)).2.2.1
      have hlen : c' < L.length := by have := hc''.1; omega
      have hrest := ih c' (suffix_tail hs)
      have hdst := chain_dst (c'' :: t') c' (suffix_tail hs)
      simp only [visits, chain, List.map_cons] at hrest ⊢
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, hrest⟩
      · intro hx
        rcases List.mem_cons.mp hx with hx | hx
        · cases hx
        rcases List.mem_cons.mp hx with hx | hx
        · exact lab_ne_of_cut hcc' le_rfl hlen hc' (Vtx.inn.inj hx)
        rcases hdst _ hx with ⟨d, h1, h2, h3, h4⟩ | ⟨d, -, -, h4⟩
        · exact lab_ne_of_cut (by omega) le_rfl h2 h3 (Vtx.inn.inj h4)
        · cases h4
      · intro hx
        rcases List.mem_cons.mp hx with hx | hx
        · cases hx
        rcases hdst _ hx with ⟨d, -, -, -, h4⟩ | ⟨d, h1, h2, h4⟩
        · cases h4
        · exact lab_ne_of_cut (by omega) (by omega) (by have := h2.1; omega) hc' (Vtx.out.inj h4)

theorem chain_labels {L : List Link} : ∀ cs c, c :: cs <:+ cuts L → ∀ j ∈ chain L c cs, ∀ u, j.labels u →
    ∃ m, c ≤ m ∧ m < L.length ∧ lab L m = u := by
  intro cs
  induction cs with
  | nil => intro c _ j hj; simp [chain] at hj
  | cons c' t ih =>
    intro c hs j hj u hu
    obtain ⟨-, hc', hcc', -⟩ := consec_of_suffix hs
    have hblock : (blockArc L c c').labels u → ∃ m, c ≤ m ∧ m < L.length ∧ lab L m = u := fun hb => by
      obtain ⟨m, h1, h2, h3⟩ := blockArc_labels hb; exact ⟨m, h1, by have := hc'.1; omega, h3⟩
    cases t with
    | nil => simp only [chain, List.mem_singleton] at hj; subst hj; exact hblock hu
    | cons c'' t' =>
      simp only [chain, List.mem_cons] at hj
      rcases hj with rfl | rfl | hj
      · exact hblock hu
      · exact hu.elim
      · obtain ⟨m, h1, h2, h3⟩ := ih c' (suffix_tail hs) j hj u hu; exact ⟨m, by omega, h2, h3⟩

theorem chain_disjoint {L : List Link} : ∀ cs c, c :: cs <:+ cuts L →
    (chain L c cs).Pairwise fun j j' => ∀ u, j.labels u → ¬ j'.labels u := by
  intro cs
  induction cs with
  | nil => intro c _; simp [chain]
  | cons c' t ih =>
    intro c hs
    obtain ⟨-, hc', hcc', -⟩ := consec_of_suffix hs
    cases t with
    | nil => simp [chain]
    | cons c'' t' =>
      simp only [chain]
      refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ _ u hu => hu.elim) (ih c' (suffix_tail hs)))
      intro j' hj' u hu hu'
      obtain ⟨m, -, hm, rfl⟩ := blockArc_labels hu
      rcases List.mem_cons.mp hj' with rfl | hj'
      · exact hu'
      obtain ⟨m', h1, h2, h3⟩ := chain_labels _ c' (suffix_tail hs) j' hj' _ hu'
      exact lab_ne_of_cut hm h1 h2 hc' h3.symm

theorem range'_split {c c' r : ℕ} (h1 : c < c') (h2 : c' < r) :
    List.range' (c + 1) (r - c - 1) = List.range' (c + 1) (c' - c - 1) ++ c' :: List.range' (c' + 1) (r - c' - 1) := by
  rw [show r - c - 1 = (c' - c - 1) + (r - c') by omega, ← List.range'_append_1,
    show c + 1 + (c' - c - 1) = c' by omega, show r - c' = (r - c' - 1) + 1 by omega, List.range'_succ, Nat.add_sub_cancel]

theorem chain_value {W : Word} {L : List Link} (h : IsScan W L) (hW : Free 4 W) {κ : Word → ℕ}
    (hκ : ∀ z, FactorMinimal3 z → ∀ D, CapSet z D → D.length ≤ κ z) {Lam : Word × Option Word × (Word → Prop) → ℕ}
    (hLam : ∀ x ω, IsBlockWalk κ x ω → advance ω ≤ Lam (key x ω)) (g tl : Word → ℕ) :
    ∀ cs c, c :: cs <:+ cuts L → cs ≠ [] →
      ((List.range' (c + 1) (L.length - c - 1)).map (advAt L)).sum ≤ value Lam g tl (chain L c cs) := by
  intro cs
  induction cs with
  | nil => intro c _ hne; exact absurd rfl hne
  | cons c' t ih =>
    intro c hs _
    obtain ⟨hc, hc', hcc', hno⟩ := consec_of_suffix hs
    have hblock := (catalogue_complete h hW hκ hLam hc hc' hcc' hno).2
    cases t with
    | nil =>
      have := last_of_suffix ((List.suffix_cons c _).trans hs)
      subst this
      simpa [value, chain, blockArc, GArc.wt] using hblock
    | cons c'' t' =>
      have hc'' := (consec_of_suffix (suffix_tail hs)).2.1
      have := (consec_of_suffix (suffix_tail hs)).2.2.1
      have hrest := ih c' (suffix_tail hs) (List.cons_ne_nil _ _)
      have hval : value Lam g tl (chain L c (c' :: c'' :: t')) =
          Lam (lab L c, some (lab L (c' - 1)), labelSet (blockWalk L c c')) + (advAt L c' +
            value Lam g tl (chain L c' (c'' :: t'))) := by
        simp only [value, chain, List.map_cons, List.sum_cons, blockArc, joinArc, GArc.wt]
      rw [hval, range'_split hcc' (by have := hc''.1; omega), List.map_append, sum_append_nat, List.map_cons,
        List.sum_cons]
      omega

/-! ## The arcs of `P(W)` are those of the paper -/

theorem chain_mem_blocks {L : List Link} : ∀ cs c, ∀ B ∈ intervals (c :: cs),
    ∃ d d', B = List.range' d (d' - d) ∧ blockArc L d d' ∈ chain L c cs := by
  intro cs
  induction cs with
  | nil => intro c B hB; simp [intervals] at hB
  | cons c' t ih =>
    intro c B hB
    rw [intervals, List.mem_cons] at hB
    rcases hB with rfl | hB
    · refine ⟨c, c', rfl, ?_⟩
      cases t <;> simp [chain]
    · obtain ⟨d, d', rfl, hd⟩ := ih c' B hB
      cases t with
      | nil => simp [chain] at hd
      | cons c'' t' => exact ⟨d, d', rfl, by simp only [chain]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)⟩

/-- Every block `B` of the word gives its block arc in `P(W)`. -/
theorem pathOf_blocks (L : List Link) : ∀ B ∈ blocks L, ∃ c c', B = List.range' c (c' - c) ∧ blockArc L c c' ∈ pathOf L := by
  intro B hB
  rw [blocks, cuts_cons] at hB
  obtain ⟨c, c', rfl, hc⟩ := chain_mem_blocks _ 0 B hB
  exact ⟨c, c', rfl, List.mem_cons_of_mem _ (List.mem_append_left _ hc)⟩

theorem chain_kinds {L : List Link} : ∀ cs c, c :: cs <:+ cuts L → ∀ j ∈ chain L c cs,
    (∃ d d', IsCut L d ∧ IsCut L d' ∧ d < d' ∧ (∀ m, d < m → m < d' → ¬ IsCut L m) ∧ j = blockArc L d d') ∨
      ∃ d, IsCut L d ∧ 0 < d ∧ d < L.length ∧ j = joinArc L d := by
  intro cs
  induction cs with
  | nil => intro c _ j hj; simp [chain] at hj
  | cons c' t ih =>
    intro c hs j hj
    obtain ⟨hc, hc', hcc', hno⟩ := consec_of_suffix hs
    cases t with
    | nil => simp only [chain, List.mem_singleton] at hj; exact Or.inl ⟨c, c', hc, hc', hcc', hno, hj⟩
    | cons c'' t' =>
      have hc'' := (consec_of_suffix (suffix_tail hs)).2.1
      have := (consec_of_suffix (suffix_tail hs)).2.2.1
      simp only [chain, List.mem_cons] at hj
      rcases hj with hj | hj | hj
      · exact Or.inl ⟨c, c', hc, hc', hcc', hno, hj⟩
      · exact Or.inr ⟨c', hc', by omega, by have := hc''.1; omega, hj⟩
      · exact ih c' (suffix_tail hs) j hj

/-- Every arc of `P(W)` is the start arc of `z₁`, the end arc of `z_r`, the block arc of a block (consecutive cut points
`c < c'`) or the triple arc `τ` of the first position `c` of a block other than the first (`0 < c < r`). -/
theorem pathOf_arcs (L : List Link) : ∀ j ∈ pathOf L, j = .first (lab L 0) ∨ j = .last (lab L (L.length - 1)) ∨
    (∃ c c', IsCut L c ∧ IsCut L c' ∧ c < c' ∧ (∀ m, c < m → m < c' → ¬ IsCut L m) ∧ j = blockArc L c c') ∨
      ∃ c, IsCut L c ∧ 0 < c ∧ c < L.length ∧ j = joinArc L c := by
  intro j hj
  have hsuf : 0 :: (cuts L).tail <:+ cuts L := by rw [← cuts_cons]
  simp only [pathOf, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hj
  rcases hj with hj | hj | hj
  · exact Or.inl hj
  · exact Or.inr (Or.inr (chain_kinds _ 0 hsuf j hj))
  · exact Or.inr (Or.inl hj)

/-! ## Proposition 5.2 and Corollary 5.3 -/

theorem isPathFrom_append {Q : List GArc} {w v : Vtx} (hQ : IsPathFrom w Q v) :
    ∀ (P : List GArc) (u : Vtx), IsPathFrom u P w → IsPathFrom u (P ++ Q) v
  | [], _, hP => by cases hP; exact hQ
  | j :: P, _, ⟨h1, h2⟩ => ⟨h1, isPathFrom_append hQ P _ h2⟩

theorem nodup_concat {α : Type} {a : α} : ∀ {l : List α}, l.Nodup → a ∉ l → (l ++ [a]).Nodup
  | [], _, _ => by simp
  | b :: l, hl, ha => by
    rw [List.cons_append, List.nodup_cons]
    rw [List.nodup_cons] at hl
    refine ⟨fun hb => ?_, nodup_concat hl.2 fun h => ha (List.mem_cons_of_mem _ h)⟩
    rcases List.mem_append.mp hb with hb | hb
    · exact hl.1 hb
    · exact ha (by rw [List.mem_singleton.mp hb]; exact List.mem_cons_self ..)

theorem adv_sum_eq (L : List Link) : (L.map Link.adv).sum = ((List.range L.length).map (advAt L)).sum := by
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact (advAt_eq (by simpa using h1)).symm

/-- Proposition 5.2 (word to path): for a `Z₄`-free binary word with `r ≥ 1` links, `P(W)` is a valid path and
`|W| ≤ val(P(W))` — for every `κ` bounding the sets of Definition 3.10 and all weights `Lam`, `g`, `tl` bounding the
internal advances of the block walks with a key, the first advances and the tails. -/
theorem word_path {W : Word} {L : List Link} (h : IsScan W L) (hW : Free 4 W) (hL : L ≠ []) {κ : Word → ℕ}
    (hκ : ∀ z, FactorMinimal3 z → ∀ D, CapSet z D → D.length ≤ κ z) {Lam : Word × Option Word × (Word → Prop) → ℕ}
    (hLam : ∀ x ω, IsBlockWalk κ x ω → advance ω ≤ Lam (key x ω)) {g tl : Word → ℕ}
    (hg : ∀ z, FactorMinimal3 z → ∀ B, Boundary3 B → ShortestSuffix3 B z → B.length - z.length + 1 ≤ g z)
    (ht : ∀ z, FactorMinimal3 z → ∀ u, Free 3 u → z.tail <+: u → u.length ≤ tl z) :
    ValidPath κ (pathOf L) ∧ W.length ≤ value Lam g tl (pathOf L) := by
  have hpos : 0 < L.length := List.length_pos_iff.mpr hL
  have hsuf : 0 :: (cuts L).tail <:+ cuts L := by rw [← cuts_cons]
  have hne : (cuts L).tail ≠ [] := by
    intro he
    have := mem_cuts.mpr (isCut_length L)
    rw [cuts_cons, he, List.mem_singleton] at this
    omega
  have hmin0 : FactorMinimal3 (lab L 0) := lab_minimal h hpos
  have hminr : FactorMinimal3 (lab L (L.length - 1)) := lab_minimal h (by omega)
  have hD := chain_nodup _ 0 hsuf
  have hdst := chain_dst _ 0 hsuf
  simp only [visits] at hD
  refine ⟨⟨?_, ⟨rfl, isPathFrom_append (Q := [GArc.last (lab L (L.length - 1))]) (w := .out (lab L (L.length - 1)))
    ⟨rfl, rfl⟩ _ _ (chain_path _ 0 hsuf hne)⟩, ?_, ?_⟩, ?_⟩
  · intro j hj
    simp only [pathOf, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | hj | rfl
    · exact hmin0
    · exact chain_arcs h hW hκ _ 0 hsuf j hj
    · exact hminr
  · simp only [visits, pathOf, List.map_cons, List.map_append, List.map_nil]
    rw [List.nodup_cons] at hD
    have hfin : Vtx.finish ∉ (chain L 0 (cuts L).tail).map GArc.dst := fun hx => by
      rcases hdst _ hx with ⟨d, -, -, -, h4⟩ | ⟨d, -, -, h4⟩ <;> cases h4
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨fun hx => ?_, fun hx => ?_, nodup_concat hD.2 hfin⟩
    · rcases List.mem_cons.mp hx with hx | hx
      · cases hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases hdst _ hx with ⟨d, -, -, -, h4⟩ | ⟨d, -, -, h4⟩ <;> cases h4
      · cases List.mem_singleton.mp hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hD.1 hx
      · cases List.mem_singleton.mp hx
  · refine List.Pairwise.cons (fun _ _ u hu => hu.elim) ?_
    rw [List.pairwise_append]
    refine ⟨chain_disjoint _ 0 hsuf, List.pairwise_singleton _ _, fun a _ b hb u _ hb' => ?_⟩
    rw [List.mem_singleton.mp hb] at hb'
    exact hb'
  · have hchain := chain_value h hW hκ hLam g tl _ 0 hsuf hne
    have hlen := (scan_tail h).2
    have h0 : advAt L 0 ≤ g (lab L 0) := by
      rw [advAt_eq hpos, lab_eq hpos]
      rw [lab_eq hpos] at hmin0
      exact scan_first_adv_le h hpos _ fun B hB hz => hg _ hmin0 B hB hz
    have hlast : (L.getLast hL).z = lab L (L.length - 1) := by rw [List.getLast_eq_getElem, lab_eq]
    have htail : (tailWord W L).length ≤ tl (lab L (L.length - 1)) :=
      scan_tail_le h hL _ fun u hu hpre => ht _ hminr u hu (hlast ▸ hpre)
    obtain ⟨n, hn⟩ : ∃ n, L.length = n + 1 := ⟨L.length - 1, by omega⟩
    rw [adv_sum_eq, hn, List.range_eq_range', List.range'_succ, List.map_cons, List.sum_cons] at hlen
    rw [hn, show n + 1 - 0 - 1 = n by omega] at hchain
    simp only [value, pathOf, List.map_cons, List.map_append, List.map_nil, List.sum_cons, sum_append_nat,
      List.sum_nil, GArc.wt]
    simp only [value] at hchain
    omega

/-- Corollary 5.3: if every valid path has value at most `V`, then every `Z₄`-free binary word has length at most
`max(28, V)`; here with the length bound `28` of the `Z₃`-free words (Finite fact 3.4) as a hypothesis. -/
theorem reduction {κ : Word → ℕ} (hκ : ∀ z, FactorMinimal3 z → ∀ D, CapSet z D → D.length ≤ κ z)
    {Lam : Word × Option Word × (Word → Prop) → ℕ} (hLam : ∀ x ω, IsBlockWalk κ x ω → advance ω ≤ Lam (key x ω))
    {g tl : Word → ℕ}
    (hg : ∀ z, FactorMinimal3 z → ∀ B, Boundary3 B → ShortestSuffix3 B z → B.length - z.length + 1 ≤ g z)
    (ht : ∀ z, FactorMinimal3 z → ∀ u, Free 3 u → z.tail <+: u → u.length ≤ tl z) {V : ℕ}
    (hV : ∀ P, ValidPath κ P → value Lam g tl P ≤ V) (h28 : ∀ w : Word, Free 3 w → w.length ≤ 28) :
    ∀ W : Word, Free 4 W → W.length ≤ max 28 V := by
  intro W hW
  obtain ⟨L, hL, -⟩ := scan_exists_unique W
  by_cases hne : L = []
  · subst hne
    have := h28 _ (scan_tail hL).1
    simp only [tailWord, tailStart, List.drop_zero] at this
    omega
  · have := (word_path hL hW hne hκ hLam hg ht).2
    have := hV _ (word_path hL hW hne hκ hLam hg ht).1
    omega

end Zimin.F42.BlockWalks

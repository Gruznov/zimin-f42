import Zimin.F42.LabelDictionary.Assembly

/-!
# Label data — Defs: the targets, the data structures, the checks and their general lemmas

The first five definitions (`Greatest`, `Adv`, `TailLen`, `Triple`, `TripLt`) state what the tables must satisfy. No
finite data here: the literal tables are in `Tables` and `Tri00 … Tri18`. The kernel checks of the data are in the
generated modules `Tables`, `Rank` and `Sorted00 … Sorted18` and in the directories `W`, `WBundle`, `WFamily`,
`WitParts`, `RFamily`, `GRange`, `TailRange` and `TripleCover`. The results are `g_greatest` (`GRange/Greatest.lean`),
`tail_greatest` (`TailRange/Greatest.lean`), `triple_iff` and `triples_exact` (`TripleCover/ZeroExact.lean`) and the
facts of `TableFacts`; `LabelGraph/Words.lean` uses them.

* `RTrie` — the dictionary trie with an annotation `(rank, g, tail)` at the node of each label. `find` descends one
  letter per step; `collect t v` lists the annotations of the labels `y` with `y.tail <+: v` (two descents along `v`).
* `TTree` — the triples in a search tree; `cont` is the list it holds (the table `tripList` is `cont` of the tree), and
  the membership test `tmem` is only needed to be sound (`tmem_sound`); the order and size are checked by the kernel.
* The checks: `domRow` (a boundary pair: `g` is not exceeded, every triple it induces is in the table), `tailRow` (a
  free word: `tail` is not exceeded), the witness rows `gWit`, `lWit`, `tWit` (attainment and the triples themselves).
* The general lemma: `boundary_of_suffix`.
-/

set_option maxRecDepth 100000
namespace Zimin.F42.LabelTables
open Words

/-! ## The targets -/

/-- The greatest value of a property: it holds for `a`, and every value with the property is at most `a`. -/
def Greatest (P : ℕ → Prop) (a : ℕ) : Prop := P a ∧ ∀ x, P x → x ≤ a

/-- Definition 3.10: g(z) is the greatest value of this property. -/
def Adv (z : Word) (n : ℕ) : Prop :=
  ∃ B, Boundary3 B ∧ ShortestSuffix3 B z ∧ n = B.length - z.length + 1

/-- Definition 3.10: tail(z) is the greatest value of this property. -/
def TailLen (z : Word) (n : ℕ) : Prop :=
  ∃ u, Free 3 u ∧ z.tail <+: u ∧ n = u.length

/-- Definition 3.12: the transition triple (y, z, λ). -/
def Triple (y z : Word) (lam : ℕ) : Prop :=
  FactorMinimal3 y ∧ ∃ B, Boundary3 B ∧ ShortestSuffix3 B z ∧ lam = B.length - z.length + 1 ∧
    y.tail <+: B ∧ y.tail.length < B.length

/-- The lexicographic order of triples, for the shape of the table. -/
def TripLt (x y : ℕ × ℕ × ℕ) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ x.2.2 < y.2.2)))

/-! ## The annotated trie -/

/-- A binary trie: `node a zero one` holds the empty word iff `a` is `some _` (its annotation), and `false :: w`
(`true :: w`) iff `zero` (`one`) holds `w`. -/
inductive RTrie where
  | empty : RTrie
  | node (ann : Option (ℕ × ℕ × ℕ)) (zero one : RTrie) : RTrie

namespace RTrie

/-- The plain trie: the annotations forgotten. -/
def forget : RTrie → LabelDictionary.Trie
  | empty => LabelDictionary.Trie.empty
  | node a z o => LabelDictionary.Trie.node a.isSome (forget z) (forget o)

/-- The annotation of a word: one step per letter. -/
def find : RTrie → Word → Option (ℕ × ℕ × ℕ)
  | empty, _ => none
  | node a _ _, [] => a
  | node _ z _, false :: w => find z w
  | node _ _ o, true :: w => find o w

def annList : Option (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | none => []
  | some a => [a]

/-- The annotations met on the descent along `v`, the start node included, in order. -/
def walk : RTrie → Word → List (ℕ × ℕ × ℕ)
  | empty, _ => []
  | node a _ _, [] => annList a
  | node a z _, false :: w => annList a ++ walk z w
  | node a _ o, true :: w => annList a ++ walk o w

def child : RTrie → Bool → RTrie
  | empty, _ => empty
  | node _ z _, false => z
  | node _ _ o, true => o

/-- The annotations of the words `c :: y` of the trie with `y <+: v`, for both letters `c`. -/
def collect (t : RTrie) (v : Word) : List (ℕ × ℕ × ℕ) := walk (child t false) v ++ walk (child t true) v

end RTrie

/-- Equality of two plain tries, as a Boolean. -/
def teq : LabelDictionary.Trie → LabelDictionary.Trie → Bool
  | .empty, .empty => true
  | .empty, .node _ _ _ => false
  | .node _ _ _, .empty => false
  | .node s z o, .node s' z' o' => decide (s = s') && teq z z' && teq o o'

/-- `o = some (n, g, l)`. -/
def isAnn : Option (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | none, _, _, _ => false
  | some a, n, g, l => decide (a = (n, g, l))

/-- The annotations against the words of the dictionary and the two tables, position by position from rank `n`. -/
def annChk (t : RTrie) : List Word → List ℕ → List ℕ → ℕ → Bool
  | [], [], [], _ => true
  | [], [], _ :: _, _ => false
  | [], _ :: _, _, _ => false
  | _ :: _, [], _, _ => false
  | _ :: _, _ :: _, [], _ => false
  | z :: zs, g :: gs, l :: ls, n => isAnn (RTrie.find t z) n g l && annChk t zs gs ls (n + 1)

/-- `o = some (n, _, _)`. -/
def isR : Option (ℕ × ℕ × ℕ) → ℕ → Bool
  | none, _ => false
  | some a, n => decide (a.1 = n)

/-- `o = some (n, g, _)`. -/
def isRG : Option (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | none, _, _ => false
  | some a, n, g => decide (a.1 = n ∧ a.2.1 = g)

/-- `o = some (n, _, m)`. -/
def isRT : Option (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | none, _, _ => false
  | some a, n, m => decide (a.1 = n ∧ a.2.2 = m)

/-! ## The table of triples -/

/-- A search tree of triples: `node k l r` holds the triples of `l` (keys below `k`) and then those of `r`. -/
inductive TTree where
  | leaf (xs : List (ℕ × ℕ × ℕ)) : TTree
  | node (key : ℕ) (left right : TTree) : TTree

namespace TTree

/-- The triples held, in order. -/
def cont : TTree → List (ℕ × ℕ × ℕ)
  | leaf xs => xs
  | node _ l r => cont l ++ cont r

def size : TTree → ℕ
  | leaf xs => xs.length
  | node _ l r => size l + size r

end TTree

/-- The key of a triple: for `b < 4096` and `λ < 64` it is strictly monotone in `TripLt`. -/
def keyOf (x : ℕ × ℕ × ℕ) : ℕ := (x.1 * 4096 + x.2.1) * 64 + x.2.2

def inL (x : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => false
  | y :: ys => decide (x = y) || inL x ys

/-- Membership by the keys of the nodes (only its soundness is used). -/
def tmem : TTree → ℕ × ℕ × ℕ → Bool
  | .leaf xs, x => inL x xs
  | .node k l r, x => if keyOf x < k then tmem l x else tmem r x

/-- The keys of `xs` are strictly increasing, in `[lo, hi)`, and `b < 4096`, `λ < 64`. -/
def incList : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, _, [] => true
  | lo, hi, x :: xs => decide (lo ≤ keyOf x ∧ keyOf x < hi ∧ x.2.1 < 4096 ∧ x.2.2 < 64) && incList (keyOf x + 1) hi xs

/-- The tree is sorted with its keys in `[lo, hi)`. -/
def tsorted : TTree → ℕ → ℕ → Bool
  | .leaf xs, lo, hi => incList lo hi xs
  | .node k l r, lo, hi => decide (lo ≤ k ∧ k ≤ hi) && tsorted l lo k && tsorted r k hi

def IncIn (lo hi : ℕ) (l : List (ℕ × ℕ × ℕ)) : Prop :=
  l.Pairwise TripLt ∧ ∀ x ∈ l, lo ≤ keyOf x ∧ keyOf x < hi ∧ x.2.1 < 4096 ∧ x.2.2 < 64

/-! ## Counting and walking a list without deep recursion -/

/-- `xs.length = n`, one step per element (no addition is left unevaluated). -/
def cntIs {α : Type} : List α → ℕ → Bool
  | [], n => decide (n = 0)
  | _ :: _, 0 => false
  | _ :: xs, n + 1 => cntIs xs n

/-- The rows `rs` check `f n r` for `n = s, s + 1, …` in turn, and there are exactly `e - s` of them. -/
def seqAll {α : Type} (f : ℕ → α → Bool) (e : ℕ) : ℕ → List α → Bool
  | n, [] => decide (n = e)
  | n, r :: rs => f n r && seqAll f e (n + 1) rs

/-- Every element `x` of `xs` has the row of the same position, `f x r`. -/
def zipAll {α β : Type} (f : β → α → Bool) : List β → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, r :: rs => f x r && zipAll f xs rs

/-! ## The checks -/

def domA (t : RTrie) (tt : TTree) (L z : Word) : Option (ℕ × ℕ × ℕ) → Bool
  | none => false
  | some a => decide (L.length - z.length + 1 ≤ a.2.1) &&
      (RTrie.collect t L.dropLast).all (fun p => tmem tt (p.1, a.1, L.length - z.length + 1))

/-- A boundary pair `(L, z)`: `z` is a label, `λ = |L| − |z| + 1` is at most its `g`, and every label `y` with
`y.tail <+: L.dropLast` gives the triple `(y, z, λ)` of the table. -/
def domRow (t : RTrie) (tt : TTree) (e : Word × Word) : Bool := domA t tt e.1 e.2 (RTrie.find t e.2)

/-- A free word `u`: every label `y` with `y.tail <+: u` has `tail` at least `|u|`. -/
def tailRow (t : RTrie) (u : Word) : Bool := (RTrie.collect t u).all (fun p => decide (u.length ≤ p.2.2))

/-- The row `(k, c, g)` of rank `n`: for `B = w k ++ [c]`, `1 ≤ g ≤ |B|` and the suffix `B.drop (g - 1)` is the label of
rank `n` with `g`-annotation `g`. -/
def gWit (t : RTrie) (w : ℕ → Word) (n : ℕ) (r : ℕ × Bool × ℕ) : Bool :=
  decide (1 ≤ r.2.2 ∧ r.2.2 ≤ (w r.1 ++ [r.2.1]).length) &&
    isRG (RTrie.find t ((w r.1 ++ [r.2.1]).drop (r.2.2 - 1))) n r.2.2

/-- The row `(k, c, ly)` of rank `n`: the word `c :: (w k).take (ly - 1)` is the label of rank `n`, with `tail`-annotation
`|w k|`. -/
def lWit (t : RTrie) (w : ℕ → Word) (n : ℕ) (r : ℕ × Bool × ℕ) : Bool :=
  isRT (RTrie.find t (r.2.1 :: (w r.1).take (r.2.2 - 1))) n (w r.1).length

/-- The row `(k, c, c₁, ly)` of the triple `(a, b, λ)`: for `B = w k ++ [c]`, `1 ≤ λ ≤ |B|`, `ly - 1 < |B|`, the suffix
`B.drop (λ - 1)` is the label of rank `b`, and `c₁ :: B.take (ly - 1)` the label of rank `a`. -/
def tWit (t : RTrie) (w : ℕ → Word) (x : ℕ × ℕ × ℕ) (r : ℕ × Bool × Bool × ℕ) : Bool :=
  decide (1 ≤ x.2.2 ∧ x.2.2 ≤ (w r.1 ++ [r.2.1]).length ∧ r.2.2.2 - 1 < (w r.1 ++ [r.2.1]).length) &&
    isR (RTrie.find t ((w r.1 ++ [r.2.1]).drop (x.2.2 - 1))) x.2.1 &&
    isR (RTrie.find t (r.2.2.1 :: (w r.1 ++ [r.2.1]).take (r.2.2.2 - 1))) x.1

/-! ## The order and the size of the table -/

theorem tripLt_irrefl (x : ℕ × ℕ × ℕ) : ¬ TripLt x x := by
  unfold TripLt
  omega

theorem tripLt_of_key {x y : ℕ × ℕ × ℕ} (h : keyOf x < keyOf y) (hx1 : x.2.1 < 4096) (hx2 : x.2.2 < 64)
    (hy1 : y.2.1 < 4096) (hy2 : y.2.2 < 64) : TripLt x y := by
  unfold keyOf at h
  unfold TripLt
  omega

theorem incList_sound : ∀ (xs : List (ℕ × ℕ × ℕ)) (lo hi : ℕ), incList lo hi xs = true → IncIn lo hi xs := by
  intro xs
  induction xs with
  | nil => intro lo hi _; exact ⟨List.Pairwise.nil, by simp⟩
  | cons x xs ih =>
    intro lo hi h
    simp only [incList, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    obtain ⟨hp, hb⟩ := ih (keyOf x + 1) hi h5
    refine ⟨List.pairwise_cons.mpr ⟨fun y hy => ?_, hp⟩, fun y hy => ?_⟩
    · obtain ⟨hy1, _, hy3, hy4⟩ := hb y hy
      exact tripLt_of_key (by omega) h3 h4 hy3 hy4
    · rcases List.mem_cons.mp hy with hy | hy
      · subst hy
        exact ⟨h1, h2, h3, h4⟩
      · obtain ⟨hy1, hy2, hy3, hy4⟩ := hb y hy
        exact ⟨by omega, hy2, hy3, hy4⟩

theorem incIn_append {lo mid hi : ℕ} {l₁ l₂ : List (ℕ × ℕ × ℕ)} (hm : lo ≤ mid) (hh : mid ≤ hi)
    (h₁ : IncIn lo mid l₁) (h₂ : IncIn mid hi l₂) : IncIn lo hi (l₁ ++ l₂) := by
  refine ⟨List.pairwise_append.mpr ⟨h₁.1, h₂.1, fun a ha b hb => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨_, ha2, ha3, ha4⟩ := h₁.2 a ha
    obtain ⟨hb1, _, hb3, hb4⟩ := h₂.2 b hb
    exact tripLt_of_key (by omega) ha3 ha4 hb3 hb4
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨x1, x2, x3, x4⟩ := h₁.2 x hx
      exact ⟨x1, by omega, x3, x4⟩
    · obtain ⟨x1, x2, x3, x4⟩ := h₂.2 x hx
      exact ⟨by omega, x2, x3, x4⟩

theorem tsorted_sound : ∀ (t : TTree) (lo hi : ℕ), tsorted t lo hi = true → IncIn lo hi t.cont := by
  intro t
  induction t with
  | leaf xs => intro lo hi h; exact incList_sound xs lo hi h
  | node k l r ihl ihr =>
    intro lo hi h
    simp only [tsorted, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, hl⟩, hr⟩ := h
    exact incIn_append h1 h2 (ihl lo k hl) (ihr k hi hr)

theorem size_eq : ∀ t : TTree, t.size = t.cont.length := by
  intro t
  induction t with
  | leaf xs => rfl
  | node k l r ihl ihr => simp only [TTree.size, TTree.cont, List.length_append, ihl, ihr]

theorem inL_sound {x : ℕ × ℕ × ℕ} {xs : List (ℕ × ℕ × ℕ)} (h : inL x xs = true) : x ∈ xs := by
  induction xs with
  | nil => simp [inL] at h
  | cons y ys ih =>
    simp only [inL, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons.mpr (Or.inr (ih h))

theorem tmem_sound {x : ℕ × ℕ × ℕ} {t : TTree} (h : tmem t x = true) : x ∈ t.cont := by
  induction t with
  | leaf xs => exact inL_sound h
  | node k l r ihl ihr =>
    simp only [TTree.cont, List.mem_append]
    by_cases hk : keyOf x < k
    · simp only [tmem, if_pos hk] at h
      exact Or.inl (ihl h)
    · simp only [tmem, if_neg hk] at h
      exact Or.inr (ihr h)

theorem forall_node {P : ℕ × ℕ × ℕ → Prop} {k : ℕ} {l r : TTree} (hl : ∀ x ∈ l.cont, P x)
    (hr : ∀ x ∈ r.cont, P x) : ∀ x ∈ (TTree.node k l r).cont, P x := by
  intro x hx
  simp only [TTree.cont, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hl x hx
  · exact hr x hx

theorem cntIs_sound {α : Type} : ∀ (xs : List α) (n : ℕ), cntIs xs n = true → xs.length = n := by
  intro xs
  induction xs with
  | nil => intro n h; simp only [cntIs, decide_eq_true_eq] at h; simp [h]
  | cons x xs ih =>
    intro n h
    cases n with
    | zero => simp [cntIs] at h
    | succ n => simp only [cntIs] at h; simp [ih n h]

theorem all_getD {l : List ℕ} {P : ℕ → Bool} (h : l.all P = true) (h0 : P 0 = true) :
    ∀ i, P (l.getD i 0) = true := by
  induction l with
  | nil => intro i; simpa using h0
  | cons x xs ih =>
    intro i
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i => simpa using ih h.2 i

theorem all_app {α : Type} {f : α → Bool} {l₁ l₂ : List α} (h₁ : l₁.all f = true) (h₂ : l₂.all f = true) :
    (l₁ ++ l₂).all f = true := by
  simp [h₁, h₂]

theorem seqAll_sound {α : Type} {f : ℕ → α → Bool} {e : ℕ} : ∀ (rs : List α) (s : ℕ),
    seqAll f e s rs = true → ∀ n, s ≤ n → n < e → ∃ r, f n r = true := by
  intro rs
  induction rs with
  | nil =>
    intro s h n h1 h2
    simp only [seqAll, decide_eq_true_eq] at h
    exfalso
    omega
  | cons r rs ih =>
    intro s h n h1 h2
    simp only [seqAll, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1
    · subst h1
      exact ⟨r, h.1⟩
    · exact ih (s + 1) h.2 n h1 h2

theorem zipAll_sound {α β : Type} {f : β → α → Bool} : ∀ (xs : List β) (rs : List α),
    zipAll f xs rs = true → ∀ x ∈ xs, ∃ r, f x r = true := by
  intro xs
  induction xs with
  | nil => intro rs _ x hx; simp at hx
  | cons y ys ih =>
    intro rs h x hx
    cases rs with
    | nil => simp [zipAll] at h
    | cons r rs =>
      simp only [zipAll, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with hx | hx
      · subst hx
        exact ⟨r, h.1⟩
      · exact ih rs h.2 x hx

/-! ## The annotated trie against the dictionary -/

theorem teq_sound : ∀ t u : LabelDictionary.Trie, teq t u = true → t = u := by
  intro t
  induction t with
  | empty =>
    intro u h
    cases u with
    | empty => rfl
    | node _ _ _ => simp [teq] at h
  | node s z o ihz iho =>
    intro u h
    cases u with
    | empty => simp [teq] at h
    | node s' z' o' =>
      simp only [teq, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hs, hz⟩, ho⟩ := h
      rw [hs, ihz z' hz, iho o' ho]

theorem find_mem (a : ℕ × ℕ × ℕ) : ∀ (w : Word) (t : RTrie), RTrie.find t w = some a →
    (RTrie.forget t).mem w = true := by
  intro w
  induction w with
  | nil =>
    intro t h
    cases t with
    | empty => simp [RTrie.find] at h
    | node b z o =>
      simp only [RTrie.find] at h
      simp [RTrie.forget, LabelDictionary.Trie.mem, h]
  | cons c w ih =>
    intro t h
    cases t with
    | empty => simp [RTrie.find] at h
    | node b z o =>
      cases c with
      | false =>
        simp only [RTrie.find] at h
        simp only [RTrie.forget, LabelDictionary.Trie.mem]
        exact ih z h
      | true =>
        simp only [RTrie.find] at h
        simp only [RTrie.forget, LabelDictionary.Trie.mem]
        exact ih o h

theorem isAnn_sound {o : Option (ℕ × ℕ × ℕ)} {n g l : ℕ} (h : isAnn o n g l = true) : o = some (n, g, l) := by
  cases o with
  | none => simp [isAnn] at h
  | some a =>
    simp only [isAnn, decide_eq_true_eq] at h
    rw [h]

theorem annChk_find {t : RTrie} : ∀ (zs : List Word) (gs ls : List ℕ) (n : ℕ), annChk t zs gs ls n = true →
    ∀ i, i < zs.length → RTrie.find t (zs.getD i []) = some (n + i, gs.getD i 0, ls.getD i 0) := by
  intro zs
  induction zs with
  | nil => intro gs ls n _ i hi; simp at hi
  | cons z zs ih =>
    intro gs ls n h i hi
    cases gs with
    | nil => cases ls <;> simp [annChk] at h
    | cons g gs =>
      cases ls with
      | nil => simp [annChk] at h
      | cons l ls =>
        simp only [annChk, Bool.and_eq_true] at h
        cases i with
        | zero => simpa using isAnn_sound h.1
        | succ i =>
          have hi' : i < zs.length := by simp at hi; omega
          have := ih gs ls (n + 1) h.2 i hi'
          rw [show n + (i + 1) = n + 1 + i by omega]
          simpa using this

theorem getD_mem {l : List Word} {i : ℕ} (h : i < l.length) : l.getD i [] ∈ l := by
  rw [LabelDictionary.getD_of_lt h]
  exact List.getElem_mem h

/-- The rank lemma: what `find` returns is the rank of the word in the dictionary, with the two table values. -/
theorem find_rank {t : RTrie} {T : LabelDictionary.Trie} {gs ls : List ℕ}
    (hT : teq (RTrie.forget t) T = true) (ha : annChk t T.words gs ls 0 = true)
    {w : Word} {a : ℕ × ℕ × ℕ} (h : RTrie.find t w = some a) :
    a.1 < T.words.length ∧ T.words.getD a.1 [] = w ∧ a.2.1 = gs.getD a.1 0 ∧ a.2.2 = ls.getD a.1 0 := by
  have hm : w ∈ T.words := by
    have := LabelDictionary.Trie.mem_sound _ w (find_mem a w t h)
    rwa [teq_sound _ _ hT] at this
  obtain ⟨i, hi, hw⟩ := List.mem_iff_getElem.mp hm
  have hg : T.words.getD i [] = w := by rw [LabelDictionary.getD_of_lt hi, hw]
  have hf := annChk_find T.words gs ls 0 ha i hi
  rw [hg, h, Nat.zero_add] at hf
  obtain rfl := Option.some.inj hf
  exact ⟨hi, hg, rfl, rfl⟩

/-! ## Collecting the labels whose tail is a prefix -/

theorem walk_complete (a : ℕ × ℕ × ℕ) : ∀ (y : Word) (t : RTrie) (v : Word),
    RTrie.find t y = some a → y <+: v → a ∈ RTrie.walk t v := by
  intro y
  induction y with
  | nil =>
    intro t v h _
    cases t with
    | empty => simp [RTrie.find] at h
    | node b z o =>
      simp only [RTrie.find] at h
      subst h
      cases v with
      | nil => simp [RTrie.walk, RTrie.annList]
      | cons c v' => cases c <;> simp [RTrie.walk, RTrie.annList]
  | cons c y ih =>
    intro t v h hp
    cases v with
    | nil => simp at hp
    | cons d v' =>
      rw [List.cons_prefix_cons] at hp
      obtain ⟨hcd, hp'⟩ := hp
      subst hcd
      cases t with
      | empty => simp [RTrie.find] at h
      | node b z o =>
        cases c with
        | false =>
          simp only [RTrie.find] at h
          simp only [RTrie.walk, List.mem_append]
          exact Or.inr (ih z v' h hp')
        | true =>
          simp only [RTrie.find] at h
          simp only [RTrie.walk, List.mem_append]
          exact Or.inr (ih o v' h hp')

theorem collect_complete {t : RTrie} {c : Bool} {y v : Word} {a : ℕ × ℕ × ℕ}
    (h : RTrie.find t (c :: y) = some a) (hp : y <+: v) : a ∈ RTrie.collect t v := by
  cases t with
  | empty => simp [RTrie.find] at h
  | node b z o =>
    simp only [RTrie.collect, RTrie.child, List.mem_append]
    cases c with
    | false =>
      simp only [RTrie.find] at h
      exact Or.inl (walk_complete a y z v h hp)
    | true =>
      simp only [RTrie.find] at h
      exact Or.inr (walk_complete a y o v h hp)

/-! ## The meaning of the checks -/

theorem isR_sound {o : Option (ℕ × ℕ × ℕ)} {n : ℕ} (h : isR o n = true) : ∃ a, o = some a ∧ a.1 = n := by
  cases o with
  | none => simp [isR] at h
  | some a =>
    simp only [isR, decide_eq_true_eq] at h
    exact ⟨a, rfl, h⟩

theorem isRG_sound {o : Option (ℕ × ℕ × ℕ)} {n g : ℕ} (h : isRG o n g = true) : ∃ l, o = some (n, g, l) := by
  cases o with
  | none => simp [isRG] at h
  | some a =>
    obtain ⟨a1, a2, a3⟩ := a
    simp only [isRG, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    subst h2
    exact ⟨a3, rfl⟩

theorem isRT_sound {o : Option (ℕ × ℕ × ℕ)} {n m : ℕ} (h : isRT o n m = true) : ∃ g, o = some (n, g, m) := by
  cases o with
  | none => simp [isRT] at h
  | some a =>
    obtain ⟨a1, a2, a3⟩ := a
    simp only [isRT, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    subst h2
    exact ⟨a2, rfl⟩

theorem domRow_sound {t : RTrie} {tt : TTree} {L z : Word} (h : domRow t tt (L, z) = true) :
    ∃ a, RTrie.find t z = some a ∧ L.length - z.length + 1 ≤ a.2.1 ∧
      ∀ p ∈ RTrie.collect t L.dropLast, tmem tt (p.1, a.1, L.length - z.length + 1) = true := by
  change domA t tt L z (RTrie.find t z) = true at h
  cases hf : RTrie.find t z with
  | none => rw [hf] at h; simp [domA] at h
  | some a =>
    rw [hf] at h
    simp only [domA, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨a, rfl, h.1, h.2⟩

theorem tailRow_sound {t : RTrie} {u : Word} (h : tailRow t u = true) :
    ∀ p ∈ RTrie.collect t u, u.length ≤ p.2.2 := by
  intro p hp
  simp only [tailRow, List.all_eq_true, decide_eq_true_eq] at h
  exact h p hp

theorem gWit_sound {t : RTrie} {w : ℕ → Word} {n : ℕ} {r : ℕ × Bool × ℕ} (h : gWit t w n r = true) :
    1 ≤ r.2.2 ∧ r.2.2 ≤ (w r.1 ++ [r.2.1]).length ∧
      ∃ l, RTrie.find t ((w r.1 ++ [r.2.1]).drop (r.2.2 - 1)) = some (n, r.2.2, l) := by
  simp only [gWit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨h1, h2, isRG_sound h3⟩

theorem tWit_sound {t : RTrie} {w : ℕ → Word} {x : ℕ × ℕ × ℕ} {r : ℕ × Bool × Bool × ℕ} (h : tWit t w x r = true) :
    1 ≤ x.2.2 ∧ x.2.2 ≤ (w r.1 ++ [r.2.1]).length ∧ r.2.2.2 - 1 < (w r.1 ++ [r.2.1]).length ∧
      (∃ a, RTrie.find t ((w r.1 ++ [r.2.1]).drop (x.2.2 - 1)) = some a ∧ a.1 = x.2.1) ∧
      (∃ a, RTrie.find t (r.2.2.1 :: (w r.1 ++ [r.2.1]).take (r.2.2.2 - 1)) = some a ∧ a.1 = x.1) := by
  simp only [tWit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, isR_sound h4, isR_sound h5⟩

/-! ## A boundary word from a free word and a minimal suffix -/

/-- If `u` is free, `z` is a minimal instance and `z` is a suffix of `u ++ [c]`, then `u ++ [c]` is a boundary word whose
shortest instance suffix is `z` (a shorter one would be a proper factor of `z`). -/
theorem boundary_of_suffix {u z : Word} {c : Bool} (hu : Free 3 u) (hz : FactorMinimal3 z)
    (hs : z <:+ u ++ [c]) : Boundary3 (u ++ [c]) ∧ ShortestSuffix3 (u ++ [c]) z := by
  refine ⟨⟨u, c, rfl, hu, z, hz.1, (factor_iff_infix _ _).mpr hs.isInfix⟩, ⟨hs, hz.1, ?_⟩⟩
  intro y hy hi
  by_contra hlt
  have hyz : y <:+ z := List.suffix_of_suffix_length_le hy hs (by omega)
  exact hz.2 y ((factor_iff_infix _ _).mpr hyz.isInfix) (by omega) hi

/-! ## The label-level lemmas: the data checks give the targets -/

/-- A `g` witness row: the value of the table is attained (the lower half of `Greatest`). -/
theorem gWit_adv {t : RTrie} {T : LabelDictionary.Trie} {gs ls : List ℕ} {w : ℕ → Word}
    (hT : teq (RTrie.forget t) T = true) (ha : annChk t T.words gs ls 0 = true)
    (hfree : ∀ k, Free 3 (w k)) (hmin : ∀ z ∈ T.words, FactorMinimal3 z)
    {n : ℕ} {r : ℕ × Bool × ℕ} (h : gWit t w n r = true) : Adv (T.words.getD n []) (gs.getD n 0) := by
  obtain ⟨h1, h2, l, hf⟩ := gWit_sound h
  obtain ⟨hn0, hw0, hg0, -⟩ := find_rank hT ha hf
  have hn : n < T.words.length := hn0
  have hw : T.words.getD n [] = (w r.1 ++ [r.2.1]).drop (r.2.2 - 1) := hw0
  have hg : r.2.2 = gs.getD n 0 := hg0
  have hz : FactorMinimal3 ((w r.1 ++ [r.2.1]).drop (r.2.2 - 1)) := by
    rw [← hw]
    exact hmin _ (getD_mem hn)
  obtain ⟨hB, hS⟩ := boundary_of_suffix (hfree r.1) hz (List.drop_suffix _ _)
  rw [hw, ← hg]
  refine ⟨w r.1 ++ [r.2.1], hB, hS, ?_⟩
  rw [List.length_drop]
  omega

/-- A `tail` witness row: the value of the table is attained. -/
theorem lWit_tail {t : RTrie} {T : LabelDictionary.Trie} {gs ls : List ℕ} {w : ℕ → Word}
    (hT : teq (RTrie.forget t) T = true) (ha : annChk t T.words gs ls 0 = true)
    (hfree : ∀ k, Free 3 (w k)) {n : ℕ} {r : ℕ × Bool × ℕ} (h : lWit t w n r = true) :
    TailLen (T.words.getD n []) (ls.getD n 0) := by
  obtain ⟨g, hf⟩ := isRT_sound h
  obtain ⟨-, hw0, -, hl0⟩ := find_rank hT ha hf
  have hw : T.words.getD n [] = r.2.1 :: (w r.1).take (r.2.2 - 1) := hw0
  have hl : (w r.1).length = ls.getD n 0 := hl0
  rw [hw, ← hl]
  exact ⟨w r.1, hfree r.1, List.take_prefix _ _, rfl⟩

/-- A triple witness row: the triple of the table is a transition triple of the labels of its ranks. -/
theorem tWit_triple {t : RTrie} {T : LabelDictionary.Trie} {gs ls : List ℕ} {w : ℕ → Word}
    (hT : teq (RTrie.forget t) T = true) (ha : annChk t T.words gs ls 0 = true)
    (hfree : ∀ k, Free 3 (w k)) (hmin : ∀ z ∈ T.words, FactorMinimal3 z)
    {x : ℕ × ℕ × ℕ} {r : ℕ × Bool × Bool × ℕ} (h : tWit t w x r = true) :
    x.1 < T.words.length ∧ x.2.1 < T.words.length ∧
      Triple (T.words.getD x.1 []) (T.words.getD x.2.1 []) x.2.2 := by
  obtain ⟨h1, h2, h3, ⟨a, hfa, hab⟩, ⟨c, hfc, hca⟩⟩ := tWit_sound h
  obtain ⟨hla, hwa, -, -⟩ := find_rank hT ha hfa
  obtain ⟨hlc, hwc, -, -⟩ := find_rank hT ha hfc
  rw [hab] at hla hwa
  rw [hca] at hlc hwc
  refine ⟨hlc, hla, ?_⟩
  have hz : FactorMinimal3 ((w r.1 ++ [r.2.1]).drop (x.2.2 - 1)) := by
    rw [← hwa]
    exact hmin _ (getD_mem hla)
  have hy : FactorMinimal3 (r.2.2.1 :: (w r.1 ++ [r.2.1]).take (r.2.2.2 - 1)) := by
    rw [← hwc]
    exact hmin _ (getD_mem hlc)
  rw [hwc, hwa]
  obtain ⟨hB, hS⟩ := boundary_of_suffix (hfree r.1) hz (List.drop_suffix _ _)
  refine ⟨hy, w r.1 ++ [r.2.1], hB, hS, ?_, List.take_prefix _ _, ?_⟩
  · rw [List.length_drop]
    omega
  · exact Nat.lt_of_le_of_lt (List.length_take_le _ _) h3

/-- The pass over all boundary pairs: no boundary word exceeds the `g` of its label (the upper half of `Greatest`). -/
theorem adv_le {t : RTrie} {T : LabelDictionary.Trie} {gs ls : List ℕ} {tt : TTree} {E : List (Word × Word)}
    (ha : annChk t T.words gs ls 0 = true) (hE : ∀ L z, (L, z) ∈ E ↔ Boundary3 L ∧ ShortestSuffix3 L z)
    (hd : E.all (domRow t tt) = true) {n : ℕ} (hn : n < T.words.length) {x : ℕ}
    (hx : Adv (T.words.getD n []) x) : x ≤ gs.getD n 0 := by
  obtain ⟨B, hB, hS, rfl⟩ := hx
  have hrow := List.all_eq_true.mp hd _ ((hE B _).mpr ⟨hB, hS⟩)
  obtain ⟨a, hfa, hle, -⟩ := domRow_sound hrow
  have hf := annChk_find T.words gs ls 0 ha n hn
  rw [Nat.zero_add, hfa] at hf
  rw [Option.some.inj hf] at hle
  exact hle

/-- The pass over all boundary pairs: every transition triple of two labels is in the table. -/
theorem triple_mem {t : RTrie} {T : LabelDictionary.Trie} {gs ls : List ℕ} {tt : TTree} {E : List (Word × Word)}
    (ha : annChk t T.words gs ls 0 = true) (hE : ∀ L z, (L, z) ∈ E ↔ Boundary3 L ∧ ShortestSuffix3 L z)
    (hd : E.all (domRow t tt) = true) {a b : ℕ} (hia : a < T.words.length) (hib : b < T.words.length) {lam : ℕ}
    (h : Triple (T.words.getD a []) (T.words.getD b []) lam) : (a, b, lam) ∈ tt.cont := by
  obtain ⟨hy, B, hB, hS, rfl, hpre, hlen⟩ := h
  have hrow := List.all_eq_true.mp hd _ ((hE B _).mpr ⟨hB, hS⟩)
  obtain ⟨q, hfq, -, hall⟩ := domRow_sound hrow
  have hfb := annChk_find T.words gs ls 0 ha b hib
  rw [Nat.zero_add, hfq] at hfb
  have hqb : q = (b, gs.getD b 0, ls.getD b 0) := Option.some.inj hfb
  have hfa := annChk_find T.words gs ls 0 ha a hia
  rw [Nat.zero_add] at hfa
  obtain ⟨c, y', hcy⟩ : ∃ c y', T.words.getD a [] = c :: y' := by
    cases hc : T.words.getD a [] with
    | nil => exact absurd hc (instance_nonempty hy.1)
    | cons c y' => exact ⟨c, y', rfl⟩
  rw [hcy] at hfa hpre hlen
  have hp : y' <+: B.dropLast :=
    List.prefix_of_prefix_length_le hpre (List.dropLast_prefix B) (by rw [List.length_dropLast]; simp only [List.tail_cons] at hlen ⊢; omega)
  have hmem := hall _ (collect_complete hfa hp)
  rw [hqb] at hmem
  exact tmem_sound hmem

/-- The pass over all free words: no free word extends the tail of a label beyond the `tail` of the table. -/
theorem tail_le {t : RTrie} {T : LabelDictionary.Trie} {gs ls : List ℕ} {w : ℕ → Word} {N : ℕ}
    (ha : annChk t T.words gs ls 0 = true) (hmin : ∀ z ∈ T.words, FactorMinimal3 z)
    (hF : ∀ v, Free 3 v ↔ v ∈ (List.range N).map w)
    (hl : (List.range' 0 N).all (fun k => tailRow t (w k)) = true)
    {n : ℕ} (hn : n < T.words.length) {x : ℕ} (hx : TailLen (T.words.getD n []) x) : x ≤ ls.getD n 0 := by
  obtain ⟨u, hu, hpre, rfl⟩ := hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ((hF u).mp hu)
  have hrow : tailRow t (w k) = true :=
    List.all_eq_true.mp hl k (List.mem_range'_1.mpr ⟨Nat.zero_le k, by rw [Nat.zero_add]; exact List.mem_range.mp hk⟩)
  have hf := annChk_find T.words gs ls 0 ha n hn
  rw [Nat.zero_add] at hf
  have hz := hmin _ (getD_mem hn)
  obtain ⟨c, y', hcy⟩ : ∃ c y', T.words.getD n [] = c :: y' := by
    cases hc : T.words.getD n [] with
    | nil => exact absurd hc (instance_nonempty hz.1)
    | cons c y' => exact ⟨c, y', rfl⟩
  rw [hcy] at hf hpre
  exact tailRow_sound hrow _ (collect_complete hf hpre)

/-- The table of triples holds no repetition after the ranks are replaced by the labels. -/
theorem map_nodup {T : LabelDictionary.Trie} {l : List (ℕ × ℕ × ℕ)} (hT : T.words.Nodup) (hl : l.Nodup)
    (hb : ∀ x ∈ l, x.1 < T.words.length ∧ x.2.1 < T.words.length) :
    (l.map fun x => (T.words.getD x.1 [], T.words.getD x.2.1 [], x.2.2)).Nodup := by
  refine List.Nodup.map_on (fun x hx y hy he => ?_) hl
  obtain ⟨hx1, hx2⟩ := hb x hx
  obtain ⟨hy1, hy2⟩ := hb y hy
  simp only [Prod.mk.injEq] at he
  obtain ⟨e1, e2, e3⟩ := he
  rw [LabelDictionary.getD_of_lt hx1, LabelDictionary.getD_of_lt hy1, hT.getElem_inj_iff] at e1
  rw [LabelDictionary.getD_of_lt hx2, LabelDictionary.getD_of_lt hy2, hT.getElem_inj_iff] at e2
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  simp only at e1 e2 e3
  subst e1
  subst e2
  subst e3
  rfl
end Zimin.F42.LabelTables

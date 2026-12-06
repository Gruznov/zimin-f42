import Zimin.F42.SuffixTest.ShortCircuit

namespace Zimin.F42.Z3Core
open Words

theorem proper_suffix_tail {z w : Word} (h : z <:+ w) (hne : z ≠ w) :
    z <:+ w.tail := by
  rcases h with ⟨a, rfl⟩
  cases a with
  | nil => simp at hne
  | cons b a => exact ⟨a, rfl⟩

theorem free_of_prefix_tail {u : Word} {b : Bool} (hu : Free 3 u)
    (ht : Free 3 (u ++ [b]).tail) (hw : ¬ Instance 3 (u ++ [b])) :
    Free 3 (u ++ [b]) := by
  apply (free_extension_iff hu b).mpr
  rintro ⟨z, hs, hz⟩
  by_cases he : z = u ++ [b]
  · exact hw (he ▸ hz)
  · exact ht ⟨z, hz, (factor_iff_infix _ _).mpr (proper_suffix_tail hs he).isInfix⟩

theorem instance_false (w : Word) :
    checkInstance 3 w = false ↔ ¬ Instance 3 w := by
  rw [← checkInstance_iff]
  cases checkInstance 3 w <;> simp

theorem root_free : Free 3 [] := free_nil

theorem singleton_free (b : Bool) : Free 3 [b] := by
  apply free_of_prefix_tail (u := []) free_nil (by simpa using free_nil)
  apply (instance_false _).mp
  cases b <;> decide

/-- The node check. For a row `i` with a parent `p` and a letter `b`: `p < i`, and the word of the row `i` is the word
of the row `p` followed by `b`; `tails i = some t` with `t < i`, and the row `t` has the word of the row `i` without its
first letter; and the word is not an instance of Z₃. For a row without a parent: `tails i = none`, `i = 0` and the word
is empty. Every other combination fails. The reference `tails` is kept outside `Row`. The parent check `checkParent` of
`Certificate.lean` does not read `tails`; for a row with a free word it follows from `node` (`checkParent_of_node`). -/
def node {n : ℕ} (rows : Fin n → Row n) (tails : Fin n → Option (Fin n))
    (i : Fin n) : Bool :=
  match (rows i).parent, tails i with
  | none, none => decide (i.val = 0 ∧ (rows i).word = [])
  | some (p, b), some t =>
      decide (p.val < i.val ∧ (rows i).word = (rows p).word ++ [b] ∧
        t.val < i.val ∧ (rows t).word = (rows i).word.tail) &&
        !checkInstance 3 (rows i).word
  | _, _ => false

def coverage {n : ℕ} (ids : List (Fin n)) : Bool := decide (ids = List.finRange n)
def nodeChecks {n : ℕ} (rows : Fin n → Row n) (tails : Fin n → Option (Fin n))
    (ids : List (Fin n)) : Bool := ids.all (node rows tails)
def parentsPass {n : ℕ} (rows : Fin n → Row n) (tails : Fin n → Option (Fin n))
    (ids : List (Fin n)) : Bool := coverage ids && nodeChecks rows tails ids
def parentChecks {n : ℕ} (rows : Fin n → Row n) (ids : List (Fin n)) : Bool :=
  ids.all (checkParent rows)
def parentChecksPass {n : ℕ} (rows : Fin n → Row n) (ids : List (Fin n)) : Bool :=
  coverage ids && parentChecks rows ids
def branchesPass {n : ℕ} (rows : Fin n → Row n) (ids : List (Fin n)) : Bool :=
  ids.all fun i => SuffixTest.ShortCircuit.branch rows (rows i).word false (rows i).zero &&
    SuffixTest.ShortCircuit.branch rows (rows i).word true (rows i).one

theorem coverage_mem {n : ℕ} {ids : List (Fin n)} (h : coverage ids = true)
    (i : Fin n) : i ∈ ids := by
  have he : ids = List.finRange n := of_decide_eq_true h
  rw [he]; simp

theorem node_spec {n : ℕ} {rows : Fin n → Row n} {tails : Fin n → Option (Fin n)}
    {i : Fin n} (h : node rows tails i = true) :
    (rows i).word = [] ∨ ∃ p b t, p.val < i.val ∧
      (rows i).word = (rows p).word ++ [b] ∧ t.val < i.val ∧
      (rows t).word = (rows i).word.tail ∧ ¬ Instance 3 (rows i).word := by
  cases hp : (rows i).parent with
  | none =>
    cases ht : tails i with
    | none =>
      have hh : i.val = 0 ∧ (rows i).word = [] := by simpa [node, hp, ht] using h
      exact Or.inl hh.2
    | some t => simp [node, hp, ht] at h
  | some pb =>
    rcases pb with ⟨p, b⟩
    cases ht : tails i with
    | none => simp [node, hp, ht] at h
    | some t =>
      have hh : (p.val < i.val ∧ (rows i).word = (rows p).word ++ [b] ∧
          t.val < i.val ∧ (rows t).word = (rows i).word.tail) ∧
          checkInstance 3 (rows i).word = false := by simpa [node, hp, ht] using h
      exact Or.inr ⟨p, b, t, hh.1.1, hh.1.2.1, hh.1.2.2.1,
        hh.1.2.2.2, (instance_false _).mp hh.2⟩

theorem nodes_free {n : ℕ} {rows : Fin n → Row n} {tails : Fin n → Option (Fin n)}
    (h : ∀ i, node rows tails i = true) : ∀ i, Free 3 (rows i).word := by
  have all : ∀ k, ∀ i : Fin n, i.val = k → Free 3 (rows i).word := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hik
      rcases node_spec (h i) with he | ⟨p, b, t, hp, he, ht, htail, hn⟩
      · rw [he]; exact free_nil
      · have hu := ih p.val (by omega) p rfl
        have hf := ih t.val (by omega) t rfl
        rw [htail, he] at hf
        rw [he] at hn ⊢
        exact free_of_prefix_tail hu hf hn
  exact fun i => all i.val i rfl

theorem suffix_false_of_free {w : Word} (h : Free 3 w) : checkSuffix w = false := by
  have hn : ¬ checkSuffix w = true := by
    intro hc
    obtain ⟨z, hs, hz⟩ := (checkSuffix_iff w).mp hc
    exact h ⟨z, hz, (factor_iff_infix _ _).mpr hs.isInfix⟩
  cases he : checkSuffix w <;> simp_all

theorem checkParent_of_node {n : ℕ} {rows : Fin n → Row n} {tails : Fin n → Option (Fin n)}
    {i : Fin n} (h : node rows tails i = true) (hf : Free 3 (rows i).word) :
    checkParent rows i = true := by
  cases hp : (rows i).parent with
  | none =>
    cases ht : tails i with
    | none => simpa [node, checkParent, hp, ht] using h
    | some t => simp [node, hp, ht] at h
  | some pb =>
    rcases pb with ⟨p, b⟩
    cases ht : tails i with
    | none => simp [node, hp, ht] at h
    | some t =>
      have hh : (p.val < i.val ∧ (rows i).word = (rows p).word ++ [b] ∧
          t.val < i.val ∧ (rows t).word = (rows i).word.tail) ∧
          checkInstance 3 (rows i).word = false := by simpa [node, hp, ht] using h
      have hc : checkSuffix ((rows p).word ++ [b]) = false := by
        rw [← hh.1.2.1]
        exact suffix_false_of_free hf
      simp [checkParent, hp, hh.1.1, hh.1.2.1, hc]

theorem parents_nodes {n : ℕ} {rows : Fin n → Row n} {tails : Fin n → Option (Fin n)}
    {ids : List (Fin n)} (h : parentsPass rows tails ids = true) :
    ∀ i, node rows tails i = true := by
  have hh := Bool.and_eq_true_iff.mp h
  exact fun i => (List.all_eq_true.mp hh.2) i (coverage_mem hh.1 i)

theorem parents_free {n : ℕ} {rows : Fin n → Row n} {tails : Fin n → Option (Fin n)}
    {ids : List (Fin n)} (h : parentsPass rows tails ids = true) :
    ∀ i, Free 3 (rows i).word := nodes_free (parents_nodes h)

theorem parentChecksPass_of_parentsPass {n : ℕ} {rows : Fin n → Row n} {tails : Fin n → Option (Fin n)}
    {ids : List (Fin n)} (h : parentsPass rows tails ids = true) :
    parentChecksPass rows ids = true := by
  refine Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp h).1, ?_⟩
  exact List.all_eq_true.mpr fun i _ => checkParent_of_node (parents_nodes h i) (parents_free h i)

theorem checkParent_of_pass {n : ℕ} {rows : Fin n → Row n} {ids : List (Fin n)}
    (h : parentChecksPass rows ids = true) : ∀ i, checkParent rows i = true := by
  have hh := Bool.and_eq_true_iff.mp h
  exact fun i => (List.all_eq_true.mp hh.2) i (coverage_mem hh.1 i)

theorem free_of_parentChecksPass {n : ℕ} {rows : Fin n → Row n} {ids : List (Fin n)}
    (h : parentChecksPass rows ids = true) : ∀ i, Free 3 (rows i).word :=
  parents_sound (checkParent_of_pass h)

theorem checkRows_of_parentChecks {n : ℕ} {rows : Fin n → Row n} {all selected : List (Fin n)}
    (hp : parentChecksPass rows all = true) (hb : branchesPass rows selected = true) :
    checkRows rows selected = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hbranches := List.all_eq_true.mp hb i hi
  simpa only [checkRow, Bool.and_eq_true, SuffixTest.ShortCircuit.branch_eq] using
    And.intro (And.intro (checkParent_of_pass hp i) (Bool.and_eq_true_iff.mp hbranches).1)
      (Bool.and_eq_true_iff.mp hbranches).2

theorem checked {n : ℕ} {rows : Fin n → Row n} {tails : Fin n → Option (Fin n)}
    {all selected : List (Fin n)} (hp : parentsPass rows tails all = true)
    (hb : branchesPass rows selected = true) : checkRows rows selected = true :=
  checkRows_of_parentChecks (parentChecksPass_of_parentsPass hp) hb

theorem nodeChecks_append {n : ℕ} (rows : Fin n → Row n)
    (tails : Fin n → Option (Fin n)) (a b : List (Fin n)) :
    nodeChecks rows tails (a ++ b) = true ↔
      nodeChecks rows tails a = true ∧ nodeChecks rows tails b = true := by
  simp [nodeChecks]

theorem parentChecks_append {n : ℕ} (rows : Fin n → Row n) (a b : List (Fin n)) :
    parentChecks rows (a ++ b) = true ↔ parentChecks rows a = true ∧ parentChecks rows b = true := by
  simp [parentChecks]

theorem branches_append {n : ℕ} (rows : Fin n → Row n) (a b : List (Fin n)) :
    branchesPass rows (a ++ b) = true ↔ branchesPass rows a = true ∧ branchesPass rows b = true := by
  simp [branchesPass]

end Zimin.F42.Z3Core

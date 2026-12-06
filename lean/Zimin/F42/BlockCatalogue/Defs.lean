import Zimin.F42.BlockWalks.WordPath
import Zimin.F42.LabelGraph.Basic

/-!
# BlockCatalogue: the numeric search of block walks

The labels are numbered by a parameter `N : Numbering`. The search works on ranks only and carries no data: the first
returns with their loops `rt`, the capacities `kt` and the lengths `len` are arguments, by rank. Their consistency with
`N` is a premise of the theorems about the search (`RetCompleteOn`, and equalities of `κ` and of the lengths), never a
property of the search.

The search mirrors the automaton (Definitions 4.11–4.13) and the search of Lemma 4.15:
* `nCands`: the roles (R1)–(R4) at an arrival state, the final role first, then the open roles of the table;
* `nOK`: (W1)–(W5) for `P ++ [s]`, by the counts of `P` at the label of `s` (the conditions for the other labels and
  indices are those of `P`, kept by the search);
* `nChildren`: the forced transition from the head of the last departure queue, then the candidates that keep (W1)–(W5);
* `nTree`, `nNodes`: the search tree from the roots `Arr(t; (); 0)`, by structural recursion on a depth reserve;
* `nTracesOn`: the traces (roles and record) of the finished nodes, if the search stays in the ranks `A`.

All checks are boolean functions by structural recursion, so that the kernel evaluates them directly.

A trace is the role sequence of a walk with its record: the rank of the exit label, the sorted ranks of its labels
without repetitions, and its internal advance. Traces are counted before the projection to keys: two
walks may share a key and an advance. `nAgg` keeps one record per key with the largest advance; weights are integers,
as `Row.weight` in `LabelGraph`.
-/

namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42 Zimin.F42.BlockWalks Zimin.F42.LabelGraph

/-! ## The numbering and the encodings -/

/-- A numbering of the 3502 labels. The canonical one is that of the dictionary
(`lab i = labels.getD i []`, `rk = res`); statements about the fixed tables are about it. -/
structure Numbering where
  lab : ℕ → Word
  rk : Word → ℕ
  rk_lt : ∀ z, FactorMinimal3 z → rk z < 3502
  lab_rk : ∀ z, FactorMinimal3 z → lab (rk z) = z
  rk_lab : ∀ i, i < 3502 → rk (lab i) = i
  lab_minimal : ∀ i, i < 3502 → FactorMinimal3 (lab i)

/-- A triple in ranks: source, target, advance. -/
abbrev NTri := ℕ × ℕ × ℕ

/-- A queue in ranks: flagged triples in ranks. -/
abbrev NQueue := List (NTri × Bool)

/-- A step in ranks: arrival label, arrival queue and flag, role, departure queue. -/
structure NStep where
  w : ℕ
  rho : NQueue
  f : Bool
  role : Role
  sigma : NQueue
  deriving DecidableEq

section enc
variable (N : Numbering)

def encT (t : Tri) : NTri := (N.rk t.1, N.rk t.2.1, t.2.2)
def encQ (q : Queue) : NQueue := q.map fun e => (encT N e.1, e.2)
def encS (s : Step) : NStep := ⟨N.rk s.w, encQ N s.rho, s.f, s.role, encQ N s.sigma⟩

end enc

/-! ## Queues in ranks -/

/-- The merge `q ⊔ q'` (as `merge` in `BlockWalks`). -/
def nMerge : NQueue → NQueue → NQueue
  | (t, f) :: q, (_, f') :: q' => (t, f || f') :: nMerge q q'
  | [], q' => q'
  | q, [] => q

/-- `L̄oop` in ranks (as `flagLast` in `BlockWalks`). -/
def nFlagLast (T : List NTri) : NQueue :=
  T.dropLast.map (fun t => (t, false)) ++ T.getLast?.toList.map (fun t => (t, true))

/-- No triple of `ρ` leads to `z` (the final role). -/
def noTo (z : ℕ) (ρ : NQueue) : Bool := ρ.all fun e => decide (e.1.2.1 ≠ z)

/-- (R1): no triple of `ρ` with flag `1` leads to `z`. -/
def noFlagTo (z : ℕ) (ρ : NQueue) : Bool := ρ.all fun e => !e.2 || decide (e.1.2.1 ≠ z)

/-- (R2): the triples of the two queues coincide on their common positions. -/
def agreeB : NQueue → NQueue → Bool
  | (t, _) :: q, (t', _) :: q' => decide (t = t') && agreeB q q'
  | _, _ => true

/-- (R3): the first triple of `ρ` leading to `z`, if any, is at position `n` (index `n - 1`). -/
def r3B (z : ℕ) : NQueue → ℕ → Bool
  | [], _ => true
  | e :: ρ, n => if e.1.2.1 = z then decide (n = 1) else r3B z ρ (n - 1)

/-! ## The search -/

/-- The candidate steps at the arrival state `Arr(z; ρ; f)`: the final role if no triple of `ρ` leads to `z`; for each
pair `(d, T)` of the table of `z`, the open role `d` if (R1)–(R4) hold, with departure queue `ρ ⊔ L̄oop`. -/
def nCands (rt : ℕ → List (ℕ × List NTri)) (kt : ℕ → ℕ) (z : ℕ) (ρ : NQueue) (f : Bool) : List NStep :=
  (if noTo z ρ then [⟨z, ρ, f, .final, ρ⟩] else []) ++
    (rt z).filterMap fun p =>
      if noFlagTo z ρ && agreeB ρ (nFlagLast p.2) && r3B z ρ p.2.length && !(f && decide (kt z = 2))
      then some ⟨z, ρ, f, .opn p.1, nMerge ρ (nFlagLast p.2)⟩ else none

/-- (W1)–(W5) for `P ++ [s]` at the label of `s`, from the steps `ws` of `P` with that label: (W1) the flag says whether
the label occurred before; (W2) at most `κ` arrivals; (W3) at most one final role; (W4) at most `κ - 1` open roles;
(W5) the distances sum to at most the length. -/
def nOKw (kt len : ℕ → ℕ) (ws : List NStep) (s : NStep) : Bool :=
  decide (s.f = !ws.isEmpty) && decide (ws.length + 1 ≤ kt s.w) &&
    (s.role.isOpen || ws.all fun t => t.role.isOpen) &&
    (!s.role.isOpen || decide ((ws.filter fun t => t.role.isOpen).length + 1 ≤ kt s.w - 1)) &&
    decide ((ws.map fun t => t.role.dist).sum + s.role.dist ≤ len s.w)

/-- The step `s` may extend the node `P`. -/
def nOK (kt len : ℕ → ℕ) (P : List NStep) (s : NStep) : Bool := nOKw kt len (P.filter fun t => decide (t.w = s.w)) s

/-- The children of a node: the forced transition from the head of its last departure queue, then the candidates at the
reached arrival state that keep (W1)–(W5). A finished node has no children. -/
def nChildren (rt : ℕ → List (ℕ × List NTri)) (kt len : ℕ → ℕ) (P : List NStep) : List NStep :=
  match P.getLast? with
  | some s =>
    match s.sigma with
    | (t, φ) :: ρ' => (nCands rt kt t.2.1 ρ' φ).filter (nOK kt len P)
    | [] => []
  | none => []

/-- The node `P` and its descendants, to a depth reserve `n`. -/
def nTree (rt : ℕ → List (ℕ × List NTri)) (kt len : ℕ → ℕ) : ℕ → List NStep → List (List NStep)
  | 0, _ => []
  | n + 1, P => P :: (nChildren rt kt len P).flatMap fun s => nTree rt kt len n (P ++ [s])

/-- The roots: the candidates at `Arr(t; (); 0)` keeping (W1)–(W5). -/
def nRoots (rt : ℕ → List (ℕ × List NTri)) (kt len : ℕ → ℕ) (t : ℕ) : List NStep :=
  (nCands rt kt t [] false).filter (nOK kt len [])

/-- All nodes of the search from `t`, to the depth reserve `fuel`. -/
def nNodes (rt : ℕ → List (ℕ × List NTri)) (kt len : ℕ → ℕ) (fuel t : ℕ) : List (List NStep) :=
  (nRoots rt kt len t).flatMap fun s => nTree rt kt len fuel [s]

/-! ## Traces -/

/-- Insertion into a sorted list without repetitions. -/
def insSet (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => if a < b then a :: b :: l else if a = b then b :: l else b :: insSet a l

/-- The sorted list of the distinct elements of `l`. -/
def nSet (l : List ℕ) : List ℕ := l.foldr insSet []

/-- A trace: roles, rank of the exit label, sorted ranks of the labels, internal advance. -/
abbrev Trace := List Role × ℕ × List ℕ × ℕ

/-- The internal advance of a node: the advances of the forced transitions leaving all steps but the last. -/
def nAdv (P : List NStep) : ℕ := (P.dropLast.map fun s => (s.sigma.head?.map fun e => e.1.2.2).getD 0).sum

def nRec (P : List NStep) : Trace := (P.map NStep.role, (P.getLast?.map NStep.w).getD 0, nSet (P.map NStep.w), nAdv P)

/-- A finished node: its last departure queue is empty. -/
def isDone (P : List NStep) : Bool :=
  match P.getLast? with
  | some s => s.sigma.isEmpty
  | none => false

/-- The forced transition leaving the node, if any, reaches a rank of `A`. -/
def nClosed (A : List ℕ) (P : List NStep) : Bool :=
  match P.getLast? with
  | some s =>
    match s.sigma with
    | (t, _) :: _ => decide (t.2.1 ∈ A)
    | [] => true
  | none => true

/-- One pass over the nodes: `none` if a node leaves `A`, otherwise the traces of the finished nodes. -/
def nScan (A : List ℕ) : List (List NStep) → Option (List Trace)
  | [] => some []
  | P :: Ps => if nClosed A P then (nScan A Ps).map fun r => if isDone P then nRec P :: r else r else none

/-- The traces of the block walks from `t` on the tables `rt`, `kt`, `len` given on the ranks `A`: `none` unless `t` is
in `A`, `A` has no repetitions, and every forced transition of the search reaches a rank of `A`. The depth reserve is
`∑_{i ∈ A} kt i + 1`, enough by (W2) (`kept_length_le`). -/
def nTracesOn (A : List ℕ) (rt : ℕ → List (ℕ × List NTri)) (kt len : ℕ → ℕ) (t : ℕ) : Option (List Trace) :=
  if decide (t ∈ A) && decide A.Nodup then nScan A (nNodes rt kt len ((A.map kt).sum + 1) t) else none

/-- The trace of a walk in the numbering `N`. -/
def traceOf (N : Numbering) (W : List Step) : Trace := nRec (W.map (encS N))

/-! ## Largest advance per key -/

/-- The key of a record: exit rank and labels. -/
def rkey (e : ℕ × List ℕ × ℕ) : ℕ × List ℕ := (e.1, e.2.1)

/-- Update of the list of records by one record: the largest advance for its key. -/
def aggUpd (w : ℕ × List ℕ × ℕ) : List (ℕ × List ℕ × ℕ) → List (ℕ × List ℕ × ℕ)
  | [] => [w]
  | e :: es => if rkey e = rkey w then (e.1, e.2.1, max e.2.2 w.2.2) :: es else e :: aggUpd w es

def aggU (ws : List (ℕ × List ℕ × ℕ)) : List (ℕ × List ℕ × ℕ) := ws.foldr aggUpd []

/-- The lexicographic order of lists of ranks (a proper prefix first). -/
def lexLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, b :: l' => decide (a < b) || (decide (a = b) && lexLe l l')

/-- The order of keys: exit rank, then labels. -/
def keyLe (e e' : ℕ × List ℕ × ℕ) : Bool := decide (e.1 < e'.1) || (decide (e.1 = e'.1) && lexLe e.2.1 e'.2.1)

def aggIns (e : ℕ × List ℕ × ℕ) : List (ℕ × List ℕ × ℕ) → List (ℕ × List ℕ × ℕ)
  | [] => [e]
  | e' :: l => if keyLe e e' then e :: e' :: l else e' :: aggIns e l

def aggSort (l : List (ℕ × List ℕ × ℕ)) : List (ℕ × List ℕ × ℕ) := l.foldr aggIns []

/-- One record per key (exit rank, labels) with the largest advance, sorted by key; the weight is an integer. -/
def nAgg (ws : List (ℕ × List ℕ × ℕ)) : List (ℕ × List ℕ × ℤ) :=
  (aggSort (aggU ws)).map fun e => (e.1, e.2.1, (e.2.2 : ℤ))

/-! ## Rows and keys -/

/-- A row of the weighted graph (`Row` in `LabelGraph`) as a record: exit rank, labels, weight. -/
def rowView (r : Row) : ℕ × List ℕ × ℤ := (r.dst - 3502, r.labels, r.weight)

/-- The row `r` carries the key `k` in the numbering `N`: entry, exit and label set agree. -/
def RowKey (N : Numbering) (r : Row) (k : Word × Option Word × (Word → Prop)) : Prop :=
  k.1 = N.lab r.src ∧ k.2.1 = some (N.lab (r.dst - 3502)) ∧ ∀ u, k.2.2 u ↔ ∃ i ∈ r.labels, N.lab i = u

/-- The table `rt` holds every first return of the labels of ranks `A`, with its loop in ranks. -/
def RetCompleteOn (N : Numbering) (A : List ℕ) (rt : ℕ → List (ℕ × List NTri)) : Prop :=
  ∀ i ∈ A, ∀ d T, Ret (N.lab i) d → IsLoop (N.lab i) d T → (d, T.map (encT N)) ∈ rt i

/-- The kernel check of an entry: the search stays in `A`, its largest advances per key are the rows (weights in `ℤ`),
and every row has source `t`. -/
def checkOn (A : List ℕ) (rt : ℕ → List (ℕ × List NTri)) (kt len : ℕ → ℕ) (t : ℕ) (rows : List Row) : Bool :=
  match nTracesOn A rt kt len t with
  | some trs => decide (nAgg (trs.map (·.2)) = rows.map rowView) && rows.all fun r => decide (r.src = t)
  | none => false

/-- The count, the distinctness of the role sequences and the largest length of the traces of an entry. -/
def traceStats (trs : List Trace) : ℕ × Bool × ℕ :=
  (trs.length, decide (trs.map (·.1)).Nodup, (trs.map (·.1.length)).foldr max 0)

/-- `checkOn` and the statistics of the traces, from one evaluation of the search. -/
def checkFull (A : List ℕ) (rt : ℕ → List (ℕ × List NTri)) (kt len : ℕ → ℕ) (t : ℕ) (rows : List Row)
    (st : ℕ × Bool × ℕ) : Bool :=
  match nTracesOn A rt kt len t with
  | some trs => decide (nAgg (trs.map (·.2)) = rows.map rowView) && rows.all (fun r => decide (r.src = t)) &&
      decide (traceStats trs = st)
  | none => false

end Zimin.F42.BlockCatalogue

import Zimin.F42.BlockWalks.Automaton

/-!
# Blocks are block walks (paper, Theorem 4.16)

Positions are from `0`, as in `Blocks` and `Queues`: the paper's block `C = {c + 1, …, c'}` is the list of positions
`c, …, c' - 1` between consecutive cut points `c < c'`, and the paper's `Arr_m`, `Dep_m` and role of link `m` are those
of the position `m - 1` (`stepOf`). The walk of the block is the list of the steps of its positions (`blockWalk`).

The capacity enters only as an upper bound: the theorem holds for every `κ` with `|D| ≤ κ(z)` for every label `z` and
every set `D` of Definition 3.10 (`CapSet z D`), in particular for the capacity itself.
-/

namespace Zimin.F42.BlockWalks
open Words

/-- The label of position `m`. -/
def lab (L : List Link) (m : ℕ) : Word := (L[m]?.map Link.z).getD []

/-- The start of position `m`. -/
def sAt (L : List Link) (m : ℕ) : ℕ := (L[m]?.map Link.s).getD 0

/-- The advance of position `m`. -/
def advAt (L : List Link) (m : ℕ) : ℕ := (L[m]?.map Link.adv).getD 0

/-- The role of position `m`: final if the link is final, open with distance `d_m = s_{nxt(m)} - s_m` if it is open. -/
def roleOf (L : List Link) (m : ℕ) : Role :=
  match nxt L m with
  | none => .final
  | some j => .opn (sAt L j - sAt L m)

/-- The step of position `m`: `Arr(z_m; ρ_m; f_m)`, the role of `m`, `Dep(z_m; σ_m)`. -/
def stepOf (L : List Link) (m : ℕ) : Step := ⟨lab L m, arrQ L m, arrFlag L m, roleOf L m, depQ L m⟩

/-- The walk of the block of positions `c, …, c' - 1`. -/
def blockWalk (L : List Link) (c c' : ℕ) : List Step := (List.range' c (c' - c)).map (stepOf L)

theorem lab_eq {L : List Link} {m : ℕ} (hm : m < L.length) : lab L m = L[m].z := by
  simp [lab, List.getElem?_eq_getElem hm]

theorem sAt_eq {L : List Link} {m : ℕ} (hm : m < L.length) : sAt L m = L[m].s := by
  simp [sAt, List.getElem?_eq_getElem hm]

theorem advAt_eq {L : List Link} {m : ℕ} (hm : m < L.length) : advAt L m = L[m].adv := by
  simp [advAt, List.getElem?_eq_getElem hm]

theorem tau_lab (L : List Link) (k : ℕ) : tau L k = (lab L (k - 1), lab L k, advAt L k) := rfl

/-! ## Queues of positions -/

theorem take_range' (a n k : ℕ) : (List.range' a n).take k = List.range' a (min k n) := by
  apply List.ext_getElem?; intro i
  rw [List.getElem?_take]
  by_cases hi : i < k
  · rw [if_pos hi]
    by_cases hin : i < n
    · rw [List.getElem?_range' hin, List.getElem?_range' (by omega)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · rw [if_neg hi, List.getElem?_eq_none (by simp; omega)]

/-- The triples of positions `a, …, a + n - 1`, flagged by `F`, form a queue with source the label of `a - 1`. -/
theorem tauQ_queueAt {W : Word} {L : List Link} (h : IsScan W L) (F : ℕ → Bool) {a n : ℕ} (ha : 1 ≤ a)
    (hn : a + n ≤ L.length) : QueueAt (lab L (a - 1)) ((List.range' a n).map fun k => (tau L k, F k)) := by
  refine ⟨⟨fun e he => ?_, fun i hi => ?_⟩, fun e he => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    rw [List.mem_range'_1] at hk
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have := scan_triples h i (by omega)
    simp only [tau_lab, Nat.add_sub_cancel, lab_eq (show i < L.length by omega), lab_eq (show i + 1 < L.length by omega),
      advAt_eq (show i + 1 < L.length by omega)]
    exact this
  · simp only [List.length_map, List.length_range'] at hi
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul, tau_lab]
    rw [show a + (i + 1) - 1 = a + i by omega]
  · cases n with
    | zero => simp at he
    | succ n =>
      rw [List.range'_succ, List.map_cons, List.head?_cons] at he
      cases he; rfl

theorem arrQ_eq (L : List Link) (m : ℕ) :
    arrQ L m = (List.range' (m + 1) (J L m - (m + 1))).map fun k => (tau L k, prvBefore L k m) := rfl

theorem depQ_eq (L : List Link) (m : ℕ) :
    depQ L m = (List.range' (m + 1) (J L (m + 1) - (m + 1))).map fun k => (tau L k, prvBefore L k (m + 1)) := rfl

theorem J_succ (L : List Link) (m : ℕ) :
    J L (m + 1) = max (m + 1) (max (J L m) (((nxt L m).map (· + 1)).getD 0)) := rfl

/-- The states of a position: its label is in `𝒵`, its queues are queues with that source. -/
theorem stepOf_states {W : Word} {L : List Link} (h : IsScan W L) {m : ℕ} (hm : m < L.length) :
    FactorMinimal3 (lab L m) ∧ QueueAt (lab L m) (arrQ L m) ∧ QueueAt (lab L m) (depQ L m) := by
  have hJ := J_le_length (L := L) (m := m) (by omega)
  have hJ' := J_le_length (L := L) (m := m + 1) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [lab_eq hm]; exact (scan_links h _ (List.getElem_mem hm)).2.2.1
  · have := tauQ_queueAt h (fun k => prvBefore L k m) (a := m + 1) (n := J L m - (m + 1)) (by omega) (by omega)
    simpa using this
  · have := tauQ_queueAt h (fun k => prvBefore L k (m + 1)) (a := m + 1) (n := J L (m + 1) - (m + 1)) (by omega)
      (by omega)
    simpa using this

/-! ## Roles -/

theorem prvBefore_succ_of_final {L : List Link} {m k : ℕ} (hn : nxt L m = none) :
    prvBefore L k (m + 1) = prvBefore L k m := by
  unfold prvBefore
  cases hp : prv L k with
  | none => rfl
  | some i =>
    have hi : i ≠ m := by
      rintro rfl; rw [prv_eq_some_iff.mp hp] at hn; cases hn
    simp only [decide_eq_decide]; omega

/-- A final link: the final role is allowed and leads from `Arr_m` to `Dep_m`. -/
theorem final_roleOK {L : List Link} {κ : Word → ℕ} {m : ℕ} (hm : m < L.length) (hn : nxt L m = none) :
    RoleOK κ (lab L m) (arrQ L m) (arrFlag L m) .final (depQ L m) := by
  have hJm := (J_spec L m).2.1
  refine ⟨fun e he => ?_, ?_⟩
  · rw [arrQ_eq] at he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    rw [List.mem_range'_1] at hk
    have hkL : k < L.length := by have := J_le_length (L := L) (m := m) (by omega); omega
    simp only [tau_lab, lab_eq hkL, lab_eq hm]
    exact (nxt_eq_none_iff hm).mp hn k (by omega) hkL
  · have hJ : J L (m + 1) - (m + 1) = J L m - (m + 1) := by
      have := J_succ L m; rw [hn] at this; simp at this; omega
    rw [depQ_eq, arrQ_eq, hJ]
    apply List.map_congr_left
    intro k _
    rw [prvBefore_succ_of_final hn]

theorem chainTriples_tau {L : List Link} {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    chainTriples L[i].z ((L.drop (i + 1)).take (j - i)) = (List.range' (i + 1) (j - i)).map (tau L) := by
  obtain ⟨hlen, hspec⟩ := forced_triples_spec (L := L) hij hj
  apply List.ext_getElem?; intro t
  by_cases ht : t < j - i
  · rw [hspec t ht, List.getElem?_map, List.getElem?_range' ht, Option.map_some', Nat.one_mul, tau_lab,
      show i + 1 + t - 1 = i + t by omega, show i + 1 + t = i + t + 1 by omega,
      lab_eq (show i + t < L.length by omega), lab_eq (show i + t + 1 < L.length by omega),
      advAt_eq (show i + t + 1 < L.length by omega)]
  · rw [List.getElem?_eq_none (by rw [hlen]; omega), List.getElem?_eq_none (by simp; omega)]

theorem flagLast_length (T : List Tri) : (flagLast T).length = T.length := by
  have := congrArg List.length (flagLast_triples T); simpa using this

theorem flagLast_range' (f : ℕ → Tri) (a n : ℕ) :
    flagLast ((List.range' a n).map f) = (List.range' a n).map fun k => (f k, decide (k + 1 = a + n)) := by
  have hl : (flagLast ((List.range' a n).map f)).length = n := by
    have := congrArg List.length (flagLast_triples ((List.range' a n).map f)); simpa using this
  apply List.ext_getElem (by simpa using hl)
  intro t h1 h2
  have h2' : t < n := by simpa using h2
  apply Prod.ext
  · have := congrArg (fun l => l[t]?) (flagLast_triples ((List.range' a n).map f))
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1, Option.map_some',
      List.getElem?_range' h2'] at this
    rw [Option.some.inj this]; simp
  · rw [flagLast_flag]; simp; omega

theorem merge_range' (f : ℕ → Tri) (F G : ℕ → Bool) : ∀ (a n n' : ℕ),
    merge ((List.range' a n).map fun k => (f k, F k)) ((List.range' a n').map fun k => (f k, G k)) =
      (List.range' a (max n n')).map fun k => (f k, (decide (k < a + n) && F k) || (decide (k < a + n') && G k))
  | a, 0, n' => by
    simp only [List.range'_zero, List.map_nil, merge, Nat.zero_max]
    apply List.map_congr_left
    intro k hk; rw [List.mem_range'_1] at hk
    rw [decide_eq_false (show ¬ k < a + 0 by omega), decide_eq_true (show k < a + n' by omega)]
    simp only [Bool.false_and, Bool.true_and, Bool.false_or]
  | a, n + 1, 0 => by
    simp only [List.range'_zero, List.map_nil, merge_nil_right, Nat.max_zero]
    apply List.map_congr_left
    intro k hk; rw [List.mem_range'_1] at hk
    rw [decide_eq_true (show k < a + (n + 1) by omega), decide_eq_false (show ¬ k < a + 0 by omega)]
    simp only [Bool.false_and, Bool.true_and, Bool.or_false]
  | a, n + 1, n' + 1 => by
    rw [List.range'_succ, List.range'_succ, show max (n + 1) (n' + 1) = max n n' + 1 by omega, List.range'_succ,
      List.map_cons, List.map_cons, List.map_cons, merge, merge_range' f F G (a + 1) n n']
    congr 1
    · simp
    · apply List.map_congr_left
      intro k _
      congr 3 <;> (apply decide_eq_decide.mpr; omega)

/-- The merged flag at `k > m`: `[k < J(m) and prv(k) < m] ∨ [k = nxt(m)]` is `[prv(k) ≤ m]`. -/
theorem flag_merge {L : List Link} {m j k : ℕ} (hn : nxt L m = some j) :
    ((decide (k < J L m) && prvBefore L k m) || decide (k = j)) = prvBefore L k (m + 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, prvBefore_iff]
  constructor
  · rintro (⟨-, i, hi, hik⟩ | rfl)
    · exact ⟨i, by omega, hik⟩
    · exact ⟨m, by omega, hn⟩
  · rintro ⟨i, hi, hik⟩
    by_cases him : i < m
    · left; exact ⟨by have := (J_spec L m).2.2 i k him hik; omega, i, him, hik⟩
    · right
      obtain rfl : i = m := by omega
      rw [hn] at hik; exact (Option.some.inj hik).symm

/-- Three links with label `z` in the scan of a `Z₄`-free word give a set as in Definition 3.10 of size `3`. -/
theorem three_links_cap {W : Word} {L : List Link} (h : IsScan W L) (hW : Free 4 W) {i m j : ℕ} (him : i < m) (hmj : m < j)
    (hj : j < L.length) (hl1 : L[i].z = L[m].z) (hl2 : L[j].z = L[m].z) :
    CapSet L[m].z [0, L[m].s - L[i].s, L[j].s - L[i].s] := by
  have hmono := List.pairwise_iff_getElem.mp (scan_mono h)
  have h1 := (hmono i m (by omega) (by omega) him).1
  have h2 := (hmono m j (by omega) hj hmj).1
  have hmem := scan_same_label_mem h hW
  have dim := hmem _ (List.getElem_mem (show i < L.length by omega)) _ (List.getElem_mem (show m < L.length by omega)) hl1 h1
  have dij := hmem _ (List.getElem_mem (show i < L.length by omega)) _ (List.getElem_mem hj) (hl1.trans hl2.symm) (by omega)
  have dmj := hmem _ (List.getElem_mem (show m < L.length by omega)) _ (List.getElem_mem hj) hl2.symm h2
  rw [hl1] at dim dij
  refine ⟨?_, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true]
    omega
  · intro a ha
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> omega
  · intro a ha b hb hab
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | (exfalso; omega)
      | (rw [Nat.sub_zero]; exact dim.2)
      | (rw [Nat.sub_zero]; exact dij.2)
      | (rw [show L[j].s - L[i].s - (L[m].s - L[i].s) = L[j].s - L[m].s by omega]; exact dmj.2)

/-- An open link in the scan of a `Z₄`-free word, for every `κ` that bounds the sets of Definition 3.10: the open role
with distance `d_m` is allowed and leads from `Arr_m` to `Dep_m`. -/
theorem open_roleOK {W : Word} {L : List Link} (h : IsScan W L) (hW : Free 4 W) {κ : Word → ℕ}
    (hκ : ∀ z, FactorMinimal3 z → ∀ D, CapSet z D → D.length ≤ κ z) {m j : ℕ} (hn : nxt L m = some j) :
    RoleOK κ (lab L m) (arrQ L m) (arrFlag L m) (.opn (sAt L j - sAt L m)) (depQ L m) := by
  obtain ⟨hmj, hj⟩ := nxt_lt hn
  have hm : m < L.length := by omega
  have hJm := (J_spec L m).2.1
  have hJL : J L m ≤ L.length := J_le_length (by omega)
  obtain ⟨hlab, hmin⟩ := (nxt_eq_some_iff hmj hj).mp hn
  obtain ⟨hret, hloop⟩ := open_loop h hW hmj hj hn
  rw [chainTriples_tau hmj hj] at hloop
  rw [lab_eq hm, sAt_eq hj, sAt_eq hm]
  refine ⟨hret, _, hloop, ?_, ?_, ?_, ?_, ?_⟩
  -- (R1)
  · intro e he hflag
    rw [arrQ_eq] at he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    rw [List.mem_range'_1] at hk
    obtain ⟨i, hi, hik⟩ := prvBefore_iff.mp hflag
    obtain ⟨hik1, hkL⟩ := nxt_lt hik
    have := ((nxt_eq_some_iff hik1 hkL).mp hik)
    simp only [tau_lab, lab_eq hkL]
    intro he'
    exact this.2 m hi (by omega) (he'.symm.trans this.1)
  -- (R2)
  · simp only [Agree, flagLast_triples, flagLast_length, arrQ_eq, List.map_map, Function.comp_def, List.length_map,
      List.length_range', ← List.map_take, take_range']
    congr 2; omega
  -- (R3)
  · intro i hi hz hfirst
    have hlenA : (arrQ L m).length = J L m - (m + 1) := by simp [arrQ_eq]
    have hget : ∀ t (ht : t < (arrQ L m).length), (arrQ L m)[t].1.2.1 = lab L (m + 1 + t) := by
      intro t ht; simp [arrQ_eq, tau_lab]
    rw [hget i hi] at hz
    have hk : m + 1 + i < L.length := by omega
    rw [lab_eq hk] at hz
    have hnk : nxt L m = some (m + 1 + i) := by
      refine (nxt_eq_some_iff (by omega) hk).mpr ⟨hz, fun q hq1 hq2 hq => ?_⟩
      have := hfirst (q - (m + 1)) (by omega)
      rw [hget _ (by omega), show m + 1 + (q - (m + 1)) = q by omega, lab_eq (show q < L.length by omega)] at this
      exact this hq
    rw [hn] at hnk
    have := Option.some.inj hnk
    simp only [List.length_map, List.length_range']; omega
  -- (R4)
  · rintro ⟨hf, hk2⟩
    simp only [arrFlag, Option.isSome_iff_exists] at hf
    obtain ⟨i, hi⟩ := hf
    have hni := prv_eq_some_iff.mp hi
    obtain ⟨him, -⟩ := nxt_lt hni
    obtain ⟨hl1, -⟩ := (nxt_eq_some_iff him hm).mp hni
    have hcap := hκ _ (scan_links h _ (List.getElem_mem hm)).2.2.1 _ (three_links_cap h hW him hmj hj hl1.symm hlab)
    simp at hcap; omega
  -- σ = ρ ⊔ L̄oop
  · have hJ : J L (m + 1) - (m + 1) = max (J L m - (m + 1)) (j - m) := by
      have := J_succ L m; rw [hn] at this; simp at this; omega
    rw [arrQ_eq, flagLast_range', merge_range', depQ_eq, hJ]
    apply List.map_congr_left
    intro k hk; rw [List.mem_range'_1] at hk
    rw [← flag_merge hn]
    congr 2
    · congr 1; apply decide_eq_decide.mpr; omega
    · apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

theorem roleOf_ok {W : Word} {L : List Link} (h : IsScan W L) (hW : Free 4 W) {κ : Word → ℕ}
    (hκ : ∀ z, FactorMinimal3 z → ∀ D, CapSet z D → D.length ≤ κ z) {m : ℕ} (hm : m < L.length) :
    RoleOK κ (lab L m) (arrQ L m) (arrFlag L m) (roleOf L m) (depQ L m) := by
  unfold roleOf
  cases hn : nxt L m with
  | none => exact final_roleOK hm hn
  | some j => exact open_roleOK h hW hκ hn

/-! ## Forced transitions -/

theorem prvBefore_self {L : List Link} (k : ℕ) : prvBefore L k k = arrFlag L k := by
  unfold prvBefore arrFlag
  cases hp : prv L k with
  | none => rfl
  | some i => have := (nxt_lt (prv_eq_some_iff.mp hp)).1; simp; omega

/-- If `m + 1` is not a cut point, `Dep_m → Arr_{m+1}` is the forced transition, of weight `λ_{m+1}`. -/
theorem depQ_forced {L : List Link} {m : ℕ} (hm : m + 1 < L.length) (hcut : ¬ IsCut L (m + 1)) :
    depQ L m = ((lab L m, lab L (m + 1), advAt L (m + 1)), arrFlag L (m + 1)) :: arrQ L (m + 1) := by
  have hJ := (J_spec L (m + 1)).2.1
  have hJ' : J L (m + 1) ≠ m + 1 := fun h' => hcut ⟨by omega, h'⟩
  obtain ⟨N, hN⟩ : ∃ N, J L (m + 1) - (m + 1) = N + 1 := ⟨J L (m + 1) - (m + 1) - 1, by omega⟩
  rw [depQ_eq, hN, List.range'_succ, List.map_cons, arrQ_eq, show J L (m + 1) - (m + 1 + 1) = N by omega,
    prvBefore_self, tau_lab, Nat.add_sub_cancel]

/-! ## The positions of a label in a block -/

/-- `l` lists positions with the same label in order, each followed by its `nxt`, the last one final. -/
def NxtChain (L : List Link) : List ℕ → Prop
  | [] => True
  | [a] => nxt L a = none
  | a :: b :: rest => nxt L a = some b ∧ NxtChain L (b :: rest)

theorem nxtChain_of_complete {L : List Link} {u : Word} : ∀ {l : List ℕ}, l.Pairwise (· < ·) →
    (∀ m ∈ l, m < L.length ∧ lab L m = u) → (∀ m ∈ l, ∀ k, m < k → k < L.length → lab L k = u → k ∈ l) →
    NxtChain L l
  | [], _, _, _ => trivial
  | [a], _, hmem, hcom => by
    show nxt L a = none
    obtain ⟨ha, hau⟩ := hmem a (List.mem_singleton_self _)
    apply (nxt_eq_none_iff ha).mpr
    intro k hak hk hl
    have := hcom a (List.mem_singleton_self _) k hak hk (by rw [lab_eq hk, hl, ← lab_eq ha, hau])
    rw [List.mem_singleton] at this; omega
  | a :: b :: rest, hl, hmem, hcom => by
    have hab : a < b := List.rel_of_pairwise_cons hl (List.mem_cons_self ..)
    have hrest := List.Pairwise.of_cons hl
    obtain ⟨ha, hau⟩ := hmem a (List.mem_cons_self ..)
    obtain ⟨hb, hbu⟩ := hmem b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    refine ⟨(nxt_eq_some_iff hab hb).mpr ⟨by rw [← lab_eq hb, ← lab_eq ha, hau, hbu], fun k hk1 hk2 hl' => ?_⟩, ?_⟩
    · have hkL : k < L.length := by omega
      have hkl := hcom a (List.mem_cons_self ..) k hk1 hkL (by rw [lab_eq hkL, hl', ← lab_eq ha, hau])
      rcases List.mem_cons.mp hkl with h1 | h1
      · omega
      rcases List.mem_cons.mp h1 with h2 | h2
      · omega
      · have := List.rel_of_pairwise_cons hrest h2; omega
    · refine nxtChain_of_complete hrest (fun m hm => hmem m (List.mem_cons_of_mem _ hm)) fun m hm k hmk hk hlk => ?_
      have := hcom m (List.mem_cons_of_mem _ hm) k hmk hk hlk
      rcases List.mem_cons.mp this with h1 | h1
      · have : b ≤ m := by
          rcases List.mem_cons.mp hm with h2 | h2
          · omega
          · exact (List.rel_of_pairwise_cons hrest h2).le
        omega
      · exact h1

theorem nxtChain_tail {L : List Link} {a : ℕ} {l : List ℕ} (h : NxtChain L (a :: l)) : NxtChain L l := by
  cases l with
  | nil => trivial
  | cons b rest => exact h.2

theorem roleOf_none {L : List Link} {m : ℕ} (h : nxt L m = none) : roleOf L m = .final := by
  simp [roleOf, h]

theorem roleOf_some {L : List Link} {m j : ℕ} (h : nxt L m = some j) : roleOf L m = .opn (sAt L j - sAt L m) := by
  simp [roleOf, h]

theorem nxtChain_final : ∀ {L : List Link} {l : List ℕ}, NxtChain L l →
    (l.filter fun m => roleOf L m = .final).length = min l.length 1
  | _, [], _ => rfl
  | L, [a], h => by simp [roleOf_none (show nxt L a = none from h)]
  | L, a :: b :: rest, h => by
    rw [List.filter_cons_of_neg (by rw [roleOf_some h.1]; simp), nxtChain_final h.2]; simp

theorem nxtChain_open : ∀ {L : List Link} {l : List ℕ}, NxtChain L l →
    (l.filter fun m => (roleOf L m).isOpen).length = l.length - 1
  | _, [], _ => rfl
  | L, [a], h => by simp [roleOf_none (show nxt L a = none from h), Role.isOpen]
  | L, a :: b :: rest, h => by
    rw [List.filter_cons_of_pos (by rw [roleOf_some h.1]; rfl), List.length_cons, nxtChain_open h.2]; simp

/-- Along a chain of positions of one label the distances add up to the difference of the last and first starts. -/
theorem nxtChain_dist {W : Word} {L : List Link} (h : IsScan W L) : ∀ {a : ℕ} {l : List ℕ},
    NxtChain L (a :: l) → (∀ m ∈ a :: l, m < L.length) → (a :: l).Pairwise (· < ·) →
    sAt L a ≤ sAt L ((a :: l).getLast (List.cons_ne_nil _ _)) ∧
      ((a :: l).map fun m => (roleOf L m).dist).sum = sAt L ((a :: l).getLast (List.cons_ne_nil _ _)) - sAt L a
  | a, [], hc, _, _ => by simp [roleOf_none (show nxt L a = none from hc), Role.dist]
  | a, b :: rest, hc, hlt, hp => by
    have hab : a < b := List.rel_of_pairwise_cons hp (List.mem_cons_self ..)
    have ha := hlt a (List.mem_cons_self ..)
    have hb := hlt b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hs : sAt L a < sAt L b := by
      rw [sAt_eq ha, sAt_eq hb]
      exact (List.pairwise_iff_getElem.mp (scan_mono h) a b ha hb hab).1
    obtain ⟨ih1, ih2⟩ := nxtChain_dist h hc.2 (fun m hm => hlt m (List.mem_cons_of_mem _ hm)) (List.Pairwise.of_cons hp)
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    refine ⟨by omega, ?_⟩
    rw [List.map_cons, List.sum_cons, ih2, roleOf_some hc.1]
    simp only [Role.dist]; omega

/-! ## Theorem 4.16 -/

theorem lab_minimal {W : Word} {L : List Link} (h : IsScan W L) {m : ℕ} (hm : m < L.length) : FactorMinimal3 (lab L m) := by
  rw [lab_eq hm]; exact (scan_links h _ (List.getElem_mem hm)).2.2.1

/-- In the scan of a `Z₄`-free word, a nonempty, strictly increasing list of link positions with label `u` gives a set
as in Definition 3.10 of its size. -/
theorem capSet_positions {W : Word} {L : List Link} (h : IsScan W L) (hW : Free 4 W) {u : Word} {a : ℕ} {l : List ℕ}
    (hp : (a :: l).Pairwise (· < ·)) (hmem : ∀ m ∈ a :: l, m < L.length ∧ lab L m = u) :
    CapSet u ((a :: l).map fun m => sAt L m - sAt L a) := by
  have hmono := List.pairwise_iff_getElem.mp (scan_mono h)
  have hsl : ∀ x ∈ a :: l, ∀ y ∈ a :: l, x < y → sAt L x < sAt L y := by
    intro x hx y hy hxy
    obtain ⟨hxL, -⟩ := hmem x hx; obtain ⟨hyL, -⟩ := hmem y hy
    rw [sAt_eq hxL, sAt_eq hyL]; exact (hmono x y hxL hyL hxy).1
  have hamin : ∀ x ∈ a :: l, a ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact (List.rel_of_pairwise_cons hp hx).le
  have hsame : ∀ x ∈ a :: l, ∀ y ∈ a :: l, x < y →
      sAt L y ≤ sAt L x + u.length ∧ Dist u (sAt L y - sAt L x) := by
    intro x hx y hy hxy
    obtain ⟨hxL, hxu⟩ := hmem x hx; obtain ⟨hyL, hyu⟩ := hmem y hy
    have := scan_same_label_mem h hW _ (List.getElem_mem hxL) _ (List.getElem_mem hyL)
      (by rw [← lab_eq hxL, ← lab_eq hyL, hxu, hyu]) (by rw [← sAt_eq hxL, ← sAt_eq hyL]; exact hsl x hx y hy hxy)
    rw [← lab_eq hxL, hxu, ← sAt_eq hxL, ← sAt_eq hyL] at this
    exact this
  refine ⟨?_, List.mem_map.mpr ⟨a, List.mem_cons_self .., Nat.sub_self _⟩, ?_, ?_⟩
  · have : ((a :: l).map fun m => sAt L m - sAt L a).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {x y} hx hy hxy => ?_) hp
      have := hsl x hx y hy hxy; have := hamin x hx
      have : sAt L a ≤ sAt L x := by
        rcases Nat.lt_or_eq_of_le this with h' | h'
        · exact (hsl a (List.mem_cons_self ..) x hx h').le
        · rw [h']
      omega
    exact this.imp (fun h' => Nat.ne_of_lt h')
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    rcases Nat.lt_or_eq_of_le (hamin x hx) with h' | h'
    · have := (hsame a (List.mem_cons_self ..) x hx h').1; omega
    · rw [h']; simp
  · intro b hb b' hb' hbb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb'
    have hxa : sAt L a ≤ sAt L x := by
      rcases Nat.lt_or_eq_of_le (hamin x hx) with h' | h'
      · exact (hsl a (List.mem_cons_self ..) x hx h').le
      · rw [h']
    have hxy : x < y := by
      by_contra hc
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hc) with h' | h'
      · have := hsl y hy x hx h'; omega
      · subst h'; omega
    rw [show sAt L y - sAt L a - (sAt L x - sAt L a) = sAt L y - sAt L x by omega]
    exact (hsame x hx y hy hxy).2

/-- Theorem 4.16 (block embedding): let `W` be `Z₄`-free with scan `L`, let `c < c'` be consecutive cut points, so that
the positions `c, …, c' - 1` form a block, and let `κ` bound the sets of Definition 3.10. Then the steps of the positions
of the block form a block walk with entry label `z_c`; its exit label is `z_{c'-1}`, its label set is `{z_m : c ≤ m < c'}`,
and its internal advance is the sum of the advances of the positions `c + 1, …, c' - 1`. -/
theorem block_embedding {W : Word} {L : List Link} (h : IsScan W L) (hW : Free 4 W) {κ : Word → ℕ}
    (hκ : ∀ z, FactorMinimal3 z → ∀ D, CapSet z D → D.length ≤ κ z) {c c' : ℕ} (hc : IsCut L c) (hc' : IsCut L c')
    (hcc' : c < c') (hno : ∀ m, c < m → m < c' → ¬ IsCut L m) :
    IsBlockWalk κ (lab L c) (blockWalk L c c') ∧ exitLabel (blockWalk L c c') = some (lab L (c' - 1)) ∧
      (∀ u, labelSet (blockWalk L c c') u ↔ ∃ m, c ≤ m ∧ m < c' ∧ lab L m = u) ∧
      advance (blockWalk L c c') = ((List.range' (c + 1) (c' - c - 1)).map (advAt L)).sum := by
  have hc'L : c' ≤ L.length := hc'.1
  have hcL : c < L.length := by omega
  have hlen : (blockWalk L c c').length = c' - c := by simp [blockWalk]
  have hget : ∀ i (hi : i < (blockWalk L c c').length), (blockWalk L c c')[i] = stepOf L (c + i) := by
    intro i hi; simp [blockWalk]
  have hget? : ∀ i, i < c' - c → (blockWalk L c c')[i]? = some (stepOf L (c + i)) := by
    intro i hi; simp [blockWalk, List.getElem?_range' hi]
  -- no cut point separates two links with the same label, so all links with a label of the block lie in it
  have hin : ∀ m k, c ≤ m → m < c' → k < L.length → lab L k = lab L m → c ≤ k ∧ k < c' := by
    intro m k hm1 hm2 hk hl
    have hsep := same_label_no_cut (show m < L.length by omega) hk (by rw [← lab_eq hk, ← lab_eq (show m < L.length by omega), hl])
    have h1 := hsep c hc; have h2 := hsep c' hc'
    omega
  -- the positions with label `u`
  let Pu : Word → List ℕ := fun u => (List.range' c (c' - c)).filter fun m => lab L m = u
  have harr : ∀ u, arrivals (blockWalk L c c') u = (Pu u).map (stepOf L) := by
    intro u; simp only [arrivals, blockWalk, List.filter_map]; rfl
  have hPsorted : ∀ u, (Pu u).Pairwise (· < ·) := fun u => List.Pairwise.filter _ List.pairwise_lt_range'
  have hPmem : ∀ u, ∀ m ∈ Pu u, c ≤ m ∧ m < c' ∧ lab L m = u := by
    intro u m hm
    simp only [Pu, List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at hm
    exact ⟨hm.1.1, by omega, hm.2⟩
  have hPmem' : ∀ u, ∀ m ∈ Pu u, m < L.length ∧ lab L m = u := fun u m hm => by
    obtain ⟨-, h2, h3⟩ := hPmem u m hm; exact ⟨by omega, h3⟩
  have hPcom : ∀ u, ∀ m ∈ Pu u, ∀ k, m < k → k < L.length → lab L k = u → k ∈ Pu u := by
    intro u m hm k hmk hk hlk
    obtain ⟨h1, h2, h3⟩ := hPmem u m hm
    obtain ⟨-, hk2⟩ := hin m k h1 h2 hk (hlk.trans h3.symm)
    simp only [Pu, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
    exact ⟨⟨by omega, by omega⟩, hlk⟩
  have hchain : ∀ u, NxtChain L (Pu u) := fun u => nxtChain_of_complete (hPsorted u) (hPmem' u) (hPcom u)
  have hcount : ∀ u, (Pu u).length ≤ κ u := by
    intro u
    cases hP : Pu u with
    | nil => exact Nat.zero_le _
    | cons a l =>
      have hmem := hPmem' u; rw [hP] at hmem
      have hs := hPsorted u; rw [hP] at hs
      have hu : FactorMinimal3 u := by
        obtain ⟨ha, hau⟩ := hmem a (List.mem_cons_self ..); rw [← hau]; exact lab_minimal h ha
      have := hκ u hu _ (capSet_positions h hW hs hmem)
      simpa using this
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  -- the start `Arr(z_c; (); 0)`
  · rw [List.head?_eq_getElem?, hget? 0 (by omega), Option.map_some']
    have hρ : arrQ L c = [] := by rw [arrQ_eq, hc.2]; simp
    have hf : arrFlag L c = false := by
      have : prv L c = none := (prv_eq_none_iff hcL).mpr fun k hk hl => by
        have := same_label_no_cut (show k < L.length by omega) hcL hl c hc; omega
      simp [arrFlag, this]
    simp [stepOf, hρ, hf]
  -- the states and roles
  · intro s hs
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hs
    rw [List.mem_range'_1] at hm
    obtain ⟨h1, h2, h3⟩ := stepOf_states h (show m < L.length by omega)
    exact ⟨h1, h2, h3, roleOf_ok h hW hκ (show m < L.length by omega)⟩
  -- the forced transitions
  · intro i hi
    rw [hlen] at hi
    refine ⟨advAt L (c + i + 1), ?_⟩
    rw [hget i (by rw [hlen]; omega), hget (i + 1) (by rw [hlen]; omega), ← Nat.add_assoc]
    exact depQ_forced (by omega) (hno _ (by omega) (by omega))
  -- the last departure state is terminal
  · rw [List.getLast?_eq_getElem?, hlen, hget? _ (by omega), Option.map_some']
    simp only [stepOf, Option.some.injEq]
    exact (depQ_eq_nil_iff (show c + (c' - c - 1) < L.length by omega)).mpr
      (by rw [show c + (c' - c - 1) + 1 = c' by omega]; exact hc')
  -- (W1)–(W5)
  · refine ⟨fun i hi => ?_, fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩
    · rw [hlen] at hi
      rw [hget i (by rw [hlen]; exact hi)]
      simp only [stepOf]
      have hm : c + i < L.length := by omega
      constructor
      · intro hf
        simp only [arrFlag, Option.isSome_iff_exists] at hf
        obtain ⟨k, hk⟩ := hf
        obtain ⟨hk1, -⟩ := nxt_lt (prv_eq_some_iff.mp hk)
        obtain ⟨hl, -⟩ := (prv_eq_some_iff' hk1 hm).mp hk
        obtain ⟨hkc, -⟩ := hin (c + i) k (by omega) (by omega) (by omega)
          (by rw [lab_eq (show k < L.length by omega), lab_eq hm, hl])
        refine ⟨k - c, by omega, ?_⟩
        rw [hget? _ (by omega), Option.map_some', show c + (k - c) = k by omega]
        simp only [stepOf, Option.some.injEq]
        rw [lab_eq (show k < L.length by omega), lab_eq hm, hl]
      · rintro ⟨j, hj, hjl⟩
        rw [hget? j (by omega), Option.map_some'] at hjl
        simp only [stepOf, Option.some.injEq] at hjl
        cases hp : prv L (c + i) with
        | some _ => simp [arrFlag, hp]
        | none =>
          have := (prv_eq_none_iff hm).mp hp (c + j) (by omega)
          rw [← lab_eq (show c + j < L.length by omega), ← lab_eq hm] at this
          exact absurd hjl this
    · rw [harr, List.length_map]; exact hcount u
    · rw [harr, List.filter_map, List.length_map]
      have := nxtChain_final (hchain u)
      simp only [Function.comp_def, stepOf] at this ⊢
      omega
    · rw [harr, List.filter_map, List.length_map]
      have := nxtChain_open (hchain u)
      simp only [Function.comp_def, stepOf] at this ⊢
      have := hcount u
      omega
    · rw [harr, List.map_map]
      simp only [Function.comp_def, stepOf]
      cases hP : Pu u with
      | nil => simp
      | cons a l =>
        have hc' := hchain u; rw [hP] at hc'
        have hmem := hPmem' u; rw [hP] at hmem
        have hs := hPsorted u; rw [hP] at hs
        obtain ⟨-, hsum⟩ := nxtChain_dist h hc' (fun m hm => (hmem m hm).1) hs
        rw [hsum]
        have hcap := capSet_positions h hW hs hmem
        exact hcap.2.2.1 _ (List.mem_map.mpr ⟨_, List.getLast_mem _, rfl⟩)
  -- the exit label
  · rw [exitLabel, List.getLast?_eq_getElem?, hlen, hget? _ (by omega), Option.map_some']
    simp only [stepOf, Option.some.injEq]
    congr 1; omega
  -- the label set
  · intro u
    simp only [labelSet, blockWalk, List.mem_map, List.mem_range'_1]
    constructor
    · rintro ⟨s, ⟨m, hm, rfl⟩, rfl⟩; exact ⟨m, hm.1, by omega, rfl⟩
    · rintro ⟨m, h1, h2, rfl⟩; exact ⟨_, ⟨m, ⟨h1, by omega⟩, rfl⟩, rfl⟩
  -- the internal advance
  · have hw : ∀ m, c ≤ m → m + 1 < c' → (stepOf L m).weight = advAt L (m + 1) := by
      intro m hm1 hm2
      simp only [Step.weight, stepOf]
      rw [depQ_forced (by omega) (hno _ (by omega) (by omega))]
      rfl
    rw [advance, blockWalk, ← List.map_dropLast, List.map_map]
    have hdrop : (List.range' c (c' - c)).dropLast = List.range' c (c' - c - 1) := by
      rw [List.dropLast_eq_take, List.length_range', take_range']; congr 1; omega
    rw [hdrop, List.range'_succ_left, List.map_map]
    congr 1
    apply List.map_congr_left
    intro m hm; rw [List.mem_range'_1] at hm
    exact hw m hm.1 (by omega)

/-- Consecutive elements of an increasing list have nothing of the list between them. -/
theorem mem_intervals_consec : ∀ {l : List ℕ} {B : List ℕ}, l.Pairwise (· < ·) → B ∈ intervals l →
    ∃ c c', c ∈ l ∧ c' ∈ l ∧ c < c' ∧ B = List.range' c (c' - c) ∧ ∀ m ∈ l, ¬ (c < m ∧ m < c')
  | c :: c' :: cs, B, hl, hB => by
    rw [intervals, List.mem_cons] at hB
    rcases hB with rfl | hB
    · refine ⟨c, c', List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..),
        List.rel_of_pairwise_cons hl (List.mem_cons_self ..), rfl, fun m hm hmc => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · omega
      rcases List.mem_cons.mp hm with rfl | hm
      · omega
      · have := List.rel_of_pairwise_cons (List.Pairwise.of_cons hl) hm; omega
    · obtain ⟨a, b, ha, hb, hab, rfl, hcon⟩ := mem_intervals_consec (List.Pairwise.of_cons hl) hB
      refine ⟨a, b, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, hab, rfl, fun m hm hmab => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · have := List.rel_of_pairwise_cons hl ha; omega
      · exact hcon m hm hmab
  | [], _, _, hB => by simp [intervals] at hB
  | [_], _, _, hB => by simp [intervals] at hB

/-- Theorem 4.16 for the blocks of `blocks L`: every block `B` of a `Z₄`-free word lies between consecutive cut points
`c < c'`, and the steps of its positions form a block walk with entry label `z_c`, exit label `z_{c'-1}`, label set
`{z_m : m ∈ B}` and internal advance the sum of the advances of the positions of `B` other than the first. -/
theorem blocks_are_walks {W : Word} {L : List Link} (h : IsScan W L) (hW : Free 4 W) {κ : Word → ℕ}
    (hκ : ∀ z, FactorMinimal3 z → ∀ D, CapSet z D → D.length ≤ κ z) :
    ∀ B ∈ blocks L, ∃ c, ∃ c', B = List.range' c (c' - c) ∧ IsCut L c ∧ IsCut L c' ∧ c < c' ∧
      (∀ m, c < m → m < c' → ¬ IsCut L m) ∧ IsBlockWalk κ (lab L c) (B.map (stepOf L)) ∧
      exitLabel (B.map (stepOf L)) = some (lab L (c' - 1)) ∧
      (∀ u, labelSet (B.map (stepOf L)) u ↔ ∃ m ∈ B, lab L m = u) ∧
      advance (B.map (stepOf L)) = (B.tail.map (advAt L)).sum := by
  intro B hB
  obtain ⟨c, c', hc, hc', hcc', rfl, hcon⟩ := mem_intervals_consec (cuts_sorted L) hB
  have hno : ∀ m, c < m → m < c' → ¬ IsCut L m := fun m h1 h2 hm => hcon m (mem_cuts.mpr hm) ⟨h1, h2⟩
  obtain ⟨hw, hexit, hset, hadv⟩ := block_embedding h hW hκ (mem_cuts.mp hc) (mem_cuts.mp hc') hcc' hno
  refine ⟨c, c', rfl, mem_cuts.mp hc, mem_cuts.mp hc', hcc', hno, hw, hexit, fun u => ?_, ?_⟩
  · show labelSet (blockWalk L c c') u ↔ _
    rw [hset]
    simp only [List.mem_range'_1]
    constructor
    · rintro ⟨m, h1, h2, h3⟩; exact ⟨m, ⟨h1, by omega⟩, h3⟩
    · rintro ⟨m, ⟨h1, h2⟩, h3⟩; exact ⟨m, h1, by omega, h3⟩
  · show advance (blockWalk L c c') = _
    rw [hadv]
    obtain ⟨n, hn⟩ : ∃ n, c' - c = n + 1 := ⟨c' - c - 1, by omega⟩
    rw [hn, List.range'_succ, List.tail_cons, show n + 1 - 1 = n by omega]

end Zimin.F42.BlockWalks

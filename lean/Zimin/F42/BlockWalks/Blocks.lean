import Zimin.F42.BlockWalks.Forced

/-!
# Recurrences, cut points and blocks (paper, Definitions 4.4 and 4.7, (4.1), Lemma 4.8)

Links are list positions from `0`: the paper's link `i` (from `1`) is the position `i - 1`. So the paper's `nxt(i)` is
`nxt L (i - 1) + 1`, and the paper's `J(m)`, `0 ≤ m ≤ r`, counts links as here: `J L m`. A cut point `m` separates the
positions `< m` from the positions `≥ m`; the block `C = {c_{i-1}+1, …, c_i}` of the paper is the list of positions
`c_{i-1}, …, c_i - 1` (`List.range' c_{i-1} (c_i - c_{i-1})`).

`nxt`, `prv`, `J`, the cut points and the blocks depend only on the labels of a list of links; the facts about them
below hold for every list of links, in particular for the scan of a `Z₄`-free word. Only (4.1) uses the word.
-/

namespace Zimin.F42.BlockWalks
open Words

/-! ## Definition 4.4 -/

/-- `d ∈ Ret(z)` (Definition 4.4): `d ∈ Dist(z)` (part of `IsLoop`) and no triple of `Loop(z, d)` other than the last
leads to `z`. -/
def Ret (z : Word) (d : ℕ) : Prop := ∃ T, IsLoop z d T ∧ ∀ t ∈ T.dropLast, t.2.1 ≠ z

/-! ## `nxt` and `prv` -/

/-- The first `j` in `[a, a + n)` with `p j`. -/
def firstFrom (p : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | a, n + 1 => if p a then some a else firstFrom p (a + 1) n

/-- `nxt(i)`: the first position `j > i` whose label is the label of `i`, when it exists. -/
def nxt (L : List Link) (i : ℕ) : Option ℕ :=
  firstFrom (fun j => decide (L[j]?.map Link.z = L[i]?.map Link.z)) (i + 1) (L.length - (i + 1))

/-- `prv(i)`: the position `j < i` with `nxt(j) = i`, when it exists — the last position before `i` with the label of
`i` (`prv_eq_some_iff'`). -/
def prv (L : List Link) (i : ℕ) : Option ℕ := firstFrom (fun j => decide (nxt L j = some i)) 0 i

theorem firstFrom_eq_some {p : ℕ → Bool} : ∀ {n a j : ℕ},
    firstFrom p a n = some j ↔ a ≤ j ∧ j < a + n ∧ p j = true ∧ ∀ k, a ≤ k → k < j → p k = false := by
  intro n
  induction n with
  | zero => intro a j; simp only [firstFrom, reduceCtorEq, false_iff]; omega
  | succ n ih =>
    intro a j
    by_cases hp : p a = true
    · rw [firstFrom, if_pos hp]
      constructor
      · intro h; obtain rfl := Option.some.inj h
        exact ⟨le_rfl, by omega, hp, fun k h1 h2 => absurd h2 (by omega)⟩
      · rintro ⟨h1, h2, h3, h4⟩
        have : j = a := by
          by_contra hne; have := h4 a le_rfl (by omega); rw [hp] at this; exact absurd this (by decide)
        rw [this]
    · rw [firstFrom, if_neg hp, ih]
      have hpa : p a = false := by simpa using hp
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨by omega, by omega, h3, fun k hk1 hk2 => ?_⟩
        by_cases hka : k = a
        · rw [hka]; exact hpa
        · exact h4 k (by omega) hk2
      · rintro ⟨h1, h2, h3, h4⟩
        have hja : j ≠ a := by rintro rfl; rw [hpa] at h3; exact absurd h3 (by decide)
        exact ⟨by omega, by omega, h3, fun k hk1 hk2 => h4 k (by omega) hk2⟩

theorem firstFrom_eq_none {p : ℕ → Bool} : ∀ {n a : ℕ},
    firstFrom p a n = none ↔ ∀ k, a ≤ k → k < a + n → p k = false := by
  intro n
  induction n with
  | zero => intro a; simp only [firstFrom, true_iff]; intro k h1 h2; omega
  | succ n ih =>
    intro a
    by_cases hp : p a = true
    · rw [firstFrom, if_pos hp]
      simp only [reduceCtorEq, false_iff, Classical.not_forall]
      exact ⟨a, le_rfl, by omega, by rw [hp]; decide⟩
    · rw [firstFrom, if_neg hp, ih]
      have hpa : p a = false := by simpa using hp
      constructor
      · intro h k hk1 hk2
        by_cases hka : k = a
        · rw [hka]; exact hpa
        · exact h k (by omega) (by omega)
      · intro h k hk1 hk2; exact h k (by omega) (by omega)

theorem getElem?_map_z {L : List Link} {k : ℕ} (hk : k < L.length) : L[k]?.map Link.z = some L[k].z := by
  rw [List.getElem?_eq_getElem hk]; rfl

theorem nxt_lt {L : List Link} {i j : ℕ} (h : nxt L i = some j) : i < j ∧ j < L.length := by
  rw [nxt, firstFrom_eq_some] at h; omega

/-- `nxt(i) = j` exactly when `j > i` is the first position after `i` with the label of `i`. -/
theorem nxt_eq_some_iff {L : List Link} {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    nxt L i = some j ↔ L[j].z = L[i].z ∧ ∀ k, i < k → ∀ (hk : k < j), L[k].z ≠ L[i].z := by
  have hi : i < L.length := by omega
  rw [nxt, firstFrom_eq_some]
  constructor
  · rintro ⟨-, -, h3, h4⟩
    refine ⟨?_, fun k hk1 hk2 => ?_⟩
    · have := of_decide_eq_true h3; rw [getElem?_map_z hj, getElem?_map_z hi] at this; exact Option.some.inj this
    · intro he
      apply of_decide_eq_false (h4 k (by omega) hk2)
      rw [getElem?_map_z (by omega), getElem?_map_z hi, he]
  · rintro ⟨h3, h4⟩
    refine ⟨hij, by omega, decide_eq_true (by rw [getElem?_map_z hj, getElem?_map_z hi, h3]), fun k hk1 hk2 => ?_⟩
    apply decide_eq_false
    rw [getElem?_map_z (by omega), getElem?_map_z hi]
    intro he; exact h4 k (by omega) hk2 (Option.some.inj he)

/-- Link `i` is final (`nxt(i)` does not exist) exactly when no later position has its label. -/
theorem nxt_eq_none_iff {L : List Link} {i : ℕ} (hi : i < L.length) :
    nxt L i = none ↔ ∀ j, i < j → ∀ (hj : j < L.length), L[j].z ≠ L[i].z := by
  rw [nxt, firstFrom_eq_none]
  constructor
  · intro h j hij hj he
    apply of_decide_eq_false (h j (by omega) (by omega))
    rw [getElem?_map_z hj, getElem?_map_z hi, he]
  · intro h k hk1 hk2
    apply decide_eq_false
    rw [getElem?_map_z (by omega), getElem?_map_z hi]
    intro he; exact h k (by omega) (by omega) (Option.some.inj he)

/-- If a later position `b` has the label of `a`, then `a` is open and `nxt(a) ≤ b`. -/
theorem nxt_exists {L : List Link} {a b : ℕ} (hab : a < b) (hb : b < L.length) (he : L[a].z = L[b].z) :
    ∃ j, nxt L a = some j ∧ j ≤ b := by
  cases hn : nxt L a with
  | none => exact absurd he.symm ((nxt_eq_none_iff (by omega)).mp hn b hab hb)
  | some j =>
    refine ⟨j, rfl, ?_⟩
    obtain ⟨hj1, hj2⟩ := nxt_lt hn
    by_contra hc
    exact ((nxt_eq_some_iff hj1 hj2).mp hn).2 b hab (by omega) he.symm

theorem nxt_label {L : List Link} {i j : ℕ} (h : nxt L i = some j) :
    ∃ hi : i < L.length, ∃ hj : j < L.length, L[j].z = L[i].z := by
  obtain ⟨h1, h2⟩ := nxt_lt h
  exact ⟨by omega, h2, ((nxt_eq_some_iff h1 h2).mp h).1⟩

theorem nxt_inj {L : List Link} {a b i : ℕ} (ha : nxt L a = some i) (hb : nxt L b = some i) : a = b := by
  obtain ⟨ha1, ha2⟩ := nxt_lt ha; obtain ⟨hb1, hb2⟩ := nxt_lt hb
  have hA := (nxt_eq_some_iff ha1 ha2).mp ha; have hB := (nxt_eq_some_iff hb1 hb2).mp hb
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact absurd (hB.1.symm.trans hA.1) (hA.2 b h hb1)
  · exact h
  · exact absurd (hA.1.symm.trans hB.1) (hB.2 a h ha1)

/-- `prv(i) = j` exactly when `nxt(j) = i`. -/
theorem prv_eq_some_iff {L : List Link} {i j : ℕ} : prv L i = some j ↔ nxt L j = some i := by
  rw [prv, firstFrom_eq_some]
  constructor
  · rintro ⟨-, -, h3, -⟩; exact of_decide_eq_true h3
  · intro h
    refine ⟨Nat.zero_le j, by have := nxt_lt h; omega, decide_eq_true h, fun k _ hk => decide_eq_false ?_⟩
    intro hk'; have := nxt_inj hk' h; omega

/-- `prv(i) = j` exactly when `j < i` is the last position before `i` with the label of `i`. -/
theorem prv_eq_some_iff' {L : List Link} {i j : ℕ} (hji : j < i) (hi : i < L.length) :
    prv L i = some j ↔ L[j].z = L[i].z ∧ ∀ k, j < k → ∀ (hk : k < i), L[k].z ≠ L[i].z := by
  rw [prv_eq_some_iff, nxt_eq_some_iff hji hi]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, fun k hk1 hk2 he => h2 k hk1 hk2 (he.trans h1)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, fun k hk1 hk2 he => h2 k hk1 hk2 (he.trans h1)⟩

theorem exists_nxt_eq {L : List Link} {i : ℕ} (hi : i < L.length) :
    ∀ n k (hk : k < i), i - k ≤ n → L[k].z = L[i].z → ∃ k', k ≤ k' ∧ nxt L k' = some i := by
  intro n
  induction n with
  | zero => intro k hk hn; omega
  | succ n ih =>
    intro k hk hn he
    obtain ⟨j, hj, hji⟩ := nxt_exists hk hi he
    by_cases hje : j = i
    · exact ⟨k, le_rfl, hje ▸ hj⟩
    · obtain ⟨hkj, hjL⟩ := nxt_lt hj
      have hlab : L[j].z = L[i].z := ((nxt_eq_some_iff hkj hjL).mp hj).1.trans he
      obtain ⟨k', hk', h'⟩ := ih j (by omega) (by omega) hlab
      exact ⟨k', by omega, h'⟩

/-- Link `i` is the first link with its label exactly when `prv(i)` does not exist. -/
theorem prv_eq_none_iff {L : List Link} {i : ℕ} (hi : i < L.length) :
    prv L i = none ↔ ∀ k (hk : k < i), L[k].z ≠ L[i].z := by
  rw [prv, firstFrom_eq_none]
  constructor
  · intro h k hk he
    obtain ⟨k', hk', h'⟩ := exists_nxt_eq hi i k hk (by omega) he
    have := h k' (Nat.zero_le _) (by have := nxt_lt h'; omega)
    rw [h'] at this; simp at this
  · intro h k _ hk
    apply decide_eq_false
    intro hn
    obtain ⟨_, _, hl⟩ := nxt_label hn
    exact h k (by omega) hl.symm

/-! ## (4.1) -/

/-- (4.1): in the scan of a `Z₄`-free word, for an open link `i` with `j = nxt(i)`, `d_i = s_j - s_i ∈ Ret(z_i)` and
`(τ_{i+1}, …, τ_j) = Loop(z_i, d_i)`. -/
theorem open_loop {W : Word} {L : List Link} (h : IsScan W L) (hW : Free 4 W) {i j : ℕ} (hij : i < j)
    (hj : j < L.length) (hn : nxt L i = some j) :
    Ret L[i].z (L[j].s - L[i].s) ∧
      IsLoop L[i].z (L[j].s - L[i].s) (chainTriples L[i].z ((L.drop (i + 1)).take (j - i))) := by
  obtain ⟨hlab, hmin⟩ := (nxt_eq_some_iff hij hj).mp hn
  obtain ⟨-, -, hloop⟩ := forced_loop h hW hij hj hlab.symm
  refine ⟨⟨_, hloop, fun t ht => ?_⟩, hloop⟩
  obtain ⟨hlen, hspec⟩ := forced_triples_spec (L := L) hij hj
  obtain ⟨n, hn', rfl⟩ := List.mem_iff_getElem.mp ht
  simp only [List.length_dropLast, hlen] at hn'
  have hT := hspec n (by omega)
  rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at hT
  rw [List.getElem_dropLast, Option.some.inj hT]
  exact hmin (i + n + 1) (by omega) (by omega)

/-! ## Definition 4.7: `J`, cut points, blocks -/

/-- `J(m)`, `0 ≤ m ≤ r`: the largest of `m` and of the paper's `nxt(i)` over the open links among the first `m`
(`J_spec`). Here `J(m + 1) = max (m + 1) (J(m), nxt(m) + 1)`, with `nxt(m) + 1` absent for a final link. -/
def J (L : List Link) : ℕ → ℕ
  | 0 => 0
  | m + 1 => max (m + 1) (max (J L m) (((nxt L m).map (· + 1)).getD 0))

/-- `m` is a cut point: `0 ≤ m ≤ r` and `J(m) = m`. -/
def IsCut (L : List Link) (m : ℕ) : Prop := m ≤ L.length ∧ J L m = m

/-- The cut points in increasing order, `0 = c₀ < c₁ < ⋯ < c_K = r`. -/
def cuts (L : List Link) : List ℕ := (List.range (L.length + 1)).filter fun m => decide (J L m = m)

/-- The intervals `[c_{i-1}, c_i)` between consecutive elements of a list. -/
def intervals : List ℕ → List (List ℕ)
  | c :: c' :: cs => List.range' c (c' - c) :: intervals (c' :: cs)
  | _ => []

/-- The blocks of the links, in order: the block `C_i` is the list of positions `c_{i-1}, …, c_i - 1`. -/
def blocks (L : List Link) : List (List ℕ) := intervals (cuts L)

/-- `J(m)` is the largest element of `{m} ∪ {nxt(i) : i ≤ m, i open}` (paper numbering): it is one of them, and it is
at least each of them. -/
theorem J_spec (L : List Link) (m : ℕ) :
    (J L m = m ∨ ∃ i j, i < m ∧ nxt L i = some j ∧ J L m = j + 1) ∧ m ≤ J L m ∧
      ∀ i j, i < m → nxt L i = some j → j + 1 ≤ J L m := by
  induction m with
  | zero => exact ⟨Or.inl rfl, le_rfl, fun i j hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hJ : J L (m + 1) = max (m + 1) (max (J L m) (((nxt L m).map (· + 1)).getD 0)) := rfl
    cases hn : nxt L m with
    | none =>
      rw [hn, Option.map_none', Option.getD_none] at hJ
      refine ⟨?_, by omega, fun i j hi hij => ?_⟩
      · rcases h1 with h | ⟨i, j, hi, hij, h⟩
        · left; omega
        · by_cases hc : J L m ≤ m + 1
          · left; omega
          · right; exact ⟨i, j, by omega, hij, by omega⟩
      · by_cases him : i < m
        · have := h3 i j him hij; omega
        · obtain rfl : i = m := by omega
          rw [hn] at hij; cases hij
    | some k =>
      rw [hn, Option.map_some', Option.getD_some] at hJ
      refine ⟨?_, by omega, fun i j hi hij => ?_⟩
      · by_cases hk : J L m ≤ k + 1 ∧ m + 1 ≤ k + 1
        · right; exact ⟨m, k, by omega, hn, by omega⟩
        · rcases h1 with h | ⟨i, j, hi, hij, h⟩
          · left; omega
          · by_cases hc : J L m ≤ m + 1
            · left; omega
            · right; exact ⟨i, j, by omega, hij, by omega⟩
      · by_cases him : i < m
        · have := h3 i j him hij; omega
        · obtain rfl : i = m := by omega
          rw [hn] at hij; cases hij; omega

theorem J_le_succ (L : List Link) (m : ℕ) : J L m ≤ J L (m + 1) := by
  show J L m ≤ max (m + 1) (max (J L m) (((nxt L m).map (· + 1)).getD 0)); omega

/-- `J` is non-decreasing. -/
theorem J_mono (L : List Link) {m m' : ℕ} (h : m ≤ m') : J L m ≤ J L m' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (J_le_succ L _)

theorem J_zero (L : List Link) : J L 0 = 0 := rfl

theorem J_le_length {L : List Link} {m : ℕ} (hm : m ≤ L.length) : J L m ≤ L.length := by
  rcases (J_spec L m).1 with h | ⟨i, j, -, hij, h⟩
  · omega
  · have := (nxt_lt hij).2; omega

/-- `J(r) = r`. -/
theorem J_length (L : List Link) : J L L.length = L.length :=
  le_antisymm (J_le_length le_rfl) (J_spec L _).2.1

/-- Every `k` with `m < k ≤ J(m)` (paper numbering) lies in the range `i < k ≤ nxt(i)` of some open link `i ≤ m`. -/
theorem J_cover (L : List Link) (m k : ℕ) (hmk : m ≤ k) (hk : k < J L m) :
    ∃ i j, i < m ∧ nxt L i = some j ∧ i < k ∧ k ≤ j := by
  rcases (J_spec L m).1 with h | ⟨i, j, hi, hij, h⟩
  · omega
  · exact ⟨i, j, hi, hij, by omega, by omega⟩

theorem mem_cuts {L : List Link} {m : ℕ} : m ∈ cuts L ↔ IsCut L m := by
  simp only [cuts, List.mem_filter, List.mem_range, decide_eq_true_eq, IsCut]; omega

theorem cuts_sorted (L : List Link) : (cuts L).Pairwise (· < ·) := List.pairwise_lt_range.filter _

/-- `0` and `r` are cut points. -/
theorem isCut_zero (L : List Link) : IsCut L 0 := ⟨Nat.zero_le _, rfl⟩

theorem isCut_length (L : List Link) : IsCut L L.length := ⟨le_rfl, J_length L⟩

/-! ## Intervals between consecutive elements of an increasing list -/

theorem mem_intervals : ∀ {l : List ℕ} {B : List ℕ}, l.Pairwise (· < ·) → B ∈ intervals l →
    ∃ c c', c ∈ l ∧ c' ∈ l ∧ c < c' ∧ B = List.range' c (c' - c)
  | c :: c' :: cs, B, hl, hB => by
    rw [intervals, List.mem_cons] at hB
    rcases hB with rfl | hB
    · exact ⟨c, c', List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..),
        List.rel_of_pairwise_cons hl (List.mem_cons_self ..), rfl⟩
    · obtain ⟨a, b, ha, hb, hab, rfl⟩ := mem_intervals (List.Pairwise.of_cons hl) hB
      exact ⟨a, b, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, hab, rfl⟩
  | [], _, _, hB => by simp [intervals] at hB
  | [_], _, _, hB => by simp [intervals] at hB

theorem intervals_flatten : ∀ {l : List ℕ} {lo hi : ℕ}, l.Pairwise (· < ·) → lo ∈ l → hi ∈ l →
    (∀ m ∈ l, lo ≤ m ∧ m ≤ hi) → (intervals l).flatten = List.range' lo (hi - lo)
  | [], _, _, _, hlo, _, _ => by simp at hlo
  | [c], lo, hi, _, hlo, hhi, _ => by
    simp only [List.mem_singleton] at hlo hhi; subst hlo hhi; simp [intervals]
  | c :: c' :: cs, lo, hi, hl, hlo, hhi, hb => by
    have hcc' : c < c' := List.rel_of_pairwise_cons hl (List.mem_cons_self ..)
    have hrest := List.Pairwise.of_cons hl
    have hlo' : lo = c := by
      have h1 := (hb c (List.mem_cons_self ..)).1
      rcases List.mem_cons.mp hlo with h | h
      · exact h
      · have := List.rel_of_pairwise_cons hl h; omega
    have hc'hi : c' ≤ hi := (hb c' (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
    have hhi' : hi ∈ c' :: cs := by
      rcases List.mem_cons.mp hhi with h | h
      · omega
      · exact h
    have hb' : ∀ m ∈ c' :: cs, c' ≤ m ∧ m ≤ hi := by
      intro m hm
      refine ⟨?_, (hb m (List.mem_cons_of_mem _ hm)).2⟩
      rcases List.mem_cons.mp hm with h | h
      · omega
      · exact (List.rel_of_pairwise_cons hrest h).le
    have happ : List.range' c (c' - c) ++ List.range' c' (hi - c') = List.range' c (hi - c) := by
      have := @List.range'_append_1 c (c' - c) (hi - c')
      rwa [show c + (c' - c) = c' by omega, show c' - c + (hi - c') = hi - c by omega] at this
    rw [intervals, List.flatten_cons, intervals_flatten hrest (List.mem_cons_self ..) hhi' hb', hlo', happ]

theorem intervals_same : ∀ {l : List ℕ} {x y : ℕ}, l.Pairwise (· < ·) →
    ((∃ B ∈ intervals l, x ∈ B ∧ y ∈ B) ↔ (∃ m ∈ l, m ≤ x) ∧ (∃ m ∈ l, x < m) ∧ ∀ m ∈ l, (x < m ↔ y < m))
  | [], x, y, _ => by simp [intervals]
  | [c], x, y, _ => by
    simp only [intervals, List.not_mem_nil, false_and, exists_false, List.mem_singleton, exists_eq_left, false_iff,
      not_and]
    intro h1 h2; omega
  | c :: c' :: cs, x, y, hl => by
    have hcc' : c < c' := List.rel_of_pairwise_cons hl (List.mem_cons_self ..)
    have hrest := List.Pairwise.of_cons hl
    have hgt : ∀ m ∈ c' :: cs, c' ≤ m := fun m hm => by
      rcases List.mem_cons.mp hm with h | h
      · omega
      · exact (List.rel_of_pairwise_cons hrest h).le
    have ih := intervals_same (x := x) (y := y) hrest
    simp only [intervals, List.mem_cons, exists_eq_or_imp, List.mem_range'_1, forall_eq_or_imp] at ih ⊢
    constructor
    · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | hB)
      · refine ⟨Or.inl h1, Or.inr (Or.inl (by omega)), by omega, by omega, fun m hm => ?_⟩
        have := hgt m (List.mem_cons_of_mem _ hm); omega
      · obtain ⟨hlo, hhi, hc', hall⟩ := ih.mp hB
        have hx : c' ≤ x := by
          rcases hlo with h | ⟨m, hm, h⟩
          · exact h
          · have := hgt m (List.mem_cons_of_mem _ hm); omega
        have hy : c' ≤ y := by
          rcases hlo with h | ⟨m, hm, h⟩
          · by_contra hc; exact absurd (hc'.mpr (by omega)) (by omega)
          · have := hgt m (List.mem_cons_of_mem _ hm)
            by_contra hc; exact absurd ((hall m hm).mpr (by omega)) (by omega)
        refine ⟨Or.inr (Or.inl hx), Or.inr hhi, by omega, hc', hall⟩
    · rintro ⟨hlo, hhi, hc, hc', hall⟩
      by_cases hxc' : x < c'
      · have hyc' : y < c' := hc'.mp hxc'
        have hcx : c ≤ x := by
          rcases hlo with h | h | ⟨m, hm, h⟩
          · exact h
          · omega
          · have := hgt m (List.mem_cons_of_mem _ hm); omega
        exact Or.inl ⟨⟨hcx, by omega⟩, by omega, by omega⟩
      · refine Or.inr (ih.mpr ⟨Or.inl (by omega), ?_, hc', hall⟩)
        rcases hhi with h | h
        · omega
        · exact h

/-! ## The blocks partition the links -/

/-- The blocks partition `{1, …, r}`: in order, they list the positions `0, …, r - 1`, and none is empty. -/
theorem blocks_partition (L : List Link) : (blocks L).flatten = List.range L.length ∧ ∀ B ∈ blocks L, B ≠ [] := by
  refine ⟨?_, fun B hB => ?_⟩
  · rw [blocks, intervals_flatten (cuts_sorted L) (mem_cuts.mpr (isCut_zero L)) (mem_cuts.mpr (isCut_length L))
      (fun m hm => ⟨Nat.zero_le m, (mem_cuts.mp hm).1⟩), Nat.sub_zero, List.range_eq_range']
  · obtain ⟨c, c', -, -, hcc', rfl⟩ := mem_intervals (cuts_sorted L) hB
    exact List.ne_nil_of_length_pos (by simp; omega)

/-- Two positions lie in one block exactly when both are links and no cut point separates them. -/
theorem same_block_iff {L : List Link} {a b : ℕ} :
    (∃ B ∈ blocks L, a ∈ B ∧ b ∈ B) ↔ a < L.length ∧ b < L.length ∧ ∀ m, IsCut L m → (a < m ↔ b < m) := by
  rw [blocks, intervals_same (cuts_sorted L)]
  simp only [mem_cuts]
  constructor
  · rintro ⟨-, ⟨m, hm, ham⟩, hall⟩
    have h1 : a < L.length := by have := hm.1; omega
    exact ⟨h1, (hall _ (isCut_length L)).mp h1, hall⟩
  · rintro ⟨ha, -, hall⟩
    exact ⟨⟨0, isCut_zero L, Nat.zero_le a⟩, ⟨L.length, isCut_length L, ha⟩, hall⟩

/-! ## Lemma 4.8 -/

/-- Lemma 4.8(a): if `i` is open, no `m` with `i ≤ m < nxt(i)` (paper numbering) is a cut point. -/
theorem open_no_cut {L : List Link} {i j : ℕ} (h : nxt L i = some j) : ∀ m, i < m → m ≤ j → ¬ IsCut L m := by
  intro m him hmj hc
  have := (J_spec L m).2.2 i j him h
  have := hc.2; omega

theorem same_label_no_cut_aux {L : List Link} :
    ∀ n a b (ha : a < L.length) (hb : b < L.length), a ≤ b → b - a ≤ n → L[a].z = L[b].z →
      ∀ m, IsCut L m → (a < m ↔ b < m) := by
  intro n
  induction n with
  | zero => intro a b ha hb hab hn _ m _; omega
  | succ n ih =>
    intro a b ha hb hab hn he m hm
    by_cases heq : a = b
    · subst heq; exact Iff.rfl
    obtain ⟨j, hj, hjb⟩ := nxt_exists (by omega) hb he
    obtain ⟨haj, hjL⟩ := nxt_lt hj
    have hlj : L[j].z = L[b].z := ((nxt_eq_some_iff haj hjL).mp hj).1.trans he
    have hjb' := ih j b hjL hb hjb (by omega) hlj m hm
    have hno := open_no_cut hj m
    constructor
    · intro ham
      by_cases hmj : m ≤ j
      · exact absurd hm (hno ham hmj)
      · exact hjb'.mp (by omega)
    · intro hbm; have := hjb'.mpr hbm; omega

/-- No cut point separates two links with the same label. -/
theorem same_label_no_cut {L : List Link} {a b : ℕ} (ha : a < L.length) (hb : b < L.length) (he : L[a].z = L[b].z) :
    ∀ m, IsCut L m → (a < m ↔ b < m) := by
  rcases le_total a b with hab | hba
  · exact same_label_no_cut_aux (b - a) a b ha hb hab le_rfl he
  · intro m hm; exact (same_label_no_cut_aux (a - b) b a hb ha hba le_rfl he.symm m hm).symm

/-- Lemma 4.8(b): all links with a given label lie in one block. -/
theorem same_label_block {L : List Link} {a b : ℕ} (ha : a < L.length) (hb : b < L.length) (he : L[a].z = L[b].z) :
    ∃ B ∈ blocks L, a ∈ B ∧ b ∈ B :=
  same_block_iff.mpr ⟨ha, hb, same_label_no_cut ha hb he⟩

/-- Lemma 4.8(c): the first link of a block is the first link with its label (`prv_eq_none_iff`). -/
theorem block_head_first {L : List Link} : ∀ B ∈ blocks L, ∀ h : B ≠ [], prv L (B.head h) = none := by
  intro B hB h
  obtain ⟨c, c', hc, -, hcc', rfl⟩ := mem_intervals (cuts_sorted L) hB
  rw [List.head_eq_getElem, List.getElem_range', Nat.one_mul, Nat.add_zero]
  cases hp : prv L c with
  | none => rfl
  | some k =>
    have hn := prv_eq_some_iff.mp hp
    obtain ⟨hk, hcL, hl⟩ := nxt_label hn
    have hkc := (nxt_lt hn).1
    have := same_label_no_cut hk hcL hl.symm c (mem_cuts.mp hc)
    omega

end Zimin.F42.BlockWalks

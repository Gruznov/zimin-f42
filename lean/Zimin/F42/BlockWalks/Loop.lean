import Zimin.F42.BlockWalks.Spaced
import Zimin.F42.BlockWalks.Data

/-!
# Loop words and loops (paper, Definition 4.1 and Lemma 4.2)

The loop word `Y_d(z) = z[1..d] z` is `loopWord z d = z.take d ++ z`. The paper scans `♭Y` (the word without its first
letter) and reports positions in the coordinates of `Y`; here the scan of `♭Y = (loopWord z d).tail` is read in its own
zero-based coordinates, so the paper's position `x` of `Y` is the position `x - 2` of `♭Y`, and the link occupying the
paper's `[d+1, d+|z|]` is the link with start `d - 1` and (half-open) end `d + |z| - 1`.

A triple `(y, z, λ)` is a pair of words and a number; `IsTriple` is membership in `𝒯` (Definition 3.12). The triples of
a list of links `l₁, l₂, …` preceded by a label `y` are `(y, z(l₁), λ(l₁)), (z(l₁), z(l₂), λ(l₂)), …` (`chainTriples`).
-/

namespace Zimin.F42.BlockWalks
open Words

/-- The loop word `Y_d(z) = z[1..d] z` (Definition 4.1). -/
def loopWord (z : Word) (d : ℕ) : Word := z.take d ++ z

/-- The triples of the links `M` preceded by the label `y`: the source of each triple is the label before its link. -/
def chainTriples (y : Word) : List Link → List (Word × Word × ℕ)
  | [] => []
  | l :: M => (y, l.z, l.adv) :: chainTriples l.z M

/-- `(y, z, λ) ∈ 𝒯` (Definition 3.12): `y, z ∈ 𝒵` and a boundary word `B` has `lab(B) = z`, `|B| - |z| + 1 = λ` and the
proper prefix `♭y`. (`z ∈ 𝒵` follows from `lab(B) = z`; the body is the one of `Triple` in the label-data
definitions.) -/
def IsTriple (y z : Word) (lam : ℕ) : Prop :=
  FactorMinimal3 y ∧ ∃ B, Boundary3 B ∧ ShortestSuffix3 B z ∧ lam = B.length - z.length + 1 ∧
    y.tail <+: B ∧ y.tail.length < B.length

/-- Definition 4.1: `T = Loop(z, d)`, for `z ∈ 𝒵` and `d ∈ Dist(z)`. `L` is the scan of `♭Y`, its link `k` occupies the
paper's `[d+1, d+|z|]` of `Y` (start `d - 1`, end `d + |z| - 1` in `♭Y`), and `T` lists the triples of the links
`0, …, k` preceded by `z`. -/
def IsLoop (z : Word) (d : ℕ) (T : List (Word × Word × ℕ)) : Prop :=
  FactorMinimal3 z ∧ Dist z d ∧ ∃ L k, ∃ hk : k < L.length, IsScan (loopWord z d).tail L ∧ L[k].s + 1 = d ∧
    L[k].e + 1 = d + z.length ∧ T = chainTriples z (L.take (k + 1))

/-! ## Factors and the loop word -/

/-- `(seg W a b).tail = seg W (a + 1) b`. -/
theorem seg_tail_left (W : Word) (a b : ℕ) : (seg W a b).tail = seg W (a + 1) b := by
  simp only [seg, List.tail_drop]

/-- The factors of `♭W` are factors of `W`, shifted by one. -/
theorem seg_tail_word (W : Word) (a b : ℕ) : seg W.tail a b = seg W (a + 1) (b + 1) := by
  apply List.ext_getElem?; intro k
  rw [seg_getElem?, seg_getElem?, ← List.drop_one, List.getElem?_drop]
  by_cases hk : a + k < b
  · rw [if_pos hk, if_pos (by omega), show 1 + (a + k) = a + 1 + k by omega]
  · rw [if_neg hk, if_neg (by omega)]

theorem occursAt_tail {v W : Word} {a : ℕ} (h : OccursAt v W (a + 1)) : OccursAt v W.tail a := by
  obtain ⟨hl, hs⟩ := occursAt_iff.mp h
  refine occursAt_iff.mpr ⟨by rw [List.length_tail]; omega, ?_⟩
  rw [seg_tail_word, show a + v.length + 1 = a + 1 + v.length by omega]; exact hs

theorem dist_bounds {z : Word} {d : ℕ} (hz : FactorMinimal3 z) (hd : Dist z d) : 1 ≤ d ∧ d ≤ z.length := by
  have := instance3_length_pos hz.1
  rcases hd with ⟨h1, h2, _⟩ | rfl <;> omega

theorem loopWord_length {z : Word} {d : ℕ} (h : d ≤ z.length) : (loopWord z d).length = d + z.length := by
  simp only [loopWord, List.length_append, List.length_take]; omega

/-- `z` occurs in `Y_d(z)` at the position `d` (the paper's `d + 1`). -/
theorem loopWord_seg_snd {z : Word} {d : ℕ} (h : d ≤ z.length) : seg (loopWord z d) d (d + z.length) = z := by
  apply List.ext_getElem?; intro k
  rw [seg_getElem?, loopWord, List.getElem?_append, List.length_take]
  by_cases hk : k < z.length
  · rw [if_pos (by omega), if_neg (by omega), show d + k - min d z.length = k by omega]
  · rw [if_neg (by omega), List.getElem?_eq_none (by omega)]

/-- `z` occurs in `Y_d(z)` at the position `0` (the paper's `1`), because `d` is a period of `z` or `d = |z|`. -/
theorem loopWord_seg_fst {z : Word} {d : ℕ} (hd : Dist z d) (h : d ≤ z.length) :
    seg (loopWord z d) 0 z.length = z := by
  apply List.ext_getElem?; intro k
  rw [seg_getElem?, loopWord, List.getElem?_append, List.length_take, Nat.zero_add]
  by_cases hk : k < z.length
  · rw [if_pos hk]
    by_cases hkd : k < min d z.length
    · rw [if_pos hkd, List.getElem?_take, if_pos (by omega)]
    · rw [if_neg hkd]
      rcases hd with ⟨_, _, hper⟩ | rfl
      · rw [hper (k - min d z.length) (by omega), show k - min d z.length + d = k by omega]
      · omega
  · rw [if_neg hk, List.getElem?_eq_none (by omega)]

/-- The occurrences of labels in `Y_d(z)`: the two occurrences of `z`, at `0` and `d`, and occurrences that start before
`d` and end after `|z|`. -/
theorem loopWord_label_occ {z x : Word} {d a : ℕ} (hz : FactorMinimal3 z) (hd : Dist z d) (hx : FactorMinimal3 x)
    (ho : OccursAt x (loopWord z d) a) : (x = z ∧ (a = 0 ∨ a = d)) ∨ (a < d ∧ z.length < a + x.length) := by
  obtain ⟨h1, hdz⟩ := dist_bounds hz hd
  obtain ⟨hl, hs⟩ := occursAt_iff.mp ho
  rw [loopWord_length hdz] at hl
  have key : ∀ b, b + z.length ≤ d + z.length → seg (loopWord z d) b (b + z.length) = z → b ≤ a →
      a + x.length ≤ b + z.length → x = z ∧ a = b := by
    intro b hb hbz hba hab
    have hinf := seg_infix (W := loopWord z d) hba (show a ≤ a + x.length by omega) hab
      (by rw [loopWord_length hdz]; exact hb)
    rw [hs, hbz] at hinf
    have hf : Factor x z := (factor_iff_infix _ _).mpr hinf
    have hlen : x.length = z.length := by
      have := factor_length hf
      by_contra hne
      exact hz.2 x hf (by omega) hx.1
    refine ⟨?_, by omega⟩
    calc x = seg (loopWord z d) a (a + x.length) := hs.symm
      _ = seg (loopWord z d) b (b + z.length) := by rw [hlen, show a = b by omega]
      _ = z := hbz
  by_cases hA : a + x.length ≤ z.length
  · obtain ⟨hxz, ha⟩ := key 0 (by omega) (by rw [Nat.zero_add]; exact loopWord_seg_fst hd hdz) (Nat.zero_le a) (by omega)
    exact Or.inl ⟨hxz, Or.inl ha⟩
  · by_cases hB : d ≤ a
    · obtain ⟨hxz, ha⟩ := key d le_rfl (loopWord_seg_snd hdz) hB (by omega)
      exact Or.inl ⟨hxz, Or.inr ha⟩
    · exact Or.inr ⟨by omega, by omega⟩

/-! ## Lemma 4.2 -/

/-- Lemma 4.2(a): `Y_d(z)` is `Z₄`-free. -/
theorem loopWord_free4 {z : Word} {d : ℕ} (hz : FactorMinimal3 z) (hd : Dist z d) : Free 4 (loopWord z d) := by
  obtain ⟨h1, hdz⟩ := dist_bounds hz hd
  intro hc
  obtain ⟨x, p, p', hx, hp, hp', hgap⟩ := contains4_iff_spaced.mp hc
  rcases loopWord_label_occ hz hd hx hp with ⟨hxz, hp0 | hpd⟩ | ⟨hpd, hpz⟩ <;>
    rcases loopWord_label_occ hz hd hx hp' with ⟨hxz', hq0 | hqd⟩ | ⟨hqd, hqz⟩ <;>
    first | omega | (subst hxz; omega)

/-- Distinct links of a scan have distinct starts. -/
theorem scan_s_inj {W : Word} {L : List Link} (h : IsScan W L) {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    (hs : L[i].s = L[j].s) : i = j := by
  have hmono := List.pairwise_iff_getElem.mp (scan_mono h)
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · have := (hmono i j hi hj hij).1; omega
  · rfl
  · have := (hmono j i hj hi hij).1; omega

/-- Lemma 4.2(b): the scan of `♭Y` has a link occupying the paper's `[d+1, d+|z|]` (start `d - 1`, end `d + |z| - 1` in
`♭Y`), and its label is `z`. -/
theorem loop_link {z : Word} {d : ℕ} (hz : FactorMinimal3 z) (hd : Dist z d) {L : List Link}
    (h : IsScan (loopWord z d).tail L) :
    ∃ k, ∃ hk : k < L.length, L[k].s + 1 = d ∧ L[k].e + 1 = d + z.length ∧ L[k].z = z := by
  obtain ⟨h1, hdz⟩ := dist_bounds hz hd
  have ho : OccursAt z (loopWord z d).tail (d - 1) := by
    apply occursAt_tail
    rw [Nat.sub_add_cancel h1]
    exact occursAt_iff.mpr ⟨by rw [loopWord_length hdz], loopWord_seg_snd hdz⟩
  obtain ⟨m, hm, hs, he, hzm⟩ := scan_occ_link h hz ho
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
  exact ⟨k, hk, by omega, by omega, hzm⟩

/-- Lemma 4.2(b): `Loop(z, d)` is well defined. -/
theorem loop_exists_unique {z : Word} {d : ℕ} (hz : FactorMinimal3 z) (hd : Dist z d) : ∃! T, IsLoop z d T := by
  obtain ⟨L, hL, hLu⟩ := scan_exists_unique (loopWord z d).tail
  obtain ⟨k, hk, hks, hke, -⟩ := loop_link hz hd hL
  refine ⟨chainTriples z (L.take (k + 1)), ⟨hz, hd, L, k, hk, hL, hks, hke, rfl⟩, ?_⟩
  rintro T ⟨-, -, L', k', hk', hL', hks', hke', rfl⟩
  obtain rfl := hLu L' hL'
  obtain rfl := scan_s_inj hL hk' hk (by omega)
  rfl

/-! ## The triples of a list of links -/

theorem chainTriples_length (y : Word) (M : List Link) : (chainTriples y M).length = M.length := by
  induction M generalizing y with
  | nil => rfl
  | cons l M ih => simp [chainTriples, ih]

theorem chainTriples_tgt (y : Word) (M : List Link) : (chainTriples y M).map (fun t => t.2.1) = M.map Link.z := by
  induction M generalizing y with
  | nil => rfl
  | cons l M ih => simp [chainTriples, ih]

theorem chainTriples_adv (y : Word) (M : List Link) : (chainTriples y M).map (fun t => t.2.2) = M.map Link.adv := by
  induction M generalizing y with
  | nil => rfl
  | cons l M ih => simp [chainTriples, ih]

theorem chainTriples_chain (y : Word) (M : List Link) :
    ∀ i (hi : i + 1 < (chainTriples y M).length), (chainTriples y M)[i].2.1 = (chainTriples y M)[i + 1].1 := by
  induction M generalizing y with
  | nil => intro i hi; simp [chainTriples] at hi
  | cons l M ih =>
    intro i hi
    cases M with
    | nil => simp [chainTriples] at hi
    | cons m M =>
      cases i with
      | zero => rfl
      | succ i => exact ih l.z i (by simpa [chainTriples] using hi)

theorem chainTriples_take (y : Word) (M : List Link) (n : ℕ) : chainTriples y (M.take n) = (chainTriples y M).take n := by
  induction M generalizing y n with
  | nil => simp [chainTriples]
  | cons l M ih =>
    cases n with
    | zero => rfl
    | succ n => simp [chainTriples, ih]

/-- Every triple of `chainTriples y M` has a property `P` if the first one has it and the triples of consecutive links
of `M` have it. -/
theorem chainTriples_forall {P : Word → Word → ℕ → Prop} (y : Word) (M : List Link)
    (h0 : ∀ hM : 0 < M.length, P y M[0].z M[0].adv)
    (h1 : ∀ i (hi : i + 1 < M.length), P M[i].z M[i + 1].z M[i + 1].adv) :
    ∀ t ∈ chainTriples y M, P t.1 t.2.1 t.2.2 := by
  induction M generalizing y with
  | nil => simp [chainTriples]
  | cons l M ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h0 (by simp)
    · refine ih l.z (fun hM => h1 0 (by simp; omega)) (fun i hi => h1 (i + 1) (by simp; omega)) t ht

/-! ## The triples of a loop -/

theorem ScanFrom.adv_sum_take {W : Word} {q : ℕ} {L : List Link} (h : ScanFrom W q L) :
    ∀ k (hk : k < L.length), ((L.take (k + 1)).map Link.adv).sum = L[k].s + 1 - q := by
  induction h with
  | stop _ => intro k hk; simp at hk
  | @link q m L hm ht ih =>
    intro k hk
    have hpm := hm.1; have hms := hm.occ.1
    cases k with
    | zero => simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.getElem_cons_zero, Link.adv]; omega
    | succ k =>
      have hk' : k < L.length := by simp at hk; omega
      have := ih k hk'
      have hp := ht.p_le L[k] (List.getElem_mem hk')
      have hs := (ScanFrom.links ht L[k] (List.getElem_mem hk')).occ.1
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      rw [this, Link.adv]; omega

/-- The first triple of a loop, `(z, y₁, λ'₁)`, is a transition triple: `♭z` is `Z₃`-free and begins `♭Y`. -/
theorem loop_first_triple {z : Word} {d : ℕ} (hz : FactorMinimal3 z) (hd : Dist z d) {L : List Link}
    (h : IsScan (loopWord z d).tail L) (hL : 0 < L.length) : IsTriple z L[0].z L[0].adv := by
  obtain ⟨h1, hdz⟩ := dist_bounds hz hd
  have hpos := instance3_length_pos hz.1
  have hWl : (loopWord z d).tail.length = d + z.length - 1 := by rw [List.length_tail, loopWord_length hdz]
  have hpre : seg (loopWord z d).tail 0 (z.length - 1) = z.tail := by
    rw [seg_tail_word, Nat.sub_add_cancel (show 1 ≤ z.length by omega), ← seg_tail_left, loopWord_seg_fst hd hdz]
  have hmem := List.getElem_mem hL
  have hf := ScanFrom.links h L[0] hmem
  have heN := hf.e_le
  have hlt := ScanFrom.free_lt_e h L[0] hmem (z.length - 1) (by rw [hWl]; omega)
    (by rw [hpre]; exact minimal_tail_free hz)
  have hp0 : L[0].p = 0 := (scan_restarts h).1 hL
  obtain ⟨hB, hzB, -, -, hadv, -, -⟩ := scan_links h L[0] hmem
  rw [hp0] at hB hzB hadv
  refine ⟨hz, seg (loopWord z d).tail 0 L[0].e, hB, hzB, hadv, ?_, ?_⟩
  · have := seg_prefix (W := (loopWord z d).tail) (p := 0) hlt.le heN
    rwa [hpre] at this
  · rw [seg_length]; have := List.length_tail (l := z); omega

theorem getLast?_take_succ {α : Type} (L : List α) {k : ℕ} (hk : k < L.length) : (L.take (k + 1)).getLast? = some L[k] := by
  rw [List.take_succ, List.getElem?_eq_getElem hk, Option.toList_some, List.getLast?_concat]

/-- Lemma 4.2(b): the last triple of `Loop(z, d)` leads to `z`. -/
theorem loop_last {z : Word} {d : ℕ} {T : List (Word × Word × ℕ)} (hT : IsLoop z d T) :
    (T.getLast?.map fun t => t.2.1) = some z := by
  obtain ⟨hz, hd, L, k, hk, h, hks, hke, rfl⟩ := hT
  obtain ⟨k', hk', hks', -, hz'⟩ := loop_link hz hd h
  obtain rfl := scan_s_inj h hk' hk (by omega)
  rw [← List.getLast?_map, chainTriples_tgt, List.getLast?_map, getLast?_take_succ L hk', Option.map_some', hz']

/-- Lemma 4.2(c): every triple of `Loop(z, d)` belongs to `𝒯`; the first has source `z`; the target of each triple is
the source of the next; and the advances of its triples sum to `d`. -/
theorem loop_triples {z : Word} {d : ℕ} {T : List (Word × Word × ℕ)} (hT : IsLoop z d T) :
    (∀ t ∈ T, IsTriple t.1 t.2.1 t.2.2) ∧ (T.head?.map fun t => t.1) = some z ∧
      (∀ i (hi : i + 1 < T.length), T[i].2.1 = T[i + 1].1) ∧ (T.map fun t => t.2.2).sum = d := by
  obtain ⟨hz, hd, L, k, hk, h, hks, hke, rfl⟩ := hT
  refine ⟨?_, ?_, chainTriples_chain z _, ?_⟩
  · intro t ht
    rw [chainTriples_take] at ht
    exact chainTriples_forall (P := IsTriple) z L (fun hL => loop_first_triple hz hd h hL)
      (fun i hi => scan_triples h i hi) t (List.mem_of_mem_take ht)
  · obtain ⟨l, M, hlM⟩ := List.exists_cons_of_ne_nil
      (show L.take (k + 1) ≠ [] from List.ne_nil_of_length_pos (by rw [List.length_take]; omega))
    rw [hlM]; rfl
  · rw [chainTriples_adv, ScanFrom.adv_sum_take h k hk]; omega

end Zimin.F42.BlockWalks

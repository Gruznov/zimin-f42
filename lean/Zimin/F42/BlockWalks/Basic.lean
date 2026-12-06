import Zimin.F42.BlockWalks.Defs

/-!
# The scan: existence, uniqueness and Lemma 3.6 (paper)
-/

namespace Zimin.F42.BlockWalks
open Words

/-! ## Factors `seg W a b` -/

theorem seg_getElem? (W : Word) (a b k : ℕ) :
    (seg W a b)[k]? = if a + k < b then W[a + k]? else none := by
  simp only [seg, List.getElem?_drop, List.getElem?_take]

theorem seg_length (W : Word) (a b : ℕ) : (seg W a b).length = min b W.length - a := by
  simp only [seg, List.length_drop, List.length_take]

theorem seg_nil {W : Word} {a b : ℕ} (h : b ≤ a) : seg W a b = [] :=
  List.length_eq_zero_iff.mp (by rw [seg_length]; omega)

theorem seg_full (W : Word) (a : ℕ) : seg W a W.length = W.drop a := by
  simp only [seg, List.take_length]

theorem seg_append {W : Word} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ W.length) :
    seg W a b ++ seg W b c = seg W a c := by
  apply List.ext_getElem?; intro k
  have hl : (seg W a b).length = b - a := by rw [seg_length]; omega
  rw [List.getElem?_append, hl, seg_getElem?, seg_getElem?, seg_getElem?]
  by_cases hk : k < b - a
  · rw [if_pos hk, if_pos (by omega), if_pos (by omega)]
  · rw [if_neg hk, show b + (k - (b - a)) = a + k by omega]

theorem seg_prefix {W : Word} {p e e' : ℕ} (h : e ≤ e') (h' : e' ≤ W.length) : seg W p e <+: seg W p e' := by
  by_cases hp : p ≤ e
  · rw [← seg_append hp h h']; exact List.prefix_append _ _
  · rw [seg_nil (by omega)]; exact List.nil_prefix

theorem seg_suffix {W : Word} {a a' b : ℕ} (h : a ≤ a') (h' : a' ≤ b) (hb : b ≤ W.length) :
    seg W a' b <:+ seg W a b := by
  rw [← seg_append h h' hb]; exact List.suffix_append _ _

theorem seg_infix {W : Word} {a' a b b' : ℕ} (h1 : a' ≤ a) (h2 : a ≤ b) (h3 : b ≤ b') (h4 : b' ≤ W.length) :
    seg W a b <:+: seg W a' b' := by
  rw [← seg_append (show a' ≤ b by omega) h3 h4, ← seg_append h1 h2 (by omega)]
  exact List.infix_append _ _ _

theorem seg_prefix_drop (W : Word) (a b : ℕ) : seg W a b <+: W.drop a := by
  rw [seg, List.drop_take]; exact List.take_prefix _ _

theorem seg_factor_drop (W : Word) (a b : ℕ) : Factor (seg W a b) (W.drop a) :=
  (factor_iff_infix _ _).mpr (seg_prefix_drop W a b).isInfix

theorem seg_factor {W : Word} {a b : ℕ} (h : a ≤ b) (hb : b ≤ W.length) : Factor (seg W a b) W := by
  have := seg_infix (W := W) (Nat.zero_le a) h hb le_rfl
  rw [seg_full, List.drop_zero] at this
  exact (factor_iff_infix _ _).mpr this

/-- A suffix of `W[p, e)` of length `k` is `W[e - k, e)`. -/
theorem suffix_eq_seg {W z : Word} {p e : ℕ} (hs : z <:+ seg W p e) (hpe : p ≤ e) (he : e ≤ W.length) :
    p + z.length ≤ e ∧ z = seg W (e - z.length) e := by
  have hl : (seg W p e).length = e - p := by rw [seg_length]; omega
  have hle := hs.length_le
  have hz := List.suffix_iff_eq_drop.mp hs
  rw [hl] at hz
  refine ⟨by omega, hz.trans ?_⟩
  apply List.ext_getElem?; intro k
  rw [List.getElem?_drop, seg_getElem?, seg_getElem?, show p + (e - p - z.length + k) = e - z.length + k by omega]

theorem occursAt_iff {v W : Word} {a : ℕ} :
    OccursAt v W a ↔ a + v.length ≤ W.length ∧ seg W a (a + v.length) = v := by
  constructor
  · rintro ⟨_, t, ht⟩
    have hl : (W.drop a).length = v.length + t.length := by rw [ht, List.length_append]
    rw [List.length_drop] at hl
    refine ⟨by omega, ?_⟩
    apply List.ext_getElem?; intro k
    rw [seg_getElem?, ← List.getElem?_drop, ht, List.getElem?_append]
    by_cases hk : k < v.length
    · rw [if_pos (by omega), if_pos hk]
    · rw [if_neg (by omega), List.getElem?_eq_none (by omega)]
  · rintro ⟨hl, hs⟩
    refine ⟨by omega, W.drop (a + v.length), ?_⟩
    apply List.ext_getElem?; intro k
    rw [List.getElem?_drop, List.getElem?_append]
    by_cases hk : k < v.length
    · rw [if_pos hk, ← hs, seg_getElem?, if_pos (by omega)]
    · rw [if_neg hk, List.getElem?_drop, show a + v.length + (k - v.length) = a + k by omega]

theorem instance3_length_pos {z : Word} (h : Instance 3 z) : 0 < z.length :=
  List.length_pos_iff.mpr (instance_nonempty (n := 2) h)

theorem not_contains_nil : ¬ Contains 3 [] := free_nil

/-- Lemma 3.2(b) in the form used here: the label without its first letter is `Z₃`-free. -/
theorem minimal_tail_free {z : Word} (hz : FactorMinimal3 z) : Free 3 z.tail := by
  rintro ⟨y, hy, hf⟩
  have hpos := instance3_length_pos hz.1
  have hyl := factor_length hf
  rw [List.length_tail] at hyl
  exact hz.2 y (factor_trans hf ((factor_iff_infix _ _).mpr (List.tail_suffix z).isInfix)) (by omega) hy

/-! ## One link -/

theorem boundary_of_least {W : Word} {p e : ℕ} (hpe : p < e) (he : e ≤ W.length)
    (hc : Contains 3 (seg W p e)) (hmin : ¬ Contains 3 (seg W p (e - 1))) : Boundary3 (seg W p e) := by
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp (show (seg W (e - 1) e).length = 1 by rw [seg_length]; omega)
  refine ⟨seg W p (e - 1), b, ?_, hmin, hc⟩
  rw [← hb, seg_append (by omega) (by omega) he]

namespace FirstLink
variable {W : Word} {p : ℕ} {l : Link}

theorem p_lt_e (h : FirstLink W p l) : p < l.e := by
  by_contra hc
  have := h.2.2.1
  rw [seg_nil (by omega)] at this
  exact not_contains_nil this

theorem boundary (h : FirstLink W p l) : Boundary3 (seg W p l.e) :=
  boundary_of_least h.p_lt_e h.2.1 h.2.2.1 (h.2.2.2.1 _ (by have := h.p_lt_e; omega))

theorem minimal (h : FirstLink W p l) : FactorMinimal3 l.z :=
  boundary_shortest_minimal h.boundary h.2.2.2.2.1

theorem occ (h : FirstLink W p l) : p ≤ l.s ∧ l.s < l.e ∧ seg W l.s l.e = l.z := by
  have hpe := h.p_lt_e
  obtain ⟨_, he, _, _, hz, hs⟩ := h
  obtain ⟨hle, heq⟩ := suffix_eq_seg hz.1 (by omega) he
  have := instance3_length_pos hz.2.1
  refine ⟨by omega, by omega, ?_⟩
  rw [heq, show l.e - l.z.length = l.s by omega]

theorem e_le (h : FirstLink W p l) : l.e ≤ W.length := h.2.1

theorem seg_length_eq (h : FirstLink W p l) : (seg W p l.e).length = l.e - p := by
  rw [seg_length]; have := h.2.1; omega

theorem adv_eq (h : FirstLink W p l) : l.adv = (seg W p l.e).length - l.z.length + 1 ∧ 1 ≤ l.adv := by
  have := h.occ; have hp := h.1; have hs := h.2.2.2.2.2
  rw [h.seg_length_eq, Link.adv]; constructor <;> omega

/-- `W[s+1, e)` is the label without its first letter. -/
theorem tail_eq (h : FirstLink W p l) : seg W (l.s + 1) l.e = l.z.tail := by
  obtain ⟨_, _, hz⟩ := h.occ
  apply List.ext_getElem?; intro k
  rw [List.getElem?_tail, ← hz, seg_getElem?, seg_getElem?, show l.s + (k + 1) = l.s + 1 + k by omega]

theorem tail_free (h : FirstLink W p l) : Free 3 (seg W (l.s + 1) l.e) := by
  rw [h.tail_eq]; exact minimal_tail_free h.minimal

theorem not_free (h : FirstLink W p l) : ¬ Free 3 (W.drop p) := fun hf =>
  free_factor hf (seg_factor_drop W p l.e) h.2.2.1

theorem unique {a b : Link} (ha : FirstLink W p a) (hb : FirstLink W p b) : a = b := by
  have he : a.e = b.e := by
    rcases Nat.lt_trichotomy a.e b.e with hlt | heq | hgt
    · exact absurd ha.2.2.1 (hb.2.2.2.1 _ hlt)
    · exact heq
    · exact absurd hb.2.2.1 (ha.2.2.2.1 _ hgt)
  have hz : a.z = b.z := shortest_unique ha.2.2.2.2.1 (he ▸ hb.2.2.2.2.1)
  have hs : a.s = b.s := by have := ha.2.2.2.2.2; have := hb.2.2.2.2.2; rw [hz] at *; omega
  have hp : a.p = b.p := ha.1.trans hb.1.symm
  cases a; cases b; simp_all

end FirstLink

theorem firstLink_exists {W : Word} {p : ℕ} (h : ¬ Free 3 (W.drop p)) : ∃ l, FirstLink W p l := by
  classical
  have hN : Contains 3 (seg W p W.length) := by rw [seg_full]; exact Classical.not_not.mp h
  have ex : ∃ e, e ≤ W.length ∧ Contains 3 (seg W p e) := ⟨_, le_rfl, hN⟩
  obtain ⟨heN, hc⟩ := Nat.find_spec ex
  have hmin : ∀ e', e' < Nat.find ex → ¬ Contains 3 (seg W p e') :=
    fun e' he' hc' => Nat.find_min ex he' ⟨by omega, hc'⟩
  have hpe : p < Nat.find ex := by
    by_contra hc'
    rw [seg_nil (by omega)] at hc
    exact not_contains_nil hc
  have hB := boundary_of_least hpe heN hc (hmin _ (by omega))
  obtain ⟨z, hz⟩ := boundary_shortest_exists hB
  have hzl := hz.1.length_le
  rw [seg_length] at hzl
  exact ⟨⟨p, Nat.find ex - z.length, Nat.find ex, z⟩, rfl, heN, hc, hmin, hz, by simp only; omega⟩

/-! ## The scan exists and is unique -/

theorem ScanFrom.links {W : Word} {q : ℕ} {L : List Link} (h : ScanFrom W q L) : ∀ l ∈ L, FirstLink W l.p l := by
  induction h with
  | stop _ => simp
  | link hl _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hl.1 ▸ hl
    · exact ih x hx

theorem scanFrom_exists (W : Word) (p : ℕ) : ∃ L, ScanFrom W p L := by
  by_cases h : Free 3 (W.drop p)
  · exact ⟨[], .stop h⟩
  · obtain ⟨l, hl⟩ := firstLink_exists h
    have h1 := hl.occ; have h2 := hl.e_le
    obtain ⟨L, hL⟩ := scanFrom_exists W (l.s + 1)
    exact ⟨l :: L, .link hl hL⟩
termination_by W.length + 1 - p
decreasing_by omega

theorem scanFrom_unique {W : Word} {p : ℕ} {L L' : List Link} (h : ScanFrom W p L) (h' : ScanFrom W p L') :
    L = L' := by
  induction h generalizing L' with
  | stop hf =>
    cases h' with
    | stop _ => rfl
    | link hl _ => exact absurd hf hl.not_free
  | link hl _ ih =>
    cases h' with
    | stop hf => exact absurd hf hl.not_free
    | link hl' ht' =>
      obtain rfl := FirstLink.unique hl hl'
      rw [ih ht']

/-- Definition 3.5 defines one scan for every binary word. -/
theorem scan_exists_unique (W : Word) : ∃! L, IsScan W L := by
  obtain ⟨L, hL⟩ := scanFrom_exists W 0
  exact ⟨L, hL, fun L' h' => scanFrom_unique h' hL⟩

/-! ## Lemma 3.6 -/

/-- Lemma 3.6(a): each `B_i` is a boundary word with label `z_i ∈ 𝒵`, `p_i ≤ s_i`, and
`λ_i = |B_i| - |z_i| + 1 ≥ 1`; the label occupies `[s_i, e_i)`. -/
theorem scan_links {W : Word} {L : List Link} (h : IsScan W L) : ∀ l ∈ L,
    Boundary3 (seg W l.p l.e) ∧ ShortestSuffix3 (seg W l.p l.e) l.z ∧ FactorMinimal3 l.z ∧ l.p ≤ l.s ∧
      l.adv = (seg W l.p l.e).length - l.z.length + 1 ∧ 1 ≤ l.adv ∧ seg W l.s l.e = l.z := by
  intro l hl
  have hf := ScanFrom.links h l hl
  exact ⟨hf.boundary, hf.2.2.2.2.1, hf.minimal, hf.occ.1, hf.adv_eq.1, hf.adv_eq.2, hf.occ.2.2⟩

theorem ScanFrom.p_le {W : Word} {q : ℕ} {L : List Link} (h : ScanFrom W q L) : ∀ l ∈ L, q ≤ l.p := by
  induction h with
  | stop _ => simp
  | link hl _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hl.1.ge
    · have := ih x hx; have := hl.occ; omega

/-- Every end `e₀` with `W[q, e₀)` free lies before the end of every link read from `q`. -/
theorem ScanFrom.free_lt_e {W : Word} {q : ℕ} {L : List Link} (h : ScanFrom W q L) :
    ∀ l ∈ L, ∀ e₀, e₀ ≤ W.length → Free 3 (seg W q e₀) → e₀ < l.e := by
  induction h with
  | stop _ => simp
  | @link q m L hm _ ih =>
    intro x hx e₀ he₀ hfree
    have hlt : e₀ < m.e := by
      by_contra hc
      exact free_prefix hfree (seg_prefix (by omega) he₀) hm.2.2.1
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hlt
    · refine ih x hx e₀ he₀ ?_
      by_cases hs : m.s + 1 ≤ e₀
      · exact free_factor hfree ((factor_iff_infix _ _).mpr
          (seg_suffix (by have := hm.occ; have := hm.1; omega) hs he₀).isInfix)
      · rw [seg_nil (by omega)]; exact free_nil

theorem ScanFrom.mono {W : Word} {q : ℕ} {L : List Link} (h : ScanFrom W q L) :
    L.Pairwise (fun a b => a.s < b.s ∧ a.e < b.e ∧ a.s < b.p) := by
  induction h with
  | stop _ => exact List.Pairwise.nil
  | @link q m L hm ht ih =>
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih⟩
    have h1 := ht.p_le b hb
    have h2 := (ScanFrom.links ht b hb).occ.1
    have h3 := ht.free_lt_e b hb m.e hm.e_le hm.tail_free
    exact ⟨by omega, h3, by omega⟩

/-- Lemma 3.6(b): `s₁ < s₂ < ⋯` and `e₁ < e₂ < ⋯` (and each restart lies after the previous start). -/
theorem scan_mono {W : Word} {L : List Link} (h : IsScan W L) :
    L.Pairwise (fun a b => a.s < b.s ∧ a.e < b.e ∧ a.s < b.p) := ScanFrom.mono h

theorem ScanFrom.restarts {W : Word} {q : ℕ} {L : List Link} (h : ScanFrom W q L) :
    (∀ h : 0 < L.length, L[0].p = q) ∧ ∀ i (h : i + 1 < L.length), L[i + 1].p = L[i].s + 1 := by
  induction h with
  | stop _ => simp
  | @link q m L hm ht ih =>
    refine ⟨fun _ => hm.1, fun i hi => ?_⟩
    cases i with
    | zero => simpa using ih.1 (by simp at hi; omega)
    | succ i => simpa using ih.2 i (by simp at hi; omega)

theorem tailStart_cons_ne {q : ℕ} {L : List Link} (hL : L ≠ []) :
    tailStart q L = (L.getLast hL).s + 1 := by
  induction L generalizing q with
  | nil => exact absurd rfl hL
  | cons l L ih =>
    by_cases h : L = []
    · subst h; rfl
    · rw [tailStart, ih h, List.getLast_cons h]

/-- Lemma 3.6(c), the consecutive intervals: `p₁ = 1` (zero-based `0`), `p_{i+1} = s_i + 1`, and the tail starts
after the start of the last label. -/
theorem scan_restarts {W : Word} {L : List Link} (h : IsScan W L) :
    (∀ h : 0 < L.length, L[0].p = 0) ∧ (∀ i (h : i + 1 < L.length), L[i + 1].p = L[i].s + 1) ∧
      ∀ h : L ≠ [], tailStart 0 L = (L.getLast h).s + 1 :=
  ⟨(ScanFrom.restarts h).1, (ScanFrom.restarts h).2, fun hL => tailStart_cons_ne hL⟩

theorem ScanFrom.cover {W : Word} {q : ℕ} {L : List Link} (h : ScanFrom W q L) :
    ∀ x, q ≤ x → x < tailStart q L → ∃ l ∈ L, l.p ≤ x ∧ x ≤ l.s := by
  induction h with
  | stop _ => intro x h1 h2; simp only [tailStart] at h2; omega
  | @link q m L hm ht ih =>
    intro x h1 h2
    by_cases hx : x ≤ m.s
    · exact ⟨m, List.mem_cons_self .., hm.1 ▸ h1, hx⟩
    · obtain ⟨l, hl, hl'⟩ := ih x (by omega) h2
      exact ⟨l, List.mem_cons_of_mem _ hl, hl'⟩

theorem ScanFrom.cover_unique {W : Word} {q : ℕ} {L : List Link} (h : ScanFrom W q L) :
    ∀ x, ∀ a ∈ L, ∀ b ∈ L, a.p ≤ x → x ≤ a.s → b.p ≤ x → x ≤ b.s → a = b := by
  induction h with
  | stop _ => simp
  | @link q m L hm ht ih =>
    intro x a ha b hb h1 h2 h3 h4
    have key : ∀ c ∈ L, m.s < c.p := fun c hc => by have := ht.p_le c hc; omega
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · rw [ha, hb]
    · have := key b hb; subst ha; omega
    · have := key a ha; subst hb; omega
    · exact ih x a ha b hb h1 h2 h3 h4

/-- Lemma 3.6(c), the partition: the intervals `[p_i, s_i]` cover the positions before the tail, each position by
exactly one link. -/
theorem scan_partition {W : Word} {L : List Link} (h : IsScan W L) :
    (∀ x, x < tailStart 0 L → ∃ l ∈ L, l.p ≤ x ∧ x ≤ l.s) ∧
      ∀ x, ∀ a ∈ L, ∀ b ∈ L, a.p ≤ x → x ≤ a.s → b.p ≤ x → x ≤ b.s → a = b :=
  ⟨fun x hx => ScanFrom.cover h x (Nat.zero_le x) hx, ScanFrom.cover_unique h⟩

theorem ScanFrom.tail_free {W : Word} {q : ℕ} {L : List Link} (h : ScanFrom W q L) :
    Free 3 (W.drop (tailStart q L)) := by
  induction h with
  | stop hf => exact hf
  | link _ _ ih => exact ih

theorem ScanFrom.length_eq {W : Word} {q : ℕ} {L : List Link} (h : ScanFrom W q L) :
    (W.drop q).length = (L.map Link.adv).sum + (W.drop (tailStart q L)).length := by
  induction h with
  | stop _ => simp [tailStart]
  | @link q m L hm ht ih =>
    have h1 := hm.occ; have h2 := hm.e_le; have h3 := hm.1
    simp only [List.map_cons, List.sum_cons, tailStart]
    rw [Nat.add_assoc, ← ih, List.length_drop, List.length_drop, Link.adv]
    omega

/-- Lemma 3.6(c): the tail is `Z₃`-free and `N = ∑ λ_i + |W[p_{r+1}..N]|` (identity (3.1)). -/
theorem scan_tail {W : Word} {L : List Link} (h : IsScan W L) :
    Free 3 (tailWord W L) ∧ W.length = (L.map Link.adv).sum + (tailWord W L).length := by
  refine ⟨ScanFrom.tail_free h, ?_⟩
  have := ScanFrom.length_eq h
  rwa [List.drop_zero] at this

theorem ScanFrom.next_prefix {W : Word} {q : ℕ} {L : List Link} (h : ScanFrom W q L) :
    ∀ i (hi : i + 1 < L.length), L[i].z.tail <+: seg W L[i + 1].p L[i + 1].e ∧
      L[i].z.tail.length < (seg W L[i + 1].p L[i + 1].e).length := by
  induction h with
  | stop _ => simp
  | @link q m L hm ht ih =>
    intro i hi
    cases i with
    | zero =>
      have hL : 0 < L.length := by simp at hi; omega
      have hp := (ht.restarts).1 hL
      have hfirst : FirstLink W (m.s + 1) L[0] := hp ▸ ScanFrom.links ht _ (List.getElem_mem hL)
      have hlt := ht.free_lt_e _ (List.getElem_mem hL) m.e hm.e_le hm.tail_free
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hp, ← hm.tail_eq]
      refine ⟨seg_prefix hlt.le hfirst.e_le, ?_⟩
      have h4 := hm.occ; have h5 := hm.e_le; have h6 := hfirst.e_le
      rw [seg_length, seg_length]; omega
    | succ i => simpa using ih i (by simp at hi; omega)

theorem ScanFrom.last_prefix {W : Word} {q : ℕ} {L : List Link} (h : ScanFrom W q L) :
    ∀ hL : L ≠ [], (L.getLast hL).z.tail <+: W.drop (tailStart q L) := by
  induction h with
  | stop _ => intro hL; exact absurd rfl hL
  | @link q m L hm ht ih =>
    intro _
    by_cases h0 : L = []
    · subst h0
      simp only [List.getLast_singleton, tailStart]
      rw [← hm.tail_eq]; exact seg_prefix_drop W _ _
    · rw [List.getLast_cons h0, tailStart]; exact ih h0

/-- Lemma 3.6(d): for `2 ≤ i ≤ r` the word `z_{i-1}♭` is a proper prefix of `B_i`, and the tail begins with `z_r♭`. -/
theorem scan_prefixes {W : Word} {L : List Link} (h : IsScan W L) :
    (∀ i (hi : i + 1 < L.length), L[i].z.tail <+: seg W L[i + 1].p L[i + 1].e ∧
      L[i].z.tail.length < (seg W L[i + 1].p L[i + 1].e).length) ∧
      ∀ hL : L ≠ [], (L.getLast hL).z.tail <+: tailWord W L :=
  ⟨ScanFrom.next_prefix h, ScanFrom.last_prefix h⟩

end Zimin.F42.BlockWalks

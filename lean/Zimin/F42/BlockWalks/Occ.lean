import Zimin.F42.BlockWalks.Basic

/-!
# Every label occurrence is a link (paper, Lemma 3.7)

An occurrence of `x` at the zero-based position `a` occupies `[a, a + |x|)`; the paper's occurrence occupying `[a, b]`
is the Lean occurrence at `a - 1` with end `b`.
-/

namespace Zimin.F42.BlockWalks
open Words

/-- Each link is an occurrence of its label at its start. -/
theorem FirstLink.occursAt {W : Word} {p : ℕ} {l : Link} (h : FirstLink W p l) : OccursAt l.z W l.s := by
  have hs := h.2.2.2.2.2; have he := h.e_le; have hz := h.occ.2.2
  exact occursAt_iff.mpr ⟨by omega, by rw [hs]; exact hz⟩

/-- Lemma 3.7(a): if a label `x ∈ 𝒵` occurs in `W` occupying `[a, a + |x|)`, then it is the label of a link `m` with
`(s_m, e_m) = (a, a + |x|)`. -/
theorem scan_occ_link {W : Word} {L : List Link} (h : IsScan W L) {x : Word} {a : ℕ}
    (hx : FactorMinimal3 x) (ho : OccursAt x W a) :
    ∃ m ∈ L, m.s = a ∧ m.e = a + x.length ∧ m.z = x := by
  obtain ⟨hlen, hseg⟩ := occursAt_iff.mp ho
  have hpos := instance3_length_pos hx.1
  have ha : a < tailStart 0 L := by
    by_contra hc
    apply (scan_tail h).1
    refine ⟨x, hx.1, ?_⟩
    have h1 : Factor (seg W a (a + x.length)) (W.drop (tailStart 0 L)) :=
      factor_trans (seg_factor_drop W a (a + x.length))
        ((factor_iff_infix _ _).mpr (List.drop_suffix_drop_left W (by omega)).isInfix)
    rw [hseg] at h1
    exact h1
  obtain ⟨m, hm, hpm, hsm⟩ := (scan_partition h).1 a ha
  have hf := ScanFrom.links h m hm
  obtain ⟨hps, hse, hz⟩ := hf.occ
  have heN := hf.e_le
  have hzl : m.z.length = m.e - m.s := by rw [← hz, seg_length]; omega
  have he1 : m.e ≤ a + x.length := by
    by_contra hc
    apply hf.2.2.2.1 (a + x.length) (by omega)
    refine ⟨x, hx.1, ?_⟩
    have h2 := (factor_iff_infix _ _).mpr (seg_infix (W := W) hpm (show a ≤ a + x.length by omega) le_rfl hlen)
    rw [hseg] at h2
    exact h2
  have he2 : m.e = a + x.length := by
    by_contra hne
    have hfac : Factor m.z x := by
      rw [← hz, ← hseg]
      exact (factor_iff_infix _ _).mpr (seg_infix hsm (by omega) (by omega) hlen)
    exact hx.2 m.z hfac (by omega) hf.minimal.1
  have hxs : x <:+ seg W m.p m.e := by
    have := seg_suffix (W := W) hpm (show a ≤ m.e by omega) heN
    rw [he2] at this ⊢
    rw [hseg] at this
    exact this
  have hle := hf.2.2.2.2.1.2.2 x hxs hx.1
  have heq : m.z.length = x.length := by
    by_contra hne
    have hfac : Factor m.z x := by
      rw [← hz, ← hseg]
      exact (factor_iff_infix _ _).mpr (seg_infix hsm (by omega) (by omega) hlen)
    exact hx.2 m.z hfac (by omega) hf.minimal.1
  refine ⟨m, hm, by omega, he2, ?_⟩
  calc m.z = seg W m.s m.e := hz.symm
    _ = seg W a (a + x.length) := by rw [show m.s = a by omega, he2]
    _ = x := hseg

theorem label_end_unique_aux {W x y : Word} {a b : ℕ} (hx : FactorMinimal3 x) (hy : FactorMinimal3 y)
    (hlx : a + x.length ≤ W.length) (hsx : seg W a (a + x.length) = x) (hsy : seg W b (b + y.length) = y)
    (he : a + x.length = b + y.length) (hab : a ≤ b) : x = y ∧ a = b := by
  have h1 : seg W b (b + y.length) <:+ seg W a (a + x.length) := by
    rw [← he]; exact seg_suffix hab (by omega) hlx
  rw [hsx, hsy] at h1
  have hlen : y.length = x.length := by
    by_contra hne
    exact hx.2 y ((factor_iff_infix _ _).mpr h1.isInfix) (by have := h1.length_le; omega) hy.1
  have hb : b = a := by omega
  subst hb
  exact ⟨by rw [← hsx, ← hsy, hlen], rfl⟩

/-- Lemma 3.7(b): at most one occurrence of a label ends at any given position of `W`. -/
theorem label_end_unique {W x y : Word} {a b : ℕ} (hx : FactorMinimal3 x) (hy : FactorMinimal3 y)
    (hox : OccursAt x W a) (hoy : OccursAt y W b) (he : a + x.length = b + y.length) : x = y ∧ a = b := by
  obtain ⟨hlx, hsx⟩ := occursAt_iff.mp hox
  obtain ⟨hly, hsy⟩ := occursAt_iff.mp hoy
  rcases le_total a b with hab | hba
  · exact label_end_unique_aux hx hy hlx hsx hsy he hab
  · obtain ⟨h1, h2⟩ := label_end_unique_aux hy hx hly hsy hsx he.symm hba
    exact ⟨h1.symm, h2.symm⟩

/-- Lemma 3.7(c): the links of `W`, in order, are exactly the occurrences of labels in `W`, ordered by their ends
(the restarts are `p₁ = 1` and `p_{i+1} = s_i + 1`, Lemma 3.6(c)). -/
theorem scan_occ_exact {W : Word} {L : List Link} (h : IsScan W L) :
    L.Pairwise (fun a b => a.e < b.e) ∧
      (∀ l ∈ L, l.e = l.s + l.z.length) ∧
      ∀ x a, (∃ l ∈ L, l.s = a ∧ l.z = x) ↔ FactorMinimal3 x ∧ OccursAt x W a := by
  refine ⟨(scan_mono h).imp fun hab => hab.2.1, fun l hl => (ScanFrom.links h l hl).2.2.2.2.2.symm, fun x a => ?_⟩
  constructor
  · rintro ⟨l, hl, rfl, rfl⟩
    have hf := ScanFrom.links h l hl
    exact ⟨hf.minimal, hf.occursAt⟩
  · rintro ⟨hx, ho⟩
    obtain ⟨m, hm, hs, _, hz⟩ := scan_occ_link h hx ho
    exact ⟨m, hm, hs, hz⟩

end Zimin.F42.BlockWalks

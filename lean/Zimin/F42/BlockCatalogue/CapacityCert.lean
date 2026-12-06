import Zimin.F42.BlockWalks.Defs
import Zimin.F42.LabelTables.Defs

/-! Reflection of the paper's distance and capacity predicates. A compatible witness
and a colouring of the candidate offsets by its elements certify the maximum cardinality. -/
namespace Zimin.F42.BlockCatalogue.CapacityCert
open Words Zimin.F42.BlockWalks

def distB (z : Word) (d : ℕ) : Bool :=
  decide (d = z.length) || (decide (0 < d ∧ d < z.length) &&
    (List.range (z.length - d)).all fun i => decide (z[i]? = z[i+d]?))

theorem distB_iff (z : Word) (d : ℕ) : distB z d = true ↔ Dist z d := by
  simp only [distB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Dist, Period]
  constructor
  · rintro (he | ⟨⟨hp, hu⟩, ha⟩)
    · exact Or.inr he
    · exact Or.inl ⟨by omega, by omega, fun i hi => ha i (by omega)⟩
  · rintro (⟨hp, hu, ha⟩ | he)
    · exact Or.inr ⟨⟨by omega, by omega⟩, fun i hi => ha i (by omega)⟩
    · exact Or.inl he

def distances (z : Word) : List ℕ :=
  (List.range (z.length+1)).filter (distB z)

theorem mem_distances {z : Word} {d : ℕ} : d ∈ distances z ↔ Dist z d := by
  simp only [distances, List.mem_filter, List.mem_range, distB_iff]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨_, hu, _⟩ | he <;> omega

/-- Each possible offset receives an element of the proposed witness as its colour. -/
def colour (w : List ℕ) (a : ℕ) : ℕ := if a ∈ w then a else w.getD 1 0

def check (n : ℕ) (ds w : List ℕ) : Bool :=
  decide w.Nodup && (decide (0 ∈ w) &&
  (w.all (fun a => decide (a ≤ n) &&
      w.all fun b => decide (a < b → b-a ∈ ds)) &&
   (0::ds).all fun a => decide (colour w a ∈ w) &&
      (0::ds).all fun b => decide (a < b → b-a ∈ ds → colour w a ≠ colour w b)))

private theorem map_nodup_on {α β : Type} (f : α → β) {D : List α} (hd : D.Nodup)
    (hinj : ∀ a ∈ D, ∀ b ∈ D, f a = f b → a = b) : (D.map f).Nodup := by
  induction D with
  | nil => simp
  | cons a D ih =>
    obtain ⟨hna, htail⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      exact hna ((hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) he) ▸ hb)
    · exact ih htail (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))

theorem check_sound {z : Word} {w : List ℕ} (hc : check z.length (distances z) w = true) :
    CapSet z w ∧ ∀ D, CapSet z D → D.length ≤ w.length := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨hwN, hw0, hws, hcol⟩ := hc
  refine ⟨⟨hwN, hw0, fun a ha => (hws a ha).1, fun a ha b hb hab =>
    mem_distances.mp ((hws a ha).2 b hb hab)⟩, ?_⟩
  intro D hD
  obtain ⟨hN, h0, _, hd⟩ := hD
  have hp (a : ℕ) (ha : a ∈ D) : a ∈ 0 :: distances z := by
    by_cases h : a = 0
    · exact List.mem_cons.mpr (Or.inl h)
    · refine List.mem_cons.mpr (Or.inr (mem_distances.mpr ?_))
      simpa using hd 0 h0 a ha (by omega)
  have sep (a : ℕ) (ha : a ∈ D) (b : ℕ) (hb : b ∈ D) (hab : a < b) : colour w a ≠ colour w b :=
    (hcol a (hp a ha)).2 b (hp b hb) hab (mem_distances.mpr (hd a ha b hb hab))
  have nd := map_nodup_on (colour w) hN (by
    intro a ha b hb he
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim (sep a ha b hb h he)
    · exact h
    · exact False.elim (sep b hb a ha h he.symm))
  have sub : D.map (colour w) ⊆ w := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    exact (hcol a (hp a ha)).1
  simpa using (List.subperm_of_subset nd sub).length_le

end Zimin.F42.BlockCatalogue.CapacityCert

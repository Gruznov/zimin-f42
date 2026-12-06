import Zimin.F42.LabelTables.Defs

namespace Zimin.F42.LabelTables.TripleCover.Reflect
open Words

def flipWord (w : Word) : Word := w.map Bool.not

theorem double_flip (w : Word) : flipWord (flipWord w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> exact congrArg (List.cons _) ih

private theorem flip_append (u v : Word) : flipWord (u ++ v) = flipWord u ++ flipWord v := by
  simp only [flipWord, List.map_append]

private theorem flip_len (w : Word) : (flipWord w).length = w.length := by
  simp only [flipWord, List.length_map]

private theorem flip_tail (w : Word) : (flipWord w).tail = flipWord w.tail := by
  cases w <;> rfl

private theorem flip_nonempty {w : Word} (h : w ≠ []) : flipWord w ≠ [] := by
  intro he
  have back := congrArg flipWord he
  rw [double_flip] at back
  exact h back

theorem flip_ne_self {w : Word} (h : w ≠ []) : flipWord w ≠ w := by
  cases w with
  | nil => exact False.elim (h rfl)
  | cons b w =>
    cases b <;> intro he <;> cases he

private theorem factor_flip {v w : Word} (h : Factor v w) : Factor (flipWord v) (flipWord w) := by
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨flipWord a, flipWord b, by simp only [flip_append]⟩

private theorem suffix_flip {v w : Word} (h : v <:+ w) : flipWord v <:+ flipWord w := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨flipWord a, (flip_append a v).symm⟩

private theorem prefix_flip {v w : Word} (h : v <+: w) : flipWord v <+: flipWord w := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨flipWord a, (flip_append v a).symm⟩

private theorem instance_forward : ∀ (n : ℕ) (w : Word), Instance n w → Instance n (flipWord w)
  | 0, _, h => h
  | 1, _, h => flip_nonempty h
  | n+2, _, ⟨v, c, hv, hc, rfl⟩ =>
    ⟨flipWord v, flipWord c, instance_forward (n+1) v hv, flip_nonempty hc, by simp only [flip_append]⟩

theorem instance_flip (n : ℕ) (w : Word) : Instance n (flipWord w) ↔ Instance n w := by
  refine ⟨fun h => ?_, instance_forward n w⟩
  simpa only [double_flip] using instance_forward n (flipWord w) h

private theorem contains_forward {n : ℕ} {w : Word} (h : Contains n w) : Contains n (flipWord w) := by
  obtain ⟨v, hi, hf⟩ := h
  exact ⟨flipWord v, instance_forward n v hi, factor_flip hf⟩

theorem contains_flip (n : ℕ) (w : Word) : Contains n (flipWord w) ↔ Contains n w := by
  refine ⟨fun h => ?_, contains_forward⟩
  simpa only [double_flip] using contains_forward h

theorem free_flip (n : ℕ) (w : Word) : Free n (flipWord w) ↔ Free n w :=
  not_congr (contains_flip n w)

theorem minimal_flip {z : Word} (hz : FactorMinimal3 z) : FactorMinimal3 (flipWord z) := by
  refine ⟨instance_forward 3 z hz.1, ?_⟩
  intro y hy hlen hi
  have back := factor_flip hy
  rw [double_flip] at back
  exact hz.2 (flipWord y) back (by simpa only [flip_len] using hlen) (instance_forward 3 y hi)

theorem boundary_flip {L : Word} (h : Boundary3 L) : Boundary3 (flipWord L) := by
  obtain ⟨u, b, rfl, hu, hL⟩ := h
  exact ⟨flipWord u, !b, flip_append u [b], (free_flip 3 u).mpr hu, contains_forward hL⟩

theorem shortest_flip {L z : Word} (h : ShortestSuffix3 L z) : ShortestSuffix3 (flipWord L) (flipWord z) := by
  refine ⟨suffix_flip h.1, instance_forward 3 z h.2.1, ?_⟩
  intro y hy hi
  have back := suffix_flip hy
  rw [double_flip] at back
  simpa only [flip_len] using h.2.2 (flipWord y) back (instance_forward 3 y hi)

private theorem triple_forward {y z : Word} {d : ℕ} (h : Triple y z d) :
    Triple (flipWord y) (flipWord z) d := by
  obtain ⟨hy, B, hb, hz, hd, hp, hl⟩ := h
  refine ⟨minimal_flip hy, flipWord B, boundary_flip hb, shortest_flip hz, ?_, ?_, ?_⟩
  · simpa only [flip_len] using hd
  · rw [flip_tail]
    exact prefix_flip hp
  · simpa only [flip_tail, flip_len] using hl

theorem triple_flip (y z : Word) (d : ℕ) : Triple (flipWord y) (flipWord z) d ↔ Triple y z d := by
  refine ⟨fun h => ?_, triple_forward⟩
  simpa only [double_flip] using triple_forward h

theorem alternating_control : flipWord [false, true] = [true, false] := rfl
theorem alternating_orientation : flipWord [false, true] = [true, false] :=
  alternating_control
end Zimin.F42.LabelTables.TripleCover.Reflect

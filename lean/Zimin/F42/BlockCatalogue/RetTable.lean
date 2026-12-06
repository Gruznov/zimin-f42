import Zimin.F42.BlockCatalogue.Defs

/-! A record with the right distance must also encode the unique loop
for that distance. This implication applies to any numbering and return table. -/

namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42 Zimin.F42.BlockWalks

theorem retComplete_of_rows {N : Numbering} {A : List ℕ} {rt : ℕ → List (ℕ × List NTri)}
    (distances : ∀ i ∈ A, ∀ d, Ret (N.lab i) d → d ∈ (rt i).map Prod.fst)
    (rows : ∀ i ∈ A, ∀ e ∈ rt i, ∃ T, IsLoop (N.lab i) e.1 T ∧ T.map (encT N) = e.2) :
    RetCompleteOn N A rt := by
  intro i hi d T hret hloop
  obtain ⟨e, he, hed⟩ := List.mem_map.mp (distances i hi d hret)
  rcases e with ⟨d', ts⟩
  change d' = d at hed
  subst d'
  obtain ⟨T', hloop', hts⟩ := rows i hi (d, ts) he
  have huniq := (loop_exists_unique hloop.1 hloop.2.1).unique hloop hloop'
  rw [huniq, hts]
  exact he

end Zimin.F42.BlockCatalogue

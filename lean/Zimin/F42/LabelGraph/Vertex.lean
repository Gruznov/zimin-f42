import Zimin.F42.BlockWalks.Transfer

/-! The numeric vertex encoding and its injectivity for any injective numbering
of the minimal labels. This proof uses no evaluated label tables. -/

namespace Zimin.F42.LabelGraph
open Zimin.Words

/-- The START, END, IN and OUT vertices in the numbering of the weighted graph. -/
def vertexNumber (index : Word → Fin 3502) : BlockWalks.Vtx → Fin 7006
  | .start => ⟨7004, by decide⟩
  | .finish => ⟨7005, by decide⟩
  | .inn z => ⟨(index z).val, by have := (index z).isLt; omega⟩
  | .out z => ⟨3502 + (index z).val, by have := (index z).isLt; omega⟩

/-- These numerical separations use only the upper bound on a finite index. -/
private theorem start_ne_in (i : Fin 3502) : 7004 ≠ i.val := by have := i.isLt; omega
private theorem start_ne_out (i : Fin 3502) : 7004 ≠ 3502 + i.val := by have := i.isLt; omega
private theorem end_ne_in (i : Fin 3502) : 7005 ≠ i.val := by have := i.isLt; omega
private theorem end_ne_out (i : Fin 3502) : 7005 ≠ 3502 + i.val := by have := i.isLt; omega
private theorem in_ne_out (i j : Fin 3502) : i.val ≠ 3502 + j.val := by have := i.isLt; omega
private theorem out_eq {i j : Fin 3502} (h : 3502 + i.val = 3502 + j.val) : i = j :=
  Fin.ext (Nat.add_left_cancel h)

theorem vertexNumber_inj (index : Word → Fin 3502)
    (hinj : ∀ {a b : Word}, FactorMinimal3 a → FactorMinimal3 b → index a = index b → a = b)
    {x y : BlockWalks.Vtx} (hx : x.IsLabel) (hy : y.IsLabel) (h : vertexNumber index x = vertexNumber index y) : x = y := by
  have e := congrArg Fin.val h
  cases x with
  | start =>
    cases y with
    | start => rfl
    | finish => exact ((by decide : (7004 : Nat) ≠ 7005) e).elim
    | inn w => exact (start_ne_in (index w) e).elim
    | out w => exact (start_ne_out (index w) e).elim
  | finish =>
    cases y with
    | start => exact ((by decide : (7005 : Nat) ≠ 7004) e).elim
    | finish => rfl
    | inn w => exact (end_ne_in (index w) e).elim
    | out w => exact (end_ne_out (index w) e).elim
  | inn z =>
    cases y with
    | start => exact (start_ne_in (index z) e.symm).elim
    | finish => exact (end_ne_in (index z) e.symm).elim
    | inn w => exact congrArg BlockWalks.Vtx.inn (hinj hx hy (Fin.ext e))
    | out w => exact (in_ne_out (index z) (index w) e).elim
  | out z =>
    cases y with
    | start => exact (start_ne_out (index z) e.symm).elim
    | finish => exact (end_ne_out (index z) e.symm).elim
    | inn w => exact (in_ne_out (index w) (index z) e.symm).elim
    | out w => exact congrArg BlockWalks.Vtx.out (hinj hx hy (out_eq e))

end Zimin.F42.LabelGraph

import Zimin.F42.Z3Core.Adapter

namespace Zimin.F42.Z3Table
open Words Z3Core

def pageCount (n : Nat) := (n + 255) / 256
def pageLength (n p : Nat) := min 256 (n - 256 * p)

theorem page_index_lt {n : Nat} (i : Fin n) : i.val / 256 < pageCount n := by
  unfold pageCount
  omega
theorem offset_lt {n : Nat} (i : Fin n) :
    i.val % 256 < pageLength n (i.val / 256) := by
  unfold pageLength
  omega
theorem route_exact {n : Nat} (i : Fin n) :
    256 * (i.val / 256) + i.val % 256 = i.val := by omega
theorem address_bound {n : Nat} (p : Fin (pageCount n))
    (o : Fin (pageLength n p.val)) : 256 * p.val + o.val < n := by
  have := o.isLt
  unfold pageLength at this
  have := p.isLt
  unfold pageCount at this
  omega
theorem address_route {n : Nat} (p : Fin (pageCount n))
    (o : Fin (pageLength n p.val)) :
    (256 * p.val + o.val) / 256 = p.val ∧
    (256 * p.val + o.val) % 256 = o.val := by
  have := o.isLt
  unfold pageLength at this
  omega
theorem route_injective {n : Nat} {i j : Fin n}
    (hp : i.val / 256 = j.val / 256) (ho : i.val % 256 = j.val % 256) : i = j := by
  apply Fin.ext
  have := route_exact i
  have := route_exact j
  omega

structure Entry (n : Nat) where
  row : Row n
  tail : Option (Fin n)

/-- The size theorem is checked once, separately from each access. -/
structure Page (n k : Nat) where
  data : Array (Entry n)
  size_eq : data.size = k

def Page.get {n k : Nat} (p : Page n k) (i : Fin k) : Entry n :=
  p.data[i.val]'(by rw [p.size_eq]; exact i.isLt)

def Pages (n : Nat) := (p : Fin (pageCount n)) → Page n (pageLength n p.val)
def lookup {n : Nat} (pages : Pages n) (i : Fin n) : Entry n :=
  (pages ⟨i.val / 256, page_index_lt i⟩).get ⟨i.val % 256, offset_lt i⟩
def rows {n : Nat} (pages : Pages n) (i : Fin n) : Row n := (lookup pages i).row
def tails {n : Nat} (pages : Pages n) (i : Fin n) : Option (Fin n) := (lookup pages i).tail

theorem lookup_address {n : Nat} (pages : Pages n) (p : Fin (pageCount n))
    (o : Fin (pageLength n p.val)) :
    lookup pages ⟨256 * p.val + o.val, address_bound p o⟩ = (pages p).get o := by
  have hp : (⟨(256 * p.val + o.val) / 256,
      page_index_lt (⟨256 * p.val + o.val, address_bound p o⟩ : Fin n)⟩ :
      Fin (pageCount n)) = p := Fin.ext (address_route p o).1
  have hd := congrArg (fun q => (pages q).data) hp
  simp only [lookup, Page.get, hd, (address_route p o).2]

theorem all_ids_coverage (n : Nat) : coverage (List.finRange n) = true := by
  simp [coverage]
theorem all_ids_nodup (n : Nat) : (List.finRange n).Nodup := List.nodup_finRange n
theorem all_ids_length (n : Nat) : (List.finRange n).length = n := List.length_finRange
theorem split_ids (n k : Nat) :
    (List.finRange n).take k ++ (List.finRange n).drop k = List.finRange n :=
  List.take_append_drop k _
theorem split_checks {n : Nat} (r : Fin n → Row n) (t : Fin n → Option (Fin n))
    (k : Nat) : nodeChecks r t (List.finRange n) = true ↔
      nodeChecks r t ((List.finRange n).take k) = true ∧
      nodeChecks r t ((List.finRange n).drop k) = true := by
  have h := nodeChecks_append r t ((List.finRange n).take k) ((List.finRange n).drop k)
  rw [split_ids] at h
  exact h

theorem node_congr {n : Nat} {r s : Fin n → Row n} {t u : Fin n → Option (Fin n)}
    (hw : ∀ i, (r i).word = (s i).word)
    (hp : ∀ i, (r i).parent = (s i).parent)
    (ht : ∀ i, t i = u i) (i : Fin n) : node r t i = node s u i := by
  simp only [node, hw, hp, ht]

end Zimin.F42.Z3Table

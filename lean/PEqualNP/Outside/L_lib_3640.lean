import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3640 :
    ¬ (let rel : Finset (Fin 4 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 13, 14} : Finset Nat) ↔ (0 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 4 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
      @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 3 rel = rel) := by
  intro h
  dsimp only at h
  rw [Finset.ext_iff] at h
  have hx := (h (fun i : Fin 4 => decide (i = 0))).1 (by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun p => if p = (fun i : Fin 4 => decide (i = 0 ∨ i = 2)) then 1
      else if p = (fun i : Fin 4 => decide (i = 2)) then 2
      else if p = (fun _ : Fin 4 => false) then 1 else 0, by decide, by decide⟩)
  revert hx
  decide

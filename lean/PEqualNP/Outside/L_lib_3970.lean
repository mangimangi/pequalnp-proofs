import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3970 :
    ¬ (let rel : Finset (Fin 7 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 8, 12, 16, 20, 24, 48, 49, 50, 51, 52, 56, 60, 67, 71, 75, 76, 77, 78, 79, 103, 107, 111, 115, 119, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 7 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
      @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 3 rel = rel) := by
  intro h
  dsimp only at h
  rw [Finset.ext_iff] at h
  have hx := (h (fun i : Fin 7 => decide (i = 5))).1 (by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun p => if p = (fun i : Fin 7 => decide (i = 4 ∨ i = 5)) then 1
      else if p = (fun i : Fin 7 => decide (i = 4)) then 2
      else if p = (fun _ : Fin 7 => false) then 1 else 0, by decide, by decide⟩)
  revert hx
  decide

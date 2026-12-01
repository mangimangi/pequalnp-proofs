import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_3914 :
¬ (let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({3, 5, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 58, 60} : Finset Nat) ↔ (0 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 2 rel = rel) := by
  intro h
  dsimp only at h
  rw [Finset.ext_iff] at h
  have hx := (h (fun i : Fin 6 => decide (i = 0 ∨ i = 1))).1 (by
    refine (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).2 ⟨Finset.mem_univ _, fun p => if p = (fun _ : Fin 6 => false) then 1
      else if p = (fun i : Fin 6 => decide (i = 0)) then 1
      else if p = (fun i : Fin 6 => decide (i = 1)) then 1 else 0, by decide, by decide⟩)
  revert hx
  decide

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3528 :
    ¬ (let rel : Finset (Fin 3 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 6} : Finset Nat) ↔ (0 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 3 → Bool) → (Fin 3 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 3 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 3 → Bool) → Finset (Fin 3 → Bool) := fun k R =>
      @Finset.filter (Fin 3 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 4 rel = rel) := by
  intro h
  dsimp only at h
  rw [Finset.ext_iff] at h
  have hx := h ![true, false, false]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact absurd (hx.mp ⟨fun p => if p = ![true, true, false] then 1
      else if p = ![false, true, false] then 3
      else if p = ![false, false, false] then 1 else 0, by decide, by decide⟩) (by decide)

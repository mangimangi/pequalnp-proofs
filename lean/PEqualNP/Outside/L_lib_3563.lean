import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3563 :
    let rel : Finset (Fin 4 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({3, 5, 6, 9, 10, 12} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 4 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
      @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 4 rel = rel := by
  intro rel bit InHull hull
  have hw : ∀ p ∈ rel, (∑ i : Fin 4, bit 4 (p i)) = 2 := by
    simp only [rel, bit]; decide
  have hback : ∀ x : Fin 4 → Bool, (∑ i : Fin 4, bit 4 (x i)) = 2 → x ∈ rel := by
    simp only [rel, bit]; decide
  ext x
  simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, h1, h2⟩
    apply hback
    have hs : (∑ i : Fin 4, ∑ p ∈ rel, c p * bit 4 (p i)) = ∑ i : Fin 4, bit 4 (x i) :=
      Finset.sum_congr rfl (fun i _ => h2 i)
    rw [← hs, Finset.sum_comm]
    calc (∑ p ∈ rel, ∑ i : Fin 4, c p * bit 4 (p i))
        = ∑ p ∈ rel, c p * 2 := by
          refine Finset.sum_congr rfl (fun p hp => ?_)
          rw [← Finset.mul_sum, hw p hp]
      _ = 2 := by rw [← Finset.sum_mul, h1, one_mul]
  · intro hx
    refine ⟨fun p => if p = x then 1 else 0, ?_, fun i => ?_⟩
    · rw [Finset.sum_ite_eq' rel x (fun _ => (1 : ZMod 4))]; simp [hx]
    · simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' rel x (fun p => bit 4 (p i))]; simp [hx]

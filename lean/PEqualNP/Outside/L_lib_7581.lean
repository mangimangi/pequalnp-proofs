import PEqualNP.Defs

set_option maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_7581 : let parallel := fun (r s : Fin 3 → Fin 3 → Bool) (a b : Fin 3) => r a b && s a b;
∀ (r s t : (Fin 3 → Fin 3 → Bool)) (a b : (Fin 3)), parallel (parallel r s) t a b = parallel r (parallel s t) a b := by
  intros
  grind

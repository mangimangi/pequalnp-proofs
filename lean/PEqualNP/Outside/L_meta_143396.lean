import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143396

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [0]⟩, ⟨.not, [1]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143396

theorem PEqualNP.Outside.L_meta_143396 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914690091192593 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_143396.C0, PEqualNP.Outside.L_meta_143396.fit, by decide, by decide +kernel⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142589

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩], 8⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142589

theorem PEqualNP.Outside.L_meta_142589 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217020518463700992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_142589.C0, PEqualNP.Outside.L_meta_142589.fit, by decide, by decide +kernel⟩

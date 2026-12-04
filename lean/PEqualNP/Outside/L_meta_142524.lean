import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142524

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [4, 5]⟩, ⟨.or, [1, 6]⟩], 7⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142524

theorem PEqualNP.Outside.L_meta_142524 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687778714209484 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_142524.C0, PEqualNP.Outside.L_meta_142524.fit, by decide, by decide +kernel⟩

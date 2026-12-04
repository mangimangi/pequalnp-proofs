import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145839

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 8]⟩], 9⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145839

theorem PEqualNP.Outside.L_meta_145839 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216212550138264576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_145839.C0, PEqualNP.Outside.L_meta_145839.fit, by decide, by decide +kernel⟩

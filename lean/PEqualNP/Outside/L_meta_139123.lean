import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139123

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [2]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [12, 15]⟩], 16⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139123

theorem PEqualNP.Outside.L_meta_139123 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14708980824773012138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact ⟨PEqualNP.Outside.L_meta_139123.C0, PEqualNP.Outside.L_meta_139123.fit, by decide, by decide +kernel⟩

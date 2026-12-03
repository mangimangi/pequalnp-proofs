import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135635

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [2, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_135635

theorem PEqualNP.Outside.L_meta_135635 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216775508493530591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact ⟨PEqualNP.Outside.L_meta_135635.C0, PEqualNP.Outside.L_meta_135635.fit, by decide, by decide +kernel⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139293

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [0]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [14]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [15, 16]⟩], 17⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139293

theorem PEqualNP.Outside.L_meta_139293 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17866530323013090232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact ⟨PEqualNP.Outside.L_meta_139293.C0, PEqualNP.Outside.L_meta_139293.fit, by decide, by decide +kernel⟩

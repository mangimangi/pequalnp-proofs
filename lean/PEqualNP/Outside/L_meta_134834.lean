import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134834

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [0]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [13, 16]⟩], 17⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_134834

theorem PEqualNP.Outside.L_meta_134834 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (756334803173833456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact ⟨PEqualNP.Outside.L_meta_134834.C0, PEqualNP.Outside.L_meta_134834.fit, by decide, by decide +kernel⟩

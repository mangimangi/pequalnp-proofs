import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135129

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [4, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 13]⟩, ⟨.not, [12]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [9, 17]⟩], 18⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_135129

theorem PEqualNP.Outside.L_meta_135129 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766740258259207943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact ⟨PEqualNP.Outside.L_meta_135129.C0, PEqualNP.Outside.L_meta_135129.fit, by decide, by decide +kernel⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139279

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139279

theorem PEqualNP.Outside.L_meta_139279 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574507208290551899 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact ⟨PEqualNP.Outside.L_meta_139279.C0, PEqualNP.Outside.L_meta_139279.fit, by decide, by decide +kernel⟩

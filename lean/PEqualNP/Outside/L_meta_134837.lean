import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134837

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [0]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [10, 12]⟩, ⟨.not, [15]⟩, ⟨.or, [14, 16]⟩], 17⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_134837

theorem PEqualNP.Outside.L_meta_134837 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16864549451612536927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact ⟨PEqualNP.Outside.L_meta_134837.C0, PEqualNP.Outside.L_meta_134837.fit, by decide, by decide +kernel⟩

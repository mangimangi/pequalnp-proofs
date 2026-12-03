import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135637

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [0, 10]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 12]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_135637

theorem PEqualNP.Outside.L_meta_135637 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12315834138077725125 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact ⟨PEqualNP.Outside.L_meta_135637.C0, PEqualNP.Outside.L_meta_135637.fit, by decide, by decide +kernel⟩

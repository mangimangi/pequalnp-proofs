import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135205

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [14, 15]⟩], 16⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_135205

theorem PEqualNP.Outside.L_meta_135205 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445714922168931669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact ⟨PEqualNP.Outside.L_meta_135205.C0, PEqualNP.Outside.L_meta_135205.fit, by decide, by decide +kernel⟩

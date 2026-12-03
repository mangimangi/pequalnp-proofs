import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135523

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [0]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [7, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [12, 15]⟩], 16⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_135523

theorem PEqualNP.Outside.L_meta_135523 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15042298641853184512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact ⟨PEqualNP.Outside.L_meta_135523.C0, PEqualNP.Outside.L_meta_135523.fit, by decide, by decide +kernel⟩

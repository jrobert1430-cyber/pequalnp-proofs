import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74981
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates := [
      ⟨GateOp.and, [3, 7]⟩,
      ⟨GateOp.or, [10, 4]⟩,
      ⟨GateOp.and, [6, 2]⟩,
      ⟨GateOp.or, [11, 12]⟩,
      ⟨GateOp.or, [13, 5]⟩
    ],
    output := 14 }

end PEqualNP.Outside.L_meta_74981

theorem PEqualNP.Outside.L_meta_74981 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32672801 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_74981.C, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74981.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h <;> subst h <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel

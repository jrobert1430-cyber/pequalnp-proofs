import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75007
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates := [
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.or, [5, 6]⟩,
      ⟨GateOp.or, [11, 7]⟩,
      ⟨GateOp.and, [10, 12]⟩,
      ⟨GateOp.or, [5, 7]⟩,
      ⟨GateOp.and, [1, 14]⟩,
      ⟨GateOp.and, [0, 11]⟩,
      ⟨GateOp.or, [13, 4]⟩,
      ⟨GateOp.or, [17, 15]⟩,
      ⟨GateOp.or, [18, 16]⟩
    ],
    output := 19 }

end PEqualNP.Outside.L_meta_75007

theorem PEqualNP.Outside.L_meta_75007 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32742563 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_75007.C, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75007.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel

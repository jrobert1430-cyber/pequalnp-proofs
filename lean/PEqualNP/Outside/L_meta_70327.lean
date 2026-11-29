import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70327

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 7]⟩,
        ⟨GateOp.or, [10, 8]⟩,
        ⟨GateOp.and, [4, 11]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [5, 6]⟩,
        ⟨GateOp.or, [14, 8]⟩,
        ⟨GateOp.and, [13, 15]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [14, 7]⟩,
        ⟨GateOp.and, [17, 18]⟩,
        ⟨GateOp.or, [12, 16]⟩,
        ⟨GateOp.or, [20, 19]⟩ ]
    output := 21 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro i hi w hw
  simp only [C, List.length_cons, List.length_nil] at hi
  interval_cases i <;> simp [C, gateAt] at hw <;> rcases hw with rfl | rfl <;> omega

theorem size_C : C.size ≤ 12 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 14003431 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_70327

theorem PEqualNP.Outside.L_meta_70327 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 14003431 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_70327.C,
   PEqualNP.Outside.L_meta_70327.fanInTwo_C,
   PEqualNP.Outside.L_meta_70327.readsBack_C,
   PEqualNP.Outside.L_meta_70327.size_C,
   PEqualNP.Outside.L_meta_70327.rep_C⟩

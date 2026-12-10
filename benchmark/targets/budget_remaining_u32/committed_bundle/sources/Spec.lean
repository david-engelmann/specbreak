module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Deliberately weak spec for `budget_remaining(budget, spent)`: requires only `r ≤ budget`. -/
def budgetRemainingWeak (program : Program) : Prop :=
  ∃ body, program.bodies = [body] ∧
    ∀ budget spent : BitVec 128,
      truncateBits .i32 budget = budget →
      truncateBits .i32 spent = spent →
      ∃ r : BitVec 128,
        truncateBits .i32 r = r ∧
        r.toNat ≤ budget.toNat ∧
        Behavior (entryProgForBody program 0)
          { args := [.scalar ⟨.i32, false, budget⟩, .scalar ⟨.i32, false, spent⟩] }
          (.returned ⟨.scalar ⟨.i32, false, r⟩, ⟨[]⟩⟩)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := budgetRemainingWeak }

end Spec

end

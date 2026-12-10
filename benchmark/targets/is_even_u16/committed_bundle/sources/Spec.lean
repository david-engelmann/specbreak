module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Deliberately weak spec for `is_even(x)`: requires only `r = true → x % 2 = 0`. -/
def isEvenWeak (program : Program) : Prop :=
  ∃ body, program.bodies = [body] ∧
    ∀ x : BitVec 128,
      truncateBits .i16 x = x →
      ∃ r : Bool,
        (r = true → Nat.mod x.toNat 2 = 0) ∧
        Behavior (entryProgForBody program 0)
          { args := [.scalar ⟨.i16, false, x⟩] }
          (.returned ⟨.bool r, ⟨[]⟩⟩)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := isEvenWeak }

end Spec

end

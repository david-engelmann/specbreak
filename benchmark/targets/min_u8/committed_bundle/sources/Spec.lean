module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Deliberately weak spec for `min(a, b)`: requires only `r ≤ a` and `r ≤ b`. -/
def minWeak (program : Program) : Prop :=
  ∃ body, program.bodies = [body] ∧
    ∀ a b : BitVec 128,
      truncateBits .i8 a = a →
      truncateBits .i8 b = b →
      ∃ r : BitVec 128,
        truncateBits .i8 r = r ∧
        r.toNat ≤ a.toNat ∧ r.toNat ≤ b.toNat ∧
        Behavior (entryProgForBody program 0)
          { args := [.scalar ⟨.i8, false, a⟩, .scalar ⟨.i8, false, b⟩] }
          (.returned ⟨.scalar ⟨.i8, false, r⟩, ⟨[]⟩⟩)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := minWeak }

end Spec

end

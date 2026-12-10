module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Full adequate control spec for `max(a, b)`: `r ≥ a`, `r ≥ b`, and `r = a ∨ r = b`. -/
def maxControl (program : Program) : Prop :=
  ∃ body, program.bodies = [body] ∧
    ∀ a b : BitVec 128,
      truncateBits .i8 a = a →
      truncateBits .i8 b = b →
      ∃ r : BitVec 128,
        truncateBits .i8 r = r ∧
        a.toNat ≤ r.toNat ∧ b.toNat ≤ r.toNat ∧ (r = a ∨ r = b) ∧
        Behavior (entryProgForBody program 0)
          { args := [.scalar ⟨.i8, false, a⟩, .scalar ⟨.i8, false, b⟩] }
          (.returned ⟨.scalar ⟨.i8, false, r⟩, ⟨[]⟩⟩)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := maxControl }

end Spec

end

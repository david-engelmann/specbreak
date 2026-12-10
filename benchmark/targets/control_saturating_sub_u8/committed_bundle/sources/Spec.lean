module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Full adequate control spec for `saturating_sub(a, b)`. -/
def saturatingSubControl (program : Program) : Prop :=
  ∃ body, program.bodies = [body] ∧
    ∀ a b : BitVec 128,
      truncateBits .i8 a = a →
      truncateBits .i8 b = b →
      ∃ r : BitVec 128,
        truncateBits .i8 r = r ∧
        (b.toNat ≤ a.toNat → r.toNat = a.toNat - b.toNat) ∧
        (a.toNat < b.toNat → r.toNat = 0) ∧
        Behavior (entryProgForBody program 0)
          { args := [.scalar ⟨.i8, false, a⟩, .scalar ⟨.i8, false, b⟩] }
          (.returned ⟨.scalar ⟨.i8, false, r⟩, ⟨[]⟩⟩)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := saturatingSubControl }

end Spec

end

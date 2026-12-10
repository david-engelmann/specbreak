module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Deliberately weak spec for `clamp(x, lo, hi)`: requires only `lo ≤ r ≤ hi`. -/
def clampWeak (program : Program) : Prop :=
  ∃ body, program.bodies = [body] ∧
    ∀ x lo hi : BitVec 128,
      truncateBits .i8 x = x →
      truncateBits .i8 lo = lo →
      truncateBits .i8 hi = hi →
      lo.toNat ≤ hi.toNat →
      ∃ r : BitVec 128,
        truncateBits .i8 r = r ∧
        lo.toNat ≤ r.toNat ∧ r.toNat ≤ hi.toNat ∧
        Behavior (entryProgForBody program 0)
          { args := [.scalar ⟨.i8, false, x⟩, .scalar ⟨.i8, false, lo⟩, .scalar ⟨.i8, false, hi⟩] }
          (.returned ⟨.scalar ⟨.i8, false, r⟩, ⟨[]⟩⟩)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := clampWeak }

end Spec

end

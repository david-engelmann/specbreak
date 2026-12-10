module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Deliberately weak spec for `lease_remaining(deadline, now)`: requires only `r ≤ deadline`. -/
def leaseRemainingWeak (program : Program) : Prop :=
  ∃ body, program.bodies = [body] ∧
    ∀ deadline now : BitVec 128,
      truncateBits .i64 deadline = deadline →
      truncateBits .i64 now = now →
      ∃ r : BitVec 128,
        truncateBits .i64 r = r ∧
        r.toNat ≤ deadline.toNat ∧
        Behavior (entryProgForBody program 0)
          { args := [.scalar ⟨.i64, false, deadline⟩, .scalar ⟨.i64, false, now⟩] }
          (.returned ⟨.scalar ⟨.i64, false, r⟩, ⟨[]⟩⟩)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := leaseRemainingWeak }

end Spec

end

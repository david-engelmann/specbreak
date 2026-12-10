module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Deliberately weak spec for `stage_next(stage, pulled)`: requires only `r ≥ stage`. -/
def stageNextWeak (program : Program) : Prop :=
  ∃ body, program.bodies = [body] ∧
    ∀ stage pulled : BitVec 128,
      truncateBits .i8 stage = stage →
      truncateBits .i8 pulled = pulled →
      stage.toNat ≤ 10 →
      pulled.toNat ≤ 1 →
      ∃ r : BitVec 128,
        truncateBits .i8 r = r ∧
        stage.toNat ≤ r.toNat ∧
        Behavior (entryProgForBody program 0)
          { args := [.scalar ⟨.i8, false, stage⟩, .scalar ⟨.i8, false, pulled⟩] }
          (.returned ⟨.scalar ⟨.i8, false, r⟩, ⟨[]⟩⟩)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := stageNextWeak }

end Spec

end

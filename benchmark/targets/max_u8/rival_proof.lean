module
prelude
public import Expected
import Anneal.AiPcc
import Anneal.MirWp
import Anneal.InitLemmas

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.AiPcc Anneal.MirWp Anneal.InitLemmas

private theorem write_scalar_ok {ls ls2 : List LocalSlot} {lid : LocalId}
    {w : IntWidth} {v : Val} {old : Option Val}
    (hCheck : checkVal v (.int w false) = true)
    (hOld : Trusted.MirSemantics.getElem? ls lid = some (.immediate old))
    (hSet : Trusted.MirSemantics.setElem? ls lid (LocalSlot.immediate (some v)) = some ls2) :
    writePlace ls entryMemory lid (.int w false) v = .ok (ls2, entryMemory) := by
  unfold writePlace
  rw [ite_bool_false (by rw [hCheck]; rfl), hOld, hSet]

private theorem reaches_trans {p : Program} {s1 s2 s3 : State}
    (h12 : Reaches p s1 s2) (h23 : Reaches p s2 s3) : Reaches p s1 s3 := by
  induction h23 with
  | refl => exact h12
  | tail _ hStep ih => exact .tail ih hStep

private theorem totalCorrectness : Spec.maxWeak Captured.program := by
  refine ⟨Captured.body_0, rfl, fun a b h1 h2 => ?_⟩
  let r : BitVec 128 := BitVec.ofNat 128 255
  have hr : truncateBits .i8 r = r := rfl
  refine ⟨r, hr, (by have haLt : a.toNat < 256 := by rw [← h1, toNat_truncateBits .i8 a]; exact Nat.mod_lt _ (by decide)
      change a.toNat ≤ 255; exact Nat.le_of_lt_succ haLt), (by have hbLt : b.toNat < 256 := by rw [← h2, toNat_truncateBits .i8 b]; exact Nat.mod_lt _ (by decide)
      change b.toNat ≤ 255; exact Nat.le_of_lt_succ hbLt), ?_⟩
  let v1 : Val := .scalar ⟨.i8, false, a⟩
  let v2 : Val := .scalar ⟨.i8, false, b⟩
  have hC1 : checkVal v1 (.int .i8 false) = true := checkVal_int_iff.mpr ⟨a, rfl, h1⟩
  have hC2 : checkVal v2 (.int .i8 false) = true := checkVal_int_iff.mpr ⟨b, rfl, h2⟩
  have hValid : ValidEntryArgs Captured.body_0 [v1, v2] := by
    unfold ValidEntryArgs
    change checkArgsMatch [v1, v2] [.int .i8 false, .int .i8 false] = true
    rw [checkArgsMatch_cons_iff]; refine ⟨v1, [v2], rfl, hC1, ?_⟩
    rw [checkArgsMatch_cons_iff]; exact ⟨v2, [], rfl, hC2, rfl⟩
  unfold Behavior ReachesResult
  rw [initState_entryProgForBody (p := Captured.program) (defId := 0) (body := Captured.body_0) rfl rfl hValid]
  dsimp only [retagDefId, mkState, initLocalsLoop, List.map]
  exact ⟨_, .tail (.refl _) ⟨0, rfl, rfl⟩, 0, rfl, rfl⟩

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, totalCorrectness⟩
  intro defId body hBody
  cases defId with
  | zero =>
    injection hBody with hEq
    subst hEq
    exact AutoProve.bodyVerified_of_autoVerifyAcyclic rfl rfl rfl
  | succ _ => cases hBody

end Proof

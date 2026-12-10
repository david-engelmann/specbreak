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

private theorem totalCorrectness : Spec.isEvenWeak Captured.program := by
  refine ⟨Captured.body_0, rfl, fun x hx => ?_⟩
  refine ⟨false, (fun h => by cases h), ?_⟩
  let vx : Val := .scalar ⟨.i16, false, x⟩
  have hCx : checkVal vx (.int .i16 false) = true := checkVal_int_iff.mpr ⟨x, rfl, hx⟩
  have hValid : ValidEntryArgs Captured.body_0 [vx] := by
    unfold ValidEntryArgs
    change checkArgsMatch [vx] [.int .i16 false] = true
    rw [checkArgsMatch_cons_iff]; exact ⟨vx, [], rfl, hCx, rfl⟩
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

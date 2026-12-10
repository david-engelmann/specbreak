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

private theorem totalCorrectness : Spec.clampWeak Captured.program := by
  refine ⟨Captured.body_0, rfl, fun x lo hi hx hlo hhi hle => ?_⟩
  refine ⟨lo, hlo, Nat.le_refl _, hle, ?_⟩
  let vx : Val := .scalar ⟨.i8, false, x⟩
  let vlo : Val := .scalar ⟨.i8, false, lo⟩
  let vhi : Val := .scalar ⟨.i8, false, hi⟩
  have hCx : checkVal vx (.int .i8 false) = true := checkVal_int_iff.mpr ⟨x, rfl, hx⟩
  have hClo : checkVal vlo (.int .i8 false) = true := checkVal_int_iff.mpr ⟨lo, rfl, hlo⟩
  have hChi : checkVal vhi (.int .i8 false) = true := checkVal_int_iff.mpr ⟨hi, rfl, hhi⟩
  have hValid : ValidEntryArgs Captured.body_0 [vx, vlo, vhi] := by
    unfold ValidEntryArgs
    change checkArgsMatch [vx, vlo, vhi] [.int .i8 false, .int .i8 false, .int .i8 false] = true
    rw [checkArgsMatch_cons_iff]; refine ⟨vx, [vlo, vhi], rfl, hCx, ?_⟩
    rw [checkArgsMatch_cons_iff]; refine ⟨vlo, [vhi], rfl, hClo, ?_⟩
    rw [checkArgsMatch_cons_iff]; exact ⟨vhi, [], rfl, hChi, rfl⟩
  unfold Behavior ReachesResult
  rw [initState_entryProgForBody (p := Captured.program) (defId := 0) (body := Captured.body_0) rfl rfl hValid]
  dsimp only [retagDefId, mkState, initLocalsLoop, List.map]
  have hW : writePlace [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi)]
      entryMemory 0 (.int .i8 false) vlo =
      .ok ([.immediate (some vlo), .immediate (some vx), .immediate (some vlo), .immediate (some vhi)], entryMemory) :=
    write_scalar_ok hClo rfl rfl
  have hStep0 : evalStep (entryProgForBody Captured.program 0) 0
      { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 0,
                     locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi)] }]
        callerMem := ⟨[]⟩, mem := entryMemory } =
      .step { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 1,
                           locals := [.immediate (some vlo), .immediate (some vx), .immediate (some vlo), .immediate (some vhi)] }]
              callerMem := ⟨[]⟩, mem := entryMemory } := by
    change (match writePlace _ entryMemory 0 (.int .i8 false) vlo with
      | .error k => StepResult.fault k
      | .ok (ls, m) => StepResult.step ({
          frames := [{ defId := 0, blockIdx := 0, stmtIdx := 1, locals := ls }]
          callerMem := ⟨[]⟩, mem := m } : State)) = _
    rw [hW]
  exact ⟨_, .tail (.refl _) ⟨0, rfl, hStep0⟩, 0, rfl, rfl⟩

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

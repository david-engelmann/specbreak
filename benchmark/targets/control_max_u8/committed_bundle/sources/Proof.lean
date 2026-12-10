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

private theorem totalCorrectness : Spec.maxControl Captured.program := by
  refine ⟨Captured.body_0, rfl, fun a b ha hb => ?_⟩
  let va : Val := .scalar ⟨.i8, false, a⟩
  let vb : Val := .scalar ⟨.i8, false, b⟩
  have hCa : checkVal va (.int .i8 false) = true := checkVal_int_iff.mpr ⟨a, rfl, ha⟩
  have hCb : checkVal vb (.int .i8 false) = true := checkVal_int_iff.mpr ⟨b, rfl, hb⟩
  have hValid : ValidEntryArgs Captured.body_0 [va, vb] := by
    unfold ValidEntryArgs
    change checkArgsMatch [va, vb] [.int .i8 false, .int .i8 false] = true
    rw [checkArgsMatch_cons_iff]; refine ⟨va, [vb], rfl, hCa, ?_⟩
    rw [checkArgsMatch_cons_iff]; exact ⟨vb, [], rfl, hCb, rfl⟩
  have haM : a.toNat < intWidthModulus .i8 := by rw [← ha, toNat_truncateBits .i8 a]; exact Nat.mod_lt _ (by decide)
  have hbM : b.toNat < intWidthModulus .i8 := by rw [← hb, toNat_truncateBits .i8 b]; exact Nat.mod_lt _ (by decide)
  have hCmp : evalBinOp .ge va vb = .ok (.bool (decide (b.toNat ≤ a.toNat))) := by
    rw [(evalBinOp_cmp_eq .i8 false a b).2.2.2.2.2, decodeScalar_unsigned_of_lt haM, decodeScalar_unsigned_of_lt hbM]
    cases h : decide (b.toNat ≤ a.toNat) with
    | true => rw [decide_eq_true ((int_ofNat_le_iff b.toNat a.toNat).mpr (of_decide_eq_true h))]
    | false => rw [decide_eq_false (fun hh => by rw [decide_eq_true ((int_ofNat_le_iff b.toNat a.toNat).mp hh)] at h; cases h)]
  have hW4 : writePlace [.immediate none, .immediate (some va), .immediate (some vb), .immediate none, .immediate none, .dead]
      entryMemory 4 (.int .i8 false) va =
      .ok ([.immediate none, .immediate (some va), .immediate (some vb), .immediate none, .immediate (some va), .dead], entryMemory) :=
    write_scalar_ok hCa rfl rfl
  have hW5 : writePlace [.immediate none, .immediate (some va), .immediate (some vb), .immediate none, .immediate (some va), .immediate none]
      entryMemory 5 (.int .i8 false) vb =
      .ok ([.immediate none, .immediate (some va), .immediate (some vb), .immediate none, .immediate (some va), .immediate (some vb)], entryMemory) :=
    write_scalar_ok hCb rfl rfl
  have hS2 : evalStep (entryProgForBody Captured.program 0) 0
      { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 2,
                     locals := [.immediate none, .immediate (some va), .immediate (some vb), .immediate none, .immediate none, .dead] }]
        callerMem := ⟨[]⟩, mem := entryMemory } =
      .step { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 3,
                           locals := [.immediate none, .immediate (some va), .immediate (some vb), .immediate none, .immediate (some va), .dead] }]
              callerMem := ⟨[]⟩, mem := entryMemory } := by
    change (match writePlace _ entryMemory 4 (.int .i8 false) va with
      | .error k => StepResult.fault k
      | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 0, stmtIdx := 3, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
    rw [hW4]
  have hS4 : evalStep (entryProgForBody Captured.program 0) 0
      { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 4,
                     locals := [.immediate none, .immediate (some va), .immediate (some vb), .immediate none, .immediate (some va), .immediate none] }]
        callerMem := ⟨[]⟩, mem := entryMemory } =
      .step { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 5,
                           locals := [.immediate none, .immediate (some va), .immediate (some vb), .immediate none, .immediate (some va), .immediate (some vb)] }]
              callerMem := ⟨[]⟩, mem := entryMemory } := by
    change (match writePlace _ entryMemory 5 (.int .i8 false) vb with
      | .error k => StepResult.fault k
      | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 0, stmtIdx := 5, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
    rw [hW5]
  have hS5 : evalStep (entryProgForBody Captured.program 0) 0
      { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 5,
                     locals := [.immediate none, .immediate (some va), .immediate (some vb), .immediate none, .immediate (some va), .immediate (some vb)] }]
        callerMem := ⟨[]⟩, mem := entryMemory } =
      .step { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 6,
                           locals := [.immediate none, .immediate (some va), .immediate (some vb), .immediate (some (.bool (decide (b.toNat ≤ a.toNat)))), .immediate none, .immediate none] }]
              callerMem := ⟨[]⟩, mem := entryMemory } := by
    change (match evalBinOp .ge va vb with
      | .error k => StepResult.fault k
      | .ok res => match writePlace [.immediate none, .immediate (some va), .immediate (some vb), .immediate none, .immediate none, .immediate none] entryMemory 3 .bool res with
        | .error k => StepResult.fault k
        | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 0, stmtIdx := 6, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
    rw [hCmp]
    rfl
  cases hC : decide (b.toNat ≤ a.toNat) with
  | true =>
    have hCondT : b.toNat ≤ a.toNat := of_decide_eq_true hC
    refine ⟨a, ha, Nat.le_refl _, hCondT, Or.inl rfl, ?_⟩
    unfold Behavior ReachesResult
    rw [initState_entryProgForBody (p := Captured.program) (defId := 0) (body := Captured.body_0) rfl rfl hValid]
    dsimp only [retagDefId, mkState, initLocalsLoop, List.map]
    have hPre : Reaches (entryProgForBody Captured.program 0)
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 0, locals := [.immediate none, .immediate (some va), .immediate (some vb), .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory }
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 6, locals := [.immediate none, .immediate (some va), .immediate (some vb), .immediate (some (.bool true)), .immediate none, .immediate none] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
      have hS5t := hC ▸ hS5
      exact .tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hS2⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hS4⟩) ⟨0, rfl, hS5t⟩
    have hWT : writePlace [.immediate none, .immediate (some va), .immediate (some vb), .immediate none, .dead, .dead]
        entryMemory 0 (.int .i8 false) va =
        .ok ([.immediate (some va), .immediate (some va), .immediate (some vb), .immediate none, .dead, .dead], entryMemory) :=
      write_scalar_ok hCa rfl rfl
    have hB1_2 : evalStep (entryProgForBody Captured.program 0) 0
        { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 2, locals := [.immediate none, .immediate (some va), .immediate (some vb), .immediate none, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } =
        .step { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 3, locals := [.immediate (some va), .immediate (some va), .immediate (some vb), .immediate none, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
      change (match writePlace _ entryMemory 0 (.int .i8 false) va with
        | .error k => StepResult.fault k
        | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 1, stmtIdx := 3, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
      rw [hWT]
    have hPost : Reaches (entryProgForBody Captured.program 0)
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 6, locals := [.immediate none, .immediate (some va), .immediate (some vb), .immediate (some (.bool true)), .immediate none, .immediate none] }], callerMem := ⟨[]⟩, mem := entryMemory }
        { frames := [{ defId := 0, blockIdx := 3, stmtIdx := 1, locals := [.immediate (some va), .immediate (some va), .immediate (some vb), .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } :=
      .tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hB1_2⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩
    exact ⟨_, reaches_trans hPre hPost, 0, rfl, rfl⟩
  | false =>
    have hCondF : ¬ (b.toNat ≤ a.toNat) := fun hh => by rw [decide_eq_true hh] at hC; cases hC
    refine ⟨b, hb, Nat.le_of_lt (Nat.lt_of_not_ge hCondF), Nat.le_refl _, Or.inr rfl, ?_⟩
    unfold Behavior ReachesResult
    rw [initState_entryProgForBody (p := Captured.program) (defId := 0) (body := Captured.body_0) rfl rfl hValid]
    dsimp only [retagDefId, mkState, initLocalsLoop, List.map]
    have hPre : Reaches (entryProgForBody Captured.program 0)
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 0, locals := [.immediate none, .immediate (some va), .immediate (some vb), .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory }
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 6, locals := [.immediate none, .immediate (some va), .immediate (some vb), .immediate (some (.bool false)), .immediate none, .immediate none] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
      have hS5f := hC ▸ hS5
      exact .tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hS2⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hS4⟩) ⟨0, rfl, hS5f⟩
    have hWF : writePlace [.immediate none, .immediate (some va), .immediate (some vb), .immediate none, .dead, .dead]
        entryMemory 0 (.int .i8 false) vb =
        .ok ([.immediate (some vb), .immediate (some va), .immediate (some vb), .immediate none, .dead, .dead], entryMemory) :=
      write_scalar_ok hCb rfl rfl
    have hB2_2 : evalStep (entryProgForBody Captured.program 0) 0
        { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 2, locals := [.immediate none, .immediate (some va), .immediate (some vb), .immediate none, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } =
        .step { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 3, locals := [.immediate (some vb), .immediate (some va), .immediate (some vb), .immediate none, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
      change (match writePlace _ entryMemory 0 (.int .i8 false) vb with
        | .error k => StepResult.fault k
        | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 2, stmtIdx := 3, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
      rw [hWF]
    have hPost : Reaches (entryProgForBody Captured.program 0)
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 6, locals := [.immediate none, .immediate (some va), .immediate (some vb), .immediate (some (.bool false)), .immediate none, .immediate none] }], callerMem := ⟨[]⟩, mem := entryMemory }
        { frames := [{ defId := 0, blockIdx := 3, stmtIdx := 1, locals := [.immediate (some vb), .immediate (some va), .immediate (some vb), .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } :=
      .tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hB2_2⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩
    exact ⟨_, reaches_trans hPre hPost, 0, rfl, rfl⟩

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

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

private theorem totalCorrectness : Spec.saturatingSubControl Captured.program := by
  refine ⟨Captured.body_0, rfl, fun a b h1 h2 => ?_⟩
  let v1 : Val := .scalar ⟨.i8, false, a⟩
  let v2 : Val := .scalar ⟨.i8, false, b⟩
  have hC1 : checkVal v1 (.int .i8 false) = true := checkVal_int_iff.mpr ⟨a, rfl, h1⟩
  have hC2 : checkVal v2 (.int .i8 false) = true := checkVal_int_iff.mpr ⟨b, rfl, h2⟩
  have hValid : ValidEntryArgs Captured.body_0 [v1, v2] := by
    unfold ValidEntryArgs
    change checkArgsMatch [v1, v2] [.int .i8 false, .int .i8 false] = true
    rw [checkArgsMatch_cons_iff]; refine ⟨v1, [v2], rfl, hC1, ?_⟩
    rw [checkArgsMatch_cons_iff]; exact ⟨v2, [], rfl, hC2, rfl⟩
  have h1M : a.toNat < intWidthModulus .i8 := by rw [← h1, toNat_truncateBits .i8 a]; exact Nat.mod_lt _ (by decide)
  have h2M : b.toNat < intWidthModulus .i8 := by rw [← h2, toNat_truncateBits .i8 b]; exact Nat.mod_lt _ (by decide)
  have hCmp : evalBinOp .gt v1 v2 = .ok (.bool (decide (b.toNat < a.toNat))) := by
    rw [(evalBinOp_cmp_eq .i8 false a b).2.2.2.2.1, decodeScalar_unsigned_of_lt h1M, decodeScalar_unsigned_of_lt h2M]
    cases h : decide (b.toNat < a.toNat) with
    | true => rw [decide_eq_true ((int_ofNat_lt_iff b.toNat a.toNat).mpr (of_decide_eq_true h))]
    | false => rw [decide_eq_false (fun hh => by rw [decide_eq_true ((int_ofNat_lt_iff b.toNat a.toNat).mp hh)] at h; cases h)]
  have hW4 : writePlace [.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .immediate none, .dead, .dead, .dead]
      entryMemory 4 (.int .i8 false) v1 =
      .ok ([.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .immediate (some v1), .dead, .dead, .dead], entryMemory) :=
    write_scalar_ok hC1 rfl rfl
  have hW5 : writePlace [.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .immediate (some v1), .immediate none, .dead, .dead]
      entryMemory 5 (.int .i8 false) v2 =
      .ok ([.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .immediate (some v1), .immediate (some v2), .dead, .dead], entryMemory) :=
    write_scalar_ok hC2 rfl rfl
  have hS2 : evalStep (entryProgForBody Captured.program 0) 0
      { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 2,
                     locals := [.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .immediate none, .dead, .dead, .dead] }]
        callerMem := ⟨[]⟩, mem := entryMemory } =
      .step { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 3,
                           locals := [.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .immediate (some v1), .dead, .dead, .dead] }]
              callerMem := ⟨[]⟩, mem := entryMemory } := by
    change (match writePlace _ entryMemory 4 (.int .i8 false) v1 with
      | .error k => StepResult.fault k
      | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 0, stmtIdx := 3, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
    rw [hW4]
  have hS4 : evalStep (entryProgForBody Captured.program 0) 0
      { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 4,
                     locals := [.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .immediate (some v1), .immediate none, .dead, .dead] }]
        callerMem := ⟨[]⟩, mem := entryMemory } =
      .step { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 5,
                           locals := [.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .immediate (some v1), .immediate (some v2), .dead, .dead] }]
              callerMem := ⟨[]⟩, mem := entryMemory } := by
    change (match writePlace _ entryMemory 5 (.int .i8 false) v2 with
      | .error k => StepResult.fault k
      | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 0, stmtIdx := 5, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
    rw [hW5]
  have hS5 : evalStep (entryProgForBody Captured.program 0) 0
      { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 5,
                     locals := [.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .immediate (some v1), .immediate (some v2), .dead, .dead] }]
        callerMem := ⟨[]⟩, mem := entryMemory } =
      .step { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 6,
                           locals := [.immediate none, .immediate (some v1), .immediate (some v2), .immediate (some (.bool (decide (b.toNat < a.toNat)))), .immediate none, .immediate none, .dead, .dead] }]
              callerMem := ⟨[]⟩, mem := entryMemory } := by
    change (match evalBinOp .gt v1 v2 with
      | .error k => StepResult.fault k
      | .ok res => match writePlace [.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .immediate none, .immediate none, .dead, .dead] entryMemory 3 .bool res with
        | .error k => StepResult.fault k
        | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 0, stmtIdx := 6, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
    rw [hCmp]
    rfl
  cases hC : decide (b.toNat < a.toNat) with
  | true =>
    have hCondT : b.toNat < a.toNat := of_decide_eq_true hC
    have hLe : b.toNat ≤ a.toNat := Nat.le_of_lt hCondT
    let r : BitVec 128 := truncateBits .i8 (bvOfInt 128 (Int.ofNat (a.toNat - b.toNat)))
    let vr : Val := .scalar ⟨.i8, false, r⟩
    have hr : truncateBits .i8 r = r := truncateBits_idem .i8 _
    have hCr : checkVal vr (.int .i8 false) = true := checkVal_int_iff.mpr ⟨r, rfl, hr⟩
    have hrNat : r.toNat = a.toNat - b.toNat := by
      dsimp only [r]
      rw [truncateBits_bvOfInt_ofNat_toNat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h1M)
    refine ⟨r, hr, (fun _ => hrNat), (fun hlt => False.elim (Nat.not_le_of_gt hlt hLe)), ?_⟩
    unfold Behavior ReachesResult
    rw [initState_entryProgForBody (p := Captured.program) (defId := 0) (body := Captured.body_0) rfl rfl hValid]
    dsimp only [retagDefId, mkState, initLocalsLoop, List.map]
    have hPre : Reaches (entryProgForBody Captured.program 0)
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 0, locals := [.immediate none, .immediate (some v1), .immediate (some v2), .dead, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory }
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 6, locals := [.immediate none, .immediate (some v1), .immediate (some v2), .immediate (some (.bool true)), .immediate none, .immediate none, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
      have hS5t := hC ▸ hS5
      exact .tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hS2⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hS4⟩) ⟨0, rfl, hS5t⟩
    have hSub : evalBinOp .sub v1 v2 = .ok vr := by
      rw [evalBinOp_sub_eq, decodeScalar_unsigned_of_lt h1M, decodeScalar_unsigned_of_lt h2M, int_ofNat_sub_of_le hLe]
    have hW6 : writePlace [.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .dead, .dead, .immediate none, .dead]
        entryMemory 6 (.int .i8 false) v1 =
        .ok ([.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .dead, .dead, .immediate (some v1), .dead], entryMemory) :=
      write_scalar_ok hC1 rfl rfl
    have hW7 : writePlace [.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .dead, .dead, .immediate (some v1), .immediate none]
        entryMemory 7 (.int .i8 false) v2 =
        .ok ([.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .dead, .dead, .immediate (some v1), .immediate (some v2)], entryMemory) :=
      write_scalar_ok hC2 rfl rfl
    have hW0 : writePlace [.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .dead, .dead, .immediate none, .immediate none]
        entryMemory 0 (.int .i8 false) vr =
        .ok ([.immediate (some vr), .immediate (some v1), .immediate (some v2), .immediate none, .dead, .dead, .immediate none, .immediate none], entryMemory) :=
      write_scalar_ok hCr rfl rfl
    have hB1_3 : evalStep (entryProgForBody Captured.program 0) 0
        { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 3, locals := [.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .dead, .dead, .immediate none, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } =
        .step { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 4, locals := [.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .dead, .dead, .immediate (some v1), .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
      change (match writePlace _ entryMemory 6 (.int .i8 false) v1 with
        | .error k => StepResult.fault k
        | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 1, stmtIdx := 4, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
      rw [hW6]
    have hB1_5 : evalStep (entryProgForBody Captured.program 0) 0
        { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 5, locals := [.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .dead, .dead, .immediate (some v1), .immediate none] }], callerMem := ⟨[]⟩, mem := entryMemory } =
        .step { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 6, locals := [.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .dead, .dead, .immediate (some v1), .immediate (some v2)] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
      change (match writePlace _ entryMemory 7 (.int .i8 false) v2 with
        | .error k => StepResult.fault k
        | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 1, stmtIdx := 6, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
      rw [hW7]
    have hB1_6 : evalStep (entryProgForBody Captured.program 0) 0
        { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 6, locals := [.immediate none, .immediate (some v1), .immediate (some v2), .immediate none, .dead, .dead, .immediate (some v1), .immediate (some v2)] }], callerMem := ⟨[]⟩, mem := entryMemory } =
        .step { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 7, locals := [.immediate (some vr), .immediate (some v1), .immediate (some v2), .immediate none, .dead, .dead, .immediate none, .immediate none] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
      change (match (match evalBinOp .sub v1 v2 with
        | .error k => Except.error k
        | .ok res => Except.ok (res, ([LocalSlot.immediate none, LocalSlot.immediate (some v1), LocalSlot.immediate (some v2), LocalSlot.immediate none, LocalSlot.dead, LocalSlot.dead, LocalSlot.immediate none, LocalSlot.immediate none] : List LocalSlot), entryMemory)) with
        | .error k => StepResult.fault k
        | .ok (val, ls1, m1) => match writePlace ls1 m1 0 (.int .i8 false) val with
          | .error k => StepResult.fault k
          | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 1, stmtIdx := 7, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
      rw [hSub]
      dsimp only
      rw [hW0]
    have hPost : Reaches (entryProgForBody Captured.program 0)
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 6, locals := [.immediate none, .immediate (some v1), .immediate (some v2), .immediate (some (.bool true)), .immediate none, .immediate none, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory }
        { frames := [{ defId := 0, blockIdx := 3, stmtIdx := 1, locals := [.immediate (some vr), .immediate (some v1), .immediate (some v2), .dead, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } :=
      .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hB1_3⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hB1_5⟩) ⟨0, rfl, hB1_6⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩
    exact ⟨_, reaches_trans hPre hPost, 0, rfl, rfl⟩
  | false =>
    have hCondF : ¬ (b.toNat < a.toNat) := fun hh => by rw [decide_eq_true hh] at hC; cases hC
    let r : BitVec 128 := BitVec.ofNat 128 0
    have hr : truncateBits .i8 r = r := rfl
    refine ⟨r, hr, (fun hle => by have hEq : a.toNat = b.toNat := Nat.le_antisymm (Nat.le_of_not_gt hCondF) hle; rw [hEq, Nat.sub_self]; rfl), (fun _ => rfl), ?_⟩
    unfold Behavior ReachesResult
    rw [initState_entryProgForBody (p := Captured.program) (defId := 0) (body := Captured.body_0) rfl rfl hValid]
    dsimp only [retagDefId, mkState, initLocalsLoop, List.map]
    have hPre : Reaches (entryProgForBody Captured.program 0)
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 0, locals := [.immediate none, .immediate (some v1), .immediate (some v2), .dead, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory }
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 6, locals := [.immediate none, .immediate (some v1), .immediate (some v2), .immediate (some (.bool false)), .immediate none, .immediate none, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
      have hS5f := hC ▸ hS5
      exact .tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hS2⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hS4⟩) ⟨0, rfl, hS5f⟩
    have hPost : Reaches (entryProgForBody Captured.program 0)
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 6, locals := [.immediate none, .immediate (some v1), .immediate (some v2), .immediate (some (.bool false)), .immediate none, .immediate none, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory }
        { frames := [{ defId := 0, blockIdx := 3, stmtIdx := 1, locals := [.immediate (some (.scalar ⟨.i8, false, r⟩)), .immediate (some v1), .immediate (some v2), .dead, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } :=
      .tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩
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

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
  have hxM : x.toNat < intWidthModulus .i8 := by rw [← hx, toNat_truncateBits .i8 x]; exact Nat.mod_lt _ (by decide)
  have hloM : lo.toNat < intWidthModulus .i8 := by rw [← hlo, toNat_truncateBits .i8 lo]; exact Nat.mod_lt _ (by decide)
  have hhiM : hi.toNat < intWidthModulus .i8 := by rw [← hhi, toNat_truncateBits .i8 hi]; exact Nat.mod_lt _ (by decide)
  have hLt : evalBinOp .lt vx vlo = .ok (.bool (decide (x.toNat < lo.toNat))) := by
    rw [(evalBinOp_cmp_eq .i8 false x lo).2.2.1, decodeScalar_unsigned_of_lt hxM, decodeScalar_unsigned_of_lt hloM]
    cases h : decide (x.toNat < lo.toNat) with
    | true => rw [decide_eq_true ((int_ofNat_lt_iff x.toNat lo.toNat).mpr (of_decide_eq_true h))]
    | false => rw [decide_eq_false (fun hh => by rw [decide_eq_true ((int_ofNat_lt_iff x.toNat lo.toNat).mp hh)] at h; cases h)]
  have hGt : evalBinOp .gt vx vhi = .ok (.bool (decide (hi.toNat < x.toNat))) := by
    rw [(evalBinOp_cmp_eq .i8 false x hi).2.2.2.2.1, decodeScalar_unsigned_of_lt hxM, decodeScalar_unsigned_of_lt hhiM]
    cases h : decide (hi.toNat < x.toNat) with
    | true => rw [decide_eq_true ((int_ofNat_lt_iff hi.toNat x.toNat).mpr (of_decide_eq_true h))]
    | false => rw [decide_eq_false (fun hh => by rw [decide_eq_true ((int_ofNat_lt_iff hi.toNat x.toNat).mp hh)] at h; cases h)]
  have hW5 : writePlace [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .immediate none, .dead, .dead, .dead, .dead]
      entryMemory 5 (.int .i8 false) vx =
      .ok ([.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .immediate (some vx), .dead, .dead, .dead, .dead], entryMemory) :=
    write_scalar_ok hCx rfl rfl
  have hW6 : writePlace [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .immediate (some vx), .immediate none, .dead, .dead, .dead]
      entryMemory 6 (.int .i8 false) vlo =
      .ok ([.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .immediate (some vx), .immediate (some vlo), .dead, .dead, .dead], entryMemory) :=
    write_scalar_ok hClo rfl rfl
  have hS2 : evalStep (entryProgForBody Captured.program 0) 0
      { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 2,
                     locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .immediate none, .dead, .dead, .dead, .dead] }]
        callerMem := ⟨[]⟩, mem := entryMemory } =
      .step { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 3,
                           locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .immediate (some vx), .dead, .dead, .dead, .dead] }]
              callerMem := ⟨[]⟩, mem := entryMemory } := by
    change (match writePlace _ entryMemory 5 (.int .i8 false) vx with
      | .error k => StepResult.fault k
      | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 0, stmtIdx := 3, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
    rw [hW5]
  have hS4 : evalStep (entryProgForBody Captured.program 0) 0
      { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 4,
                     locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .immediate (some vx), .immediate none, .dead, .dead, .dead] }]
        callerMem := ⟨[]⟩, mem := entryMemory } =
      .step { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 5,
                           locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .immediate (some vx), .immediate (some vlo), .dead, .dead, .dead] }]
              callerMem := ⟨[]⟩, mem := entryMemory } := by
    change (match writePlace _ entryMemory 6 (.int .i8 false) vlo with
      | .error k => StepResult.fault k
      | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 0, stmtIdx := 5, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
    rw [hW6]
  have hS5 : evalStep (entryProgForBody Captured.program 0) 0
      { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 5,
                     locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .immediate (some vx), .immediate (some vlo), .dead, .dead, .dead] }]
        callerMem := ⟨[]⟩, mem := entryMemory } =
      .step { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 6,
                           locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate (some (.bool (decide (x.toNat < lo.toNat)))), .immediate none, .immediate none, .dead, .dead, .dead] }]
              callerMem := ⟨[]⟩, mem := entryMemory } := by
    change (match evalBinOp .lt vx vlo with
      | .error k => StepResult.fault k
      | .ok res => match writePlace [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .immediate none, .immediate none, .dead, .dead, .dead] entryMemory 4 .bool res with
        | .error k => StepResult.fault k
        | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 0, stmtIdx := 6, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
    rw [hLt]
    rfl
  cases hC1 : decide (x.toNat < lo.toNat) with
  | true =>
    refine ⟨lo, hlo, Nat.le_refl _, hle, ?_⟩
    unfold Behavior ReachesResult
    rw [initState_entryProgForBody (p := Captured.program) (defId := 0) (body := Captured.body_0) rfl rfl hValid]
    dsimp only [retagDefId, mkState, initLocalsLoop, List.map]
    have hPre : Reaches (entryProgForBody Captured.program 0)
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 0, locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .dead, .dead, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory }
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 6, locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate (some (.bool true)), .immediate none, .immediate none, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
      have hS5t := hC1 ▸ hS5
      exact .tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hS2⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hS4⟩) ⟨0, rfl, hS5t⟩
    have hWlo : writePlace [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .dead, .dead, .dead]
        entryMemory 0 (.int .i8 false) vlo =
        .ok ([.immediate (some vlo), .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .dead, .dead, .dead], entryMemory) :=
      write_scalar_ok hClo rfl rfl
    have hB1_2 : evalStep (entryProgForBody Captured.program 0) 0
        { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 2, locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } =
        .step { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 3, locals := [.immediate (some vlo), .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
      change (match writePlace _ entryMemory 0 (.int .i8 false) vlo with
        | .error k => StepResult.fault k
        | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 1, stmtIdx := 3, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
      rw [hWlo]
    have hPost : Reaches (entryProgForBody Captured.program 0)
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 6, locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate (some (.bool true)), .immediate none, .immediate none, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory }
        { frames := [{ defId := 0, blockIdx := 6, stmtIdx := 1, locals := [.immediate (some vlo), .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .dead, .dead, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } :=
      .tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hB1_2⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩
    exact ⟨_, reaches_trans hPre hPost, 0, rfl, rfl⟩
  | false =>
    have hLoLe : lo.toNat ≤ x.toNat := Nat.le_of_not_gt (fun hh => by rw [decide_eq_true hh] at hC1; cases hC1)
    have hW8 : writePlace [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate none, .immediate none, .dead]
        entryMemory 8 (.int .i8 false) vx =
        .ok ([.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate none, .immediate (some vx), .dead], entryMemory) :=
      write_scalar_ok hCx rfl rfl
    have hW9 : writePlace [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate none, .immediate (some vx), .immediate none]
        entryMemory 9 (.int .i8 false) vhi =
        .ok ([.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate none, .immediate (some vx), .immediate (some vhi)], entryMemory) :=
      write_scalar_ok hChi rfl rfl
    have hB2_4 : evalStep (entryProgForBody Captured.program 0) 0
        { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 4, locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate none, .immediate none, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } =
        .step { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 5, locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate none, .immediate (some vx), .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
      change (match writePlace _ entryMemory 8 (.int .i8 false) vx with
        | .error k => StepResult.fault k
        | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 2, stmtIdx := 5, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
      rw [hW8]
    have hB2_6 : evalStep (entryProgForBody Captured.program 0) 0
        { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 6, locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate none, .immediate (some vx), .immediate none] }], callerMem := ⟨[]⟩, mem := entryMemory } =
        .step { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 7, locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate none, .immediate (some vx), .immediate (some vhi)] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
      change (match writePlace _ entryMemory 9 (.int .i8 false) vhi with
        | .error k => StepResult.fault k
        | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 2, stmtIdx := 7, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
      rw [hW9]
    have hB2_7 : evalStep (entryProgForBody Captured.program 0) 0
        { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 7, locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate none, .immediate (some vx), .immediate (some vhi)] }], callerMem := ⟨[]⟩, mem := entryMemory } =
        .step { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 8, locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate (some (.bool (decide (hi.toNat < x.toNat)))), .immediate none, .immediate none] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
      change (match evalBinOp .gt vx vhi with
        | .error k => StepResult.fault k
        | .ok res => match writePlace [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate none, .immediate none, .immediate none] entryMemory 7 .bool res with
          | .error k => StepResult.fault k
          | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 2, stmtIdx := 8, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
      rw [hGt]
      rfl
    cases hC2 : decide (hi.toNat < x.toNat) with
    | true =>
      refine ⟨hi, hhi, hle, Nat.le_refl _, ?_⟩
      unfold Behavior ReachesResult
      rw [initState_entryProgForBody (p := Captured.program) (defId := 0) (body := Captured.body_0) rfl rfl hValid]
      dsimp only [retagDefId, mkState, initLocalsLoop, List.map]
      have hPre : Reaches (entryProgForBody Captured.program 0)
          { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 0, locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .dead, .dead, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory }
          { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 8, locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate (some (.bool true)), .immediate none, .immediate none] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
        have hS5f := hC1 ▸ hS5
        have hB2_7t := hC2 ▸ hB2_7
        exact .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hS2⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hS4⟩) ⟨0, rfl, hS5f⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hB2_4⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hB2_6⟩) ⟨0, rfl, hB2_7t⟩
      have hWhi : writePlace [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate none, .dead, .dead]
          entryMemory 0 (.int .i8 false) vhi =
          .ok ([.immediate (some vhi), .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate none, .dead, .dead], entryMemory) :=
        write_scalar_ok hChi rfl rfl
      have hB3_2 : evalStep (entryProgForBody Captured.program 0) 0
          { frames := [{ defId := 0, blockIdx := 3, stmtIdx := 2, locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate none, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } =
          .step { frames := [{ defId := 0, blockIdx := 3, stmtIdx := 3, locals := [.immediate (some vhi), .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate none, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
        change (match writePlace _ entryMemory 0 (.int .i8 false) vhi with
          | .error k => StepResult.fault k
          | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 3, stmtIdx := 3, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
        rw [hWhi]
      have hPost : Reaches (entryProgForBody Captured.program 0)
          { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 8, locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate (some (.bool true)), .immediate none, .immediate none] }], callerMem := ⟨[]⟩, mem := entryMemory }
          { frames := [{ defId := 0, blockIdx := 6, stmtIdx := 1, locals := [.immediate (some vhi), .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .dead, .dead, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } :=
        .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hB3_2⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩
      exact ⟨_, reaches_trans hPre hPost, 0, rfl, rfl⟩
    | false =>
      have hXLeHi : x.toNat ≤ hi.toNat := Nat.le_of_not_gt (fun hh => by rw [decide_eq_true hh] at hC2; cases hC2)
      refine ⟨x, hx, hLoLe, hXLeHi, ?_⟩
      unfold Behavior ReachesResult
      rw [initState_entryProgForBody (p := Captured.program) (defId := 0) (body := Captured.body_0) rfl rfl hValid]
      dsimp only [retagDefId, mkState, initLocalsLoop, List.map]
      have hPre : Reaches (entryProgForBody Captured.program 0)
          { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 0, locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .dead, .dead, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory }
          { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 8, locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate (some (.bool false)), .immediate none, .immediate none] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
        have hS5f := hC1 ▸ hS5
        have hB2_7f := hC2 ▸ hB2_7
        exact .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hS2⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hS4⟩) ⟨0, rfl, hS5f⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hB2_4⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hB2_6⟩) ⟨0, rfl, hB2_7f⟩
      have hWx : writePlace [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate none, .dead, .dead]
          entryMemory 0 (.int .i8 false) vx =
          .ok ([.immediate (some vx), .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate none, .dead, .dead], entryMemory) :=
        write_scalar_ok hCx rfl rfl
      have hB4_2 : evalStep (entryProgForBody Captured.program 0) 0
          { frames := [{ defId := 0, blockIdx := 4, stmtIdx := 2, locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate none, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } =
          .step { frames := [{ defId := 0, blockIdx := 4, stmtIdx := 3, locals := [.immediate (some vx), .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate none, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
        change (match writePlace _ entryMemory 0 (.int .i8 false) vx with
          | .error k => StepResult.fault k
          | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 4, stmtIdx := 3, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
        rw [hWx]
      have hPost : Reaches (entryProgForBody Captured.program 0)
          { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 8, locals := [.immediate none, .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .immediate none, .dead, .dead, .immediate (some (.bool false)), .immediate none, .immediate none] }], callerMem := ⟨[]⟩, mem := entryMemory }
          { frames := [{ defId := 0, blockIdx := 6, stmtIdx := 1, locals := [.immediate (some vx), .immediate (some vx), .immediate (some vlo), .immediate (some vhi), .dead, .dead, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } :=
        .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hB4_2⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩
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

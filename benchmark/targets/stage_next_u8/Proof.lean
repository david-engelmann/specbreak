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

private theorem totalCorrectness : Spec.stageNextWeak Captured.program := by
  refine ⟨Captured.body_0, rfl, fun stage pulled hs hp hStageLe _hPulled => ?_⟩
  let vs : Val := .scalar ⟨.i8, false, stage⟩
  let vp : Val := .scalar ⟨.i8, false, pulled⟩
  have hCs : checkVal vs (.int .i8 false) = true := checkVal_int_iff.mpr ⟨stage, rfl, hs⟩
  have hCp : checkVal vp (.int .i8 false) = true := checkVal_int_iff.mpr ⟨pulled, rfl, hp⟩
  have hValid : ValidEntryArgs Captured.body_0 [vs, vp] := by
    unfold ValidEntryArgs
    change checkArgsMatch [vs, vp] [.int .i8 false, .int .i8 false] = true
    rw [checkArgsMatch_cons_iff]; refine ⟨vs, [vp], rfl, hCs, ?_⟩
    rw [checkArgsMatch_cons_iff]; exact ⟨vp, [], rfl, hCp, rfl⟩
  have hsM : stage.toNat < intWidthModulus .i8 := by rw [← hs, toNat_truncateBits .i8 stage]; exact Nat.mod_lt _ (by decide)
  have hpM : pulled.toNat < intWidthModulus .i8 := by rw [← hp, toNat_truncateBits .i8 pulled]; exact Nat.mod_lt _ (by decide)
  have hNe : evalBinOp .ne vp (.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩) = .ok (.bool (decide (pulled.toNat ≠ 0))) := by
    rw [(evalBinOp_cmp_eq .i8 false pulled (BitVec.ofNat 128 0)).2.1,
        decodeScalar_unsigned_of_lt hpM,
        decodeScalar_unsigned_of_lt (by decide : (BitVec.ofNat 128 0).toNat < intWidthModulus .i8)]
    have h0 : (BitVec.ofNat 128 0).toNat = 0 := rfl
    rw [h0]
    cases h : decide (pulled.toNat ≠ 0) with
    | true =>
      have hNz : pulled.toNat ≠ 0 := of_decide_eq_true h
      have hBne : (Int.ofNat pulled.toNat != Int.ofNat 0) = true := by
        cases hc : (Int.ofNat pulled.toNat != Int.ofNat 0) with
        | true => rfl
        | false =>
          have hBeq : (Int.ofNat pulled.toNat == Int.ofNat 0) = true := by
            dsimp only [bne] at hc
            cases hb : (Int.ofNat pulled.toNat == Int.ofNat 0) with
            | true => rfl
            | false => rw [hb] at hc; cases hc
          exact False.elim (hNz (Int.ofNat.inj (of_decide_eq_true hBeq)))
      rw [hBne]
    | false =>
      have hZ : pulled.toNat = 0 := by
        cases hz : pulled.toNat with
        | zero => rfl
        | succ k => rw [decide_eq_true (by rewrite [hz]; exact Nat.succ_ne_zero k)] at h; cases h
      rw [hZ]; rfl
  have hLt10 : evalBinOp .lt vs (.scalar ⟨.i8, false, BitVec.ofNat 128 10⟩) = .ok (.bool (decide (stage.toNat < 10))) := by
    rw [(evalBinOp_cmp_eq .i8 false stage (BitVec.ofNat 128 10)).2.2.1,
        decodeScalar_unsigned_of_lt hsM,
        decodeScalar_unsigned_of_lt (by decide : (BitVec.ofNat 128 10).toNat < intWidthModulus .i8)]
    have h10 : (BitVec.ofNat 128 10).toNat = 10 := rfl
    rw [h10]
    cases h : decide (stage.toNat < 10) with
    | true => rw [decide_eq_true ((int_ofNat_lt_iff stage.toNat 10).mpr (of_decide_eq_true h))]
    | false => rw [decide_eq_false (fun hh => by rw [decide_eq_true ((int_ofNat_lt_iff stage.toNat 10).mp hh)] at h; cases h)]
  have hW4 : writePlace [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .immediate none, .dead, .dead, .dead]
      entryMemory 4 (.int .i8 false) vp =
      .ok ([.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .immediate (some vp), .dead, .dead, .dead], entryMemory) :=
    write_scalar_ok hCp rfl rfl
  have hS2 : evalStep (entryProgForBody Captured.program 0) 0
      { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 2, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .immediate none, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } =
      .step { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 3, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .immediate (some vp), .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
    change (match writePlace _ entryMemory 4 (.int .i8 false) vp with
      | .error k => StepResult.fault k
      | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 0, stmtIdx := 3, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
    rw [hW4]
  have hS3 : evalStep (entryProgForBody Captured.program 0) 0
      { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 3, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .immediate (some vp), .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } =
      .step { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 4, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .immediate (some (.bool (decide (pulled.toNat ≠ 0)))), .immediate none, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
    change (match evalBinOp .ne vp (.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩) with
      | .error k => StepResult.fault k
      | .ok res => match writePlace [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .immediate none, .dead, .dead, .dead] entryMemory 3 .bool res with
        | .error k => StepResult.fault k
        | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 0, stmtIdx := 4, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
    rw [hNe]
    rfl
  cases hC1 : decide (pulled.toNat ≠ 0) with
  | false =>
    refine ⟨stage, hs, Nat.le_refl _, ?_⟩
    unfold Behavior ReachesResult
    rw [initState_entryProgForBody (p := Captured.program) (defId := 0) (body := Captured.body_0) rfl rfl hValid]
    dsimp only [retagDefId, mkState, initLocalsLoop, List.map]
    have hPre : Reaches (entryProgForBody Captured.program 0)
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 0, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .dead, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory }
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 4, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .immediate (some (.bool false)), .immediate none, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
      have hS3f := hC1 ▸ hS3
      exact .tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hS2⟩) ⟨0, rfl, hS3f⟩
    have hW0 : writePlace [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .dead, .dead, .dead]
        entryMemory 0 (.int .i8 false) vs =
        .ok ([.immediate (some vs), .immediate (some vs), .immediate (some vp), .immediate none, .dead, .dead, .dead, .dead], entryMemory) :=
      write_scalar_ok hCs rfl rfl
    have hB5_0 : evalStep (entryProgForBody Captured.program 0) 0
        { frames := [{ defId := 0, blockIdx := 5, stmtIdx := 0, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } =
        .step { frames := [{ defId := 0, blockIdx := 5, stmtIdx := 1, locals := [.immediate (some vs), .immediate (some vs), .immediate (some vp), .immediate none, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
      change (match writePlace _ entryMemory 0 (.int .i8 false) vs with
        | .error k => StepResult.fault k
        | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 5, stmtIdx := 1, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
      rw [hW0]
    have hPost : Reaches (entryProgForBody Captured.program 0)
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 4, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .immediate (some (.bool false)), .immediate none, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory }
        { frames := [{ defId := 0, blockIdx := 6, stmtIdx := 2, locals := [.immediate (some vs), .immediate (some vs), .immediate (some vp), .dead, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } :=
      .tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hB5_0⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩
    exact ⟨_, reaches_trans hPre hPost, 0, rfl, rfl⟩
  | true =>
    have hW6 : writePlace [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate none, .immediate none, .dead]
        entryMemory 6 (.int .i8 false) vs =
        .ok ([.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate none, .immediate (some vs), .dead], entryMemory) :=
      write_scalar_ok hCs rfl rfl
    have hB1_3 : evalStep (entryProgForBody Captured.program 0) 0
        { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 3, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate none, .immediate none, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } =
        .step { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 4, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate none, .immediate (some vs), .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
      change (match writePlace _ entryMemory 6 (.int .i8 false) vs with
        | .error k => StepResult.fault k
        | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 1, stmtIdx := 4, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
      rw [hW6]
    have hB1_4 : evalStep (entryProgForBody Captured.program 0) 0
        { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 4, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate none, .immediate (some vs), .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } =
        .step { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 5, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate (some (.bool (decide (stage.toNat < 10)))), .immediate none, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
      change (match evalBinOp .lt vs (.scalar ⟨.i8, false, BitVec.ofNat 128 10⟩) with
        | .error k => StepResult.fault k
        | .ok res => match writePlace [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate none, .immediate none, .dead] entryMemory 5 .bool res with
          | .error k => StepResult.fault k
          | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 1, stmtIdx := 5, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
      rw [hLt10]
      rfl
    cases hC2 : decide (stage.toNat < 10) with
    | false =>
      refine ⟨stage, hs, Nat.le_refl _, ?_⟩
      unfold Behavior ReachesResult
      rw [initState_entryProgForBody (p := Captured.program) (defId := 0) (body := Captured.body_0) rfl rfl hValid]
      dsimp only [retagDefId, mkState, initLocalsLoop, List.map]
      have hPre : Reaches (entryProgForBody Captured.program 0)
          { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 0, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .dead, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory }
          { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 5, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate (some (.bool false)), .immediate none, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
        have hS3t := hC1 ▸ hS3
        have hB1_4f := hC2 ▸ hB1_4
        exact .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hS2⟩) ⟨0, rfl, hS3t⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hB1_3⟩) ⟨0, rfl, hB1_4f⟩
      have hW0 : writePlace [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate none, .dead, .dead]
          entryMemory 0 (.int .i8 false) vs =
          .ok ([.immediate (some vs), .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate none, .dead, .dead], entryMemory) :=
        write_scalar_ok hCs rfl rfl
      have hB5_0 : evalStep (entryProgForBody Captured.program 0) 0
          { frames := [{ defId := 0, blockIdx := 5, stmtIdx := 0, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate none, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } =
          .step { frames := [{ defId := 0, blockIdx := 5, stmtIdx := 1, locals := [.immediate (some vs), .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate none, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
        change (match writePlace _ entryMemory 0 (.int .i8 false) vs with
          | .error k => StepResult.fault k
          | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 5, stmtIdx := 1, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
        rw [hW0]
      have hPost : Reaches (entryProgForBody Captured.program 0)
          { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 5, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate (some (.bool false)), .immediate none, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory }
          { frames := [{ defId := 0, blockIdx := 6, stmtIdx := 2, locals := [.immediate (some vs), .immediate (some vs), .immediate (some vp), .dead, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } :=
        .tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hB5_0⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩
      exact ⟨_, reaches_trans hPre hPost, 0, rfl, rfl⟩
    | true =>
      have hStageLt10 : stage.toNat < 10 := of_decide_eq_true hC2
      have hSumLt : stage.toNat + 1 < 256 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hStageLt10) (by decide)
      let r : BitVec 128 := BitVec.ofNat 128 (Nat.mod (stage.toNat + 1) (intWidthModulus .i8))
      let vr : Val := .scalar ⟨.i8, false, r⟩
      have hrNat : r.toNat = stage.toNat + 1 := by
        dsimp only [r]
        change Nat.mod (Nat.mod (stage.toNat + 1) (intWidthModulus .i8)) (Nat.pow 2 128) = stage.toNat + 1
        have hM1 : Nat.mod (stage.toNat + 1) (intWidthModulus .i8) = stage.toNat + 1 := Nat.mod_eq_of_lt hSumLt
        rw [hM1]
        exact Nat.mod_eq_of_lt (Nat.lt_trans hSumLt (by decide))
      have hr : truncateBits .i8 r = r := by
        apply truncateBits_of_toNat_lt
        rw [hrNat]
        exact hSumLt
      have hCr : checkVal vr (.int .i8 false) = true := checkVal_int_iff.mpr ⟨r, rfl, hr⟩
      refine ⟨r, hr, (by rw [hrNat]; exact Nat.le_succ _), ?_⟩
      unfold Behavior ReachesResult
      rw [initState_entryProgForBody (p := Captured.program) (defId := 0) (body := Captured.body_0) rfl rfl hValid]
      dsimp only [retagDefId, mkState, initLocalsLoop, List.map]
      have hPre : Reaches (entryProgForBody Captured.program 0)
          { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 0, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .dead, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory }
          { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 5, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate (some (.bool true)), .immediate none, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
        have hS3t := hC1 ▸ hS3
        have hB1_4t := hC2 ▸ hB1_4
        exact .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hS2⟩) ⟨0, rfl, hS3t⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hB1_3⟩) ⟨0, rfl, hB1_4t⟩
      have hAdd : evalBinOp .add vs (.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩) = .ok vr := by
        exact evalBinOp_add_unsigned_eq .i8 hsM (by decide)
      have hW7 : writePlace [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate none, .dead, .immediate none]
          entryMemory 7 (.int .i8 false) vs =
          .ok ([.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate none, .dead, .immediate (some vs)], entryMemory) :=
        write_scalar_ok hCs rfl rfl
      have hW0 : writePlace [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate none, .dead, .immediate none]
          entryMemory 0 (.int .i8 false) vr =
          .ok ([.immediate (some vr), .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate none, .dead, .immediate none], entryMemory) :=
        write_scalar_ok hCr rfl rfl
      have hB2_2 : evalStep (entryProgForBody Captured.program 0) 0
          { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 2, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate none, .dead, .immediate none] }], callerMem := ⟨[]⟩, mem := entryMemory } =
          .step { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 3, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate none, .dead, .immediate (some vs)] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
        change (match writePlace _ entryMemory 7 (.int .i8 false) vs with
          | .error k => StepResult.fault k
          | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 2, stmtIdx := 3, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
        rw [hW7]
      have hB2_3 : evalStep (entryProgForBody Captured.program 0) 0
          { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 3, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate none, .dead, .immediate (some vs)] }], callerMem := ⟨[]⟩, mem := entryMemory } =
          .step { frames := [{ defId := 0, blockIdx := 2, stmtIdx := 4, locals := [.immediate (some vr), .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate none, .dead, .immediate none] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
        change (match (match evalBinOp .add vs (.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩) with
          | .error k => Except.error k
          | .ok res => Except.ok (res, ([LocalSlot.immediate none, LocalSlot.immediate (some vs), LocalSlot.immediate (some vp), LocalSlot.immediate none, LocalSlot.dead, LocalSlot.immediate none, LocalSlot.dead, LocalSlot.immediate none] : List LocalSlot), entryMemory)) with
          | .error k => StepResult.fault k
          | .ok (val, ls1, m1) => match writePlace ls1 m1 0 (.int .i8 false) val with
            | .error k => StepResult.fault k
            | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 2, stmtIdx := 4, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
        rw [hAdd]
        dsimp only
        rw [hW0]
      have hPost : Reaches (entryProgForBody Captured.program 0)
          { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 5, locals := [.immediate none, .immediate (some vs), .immediate (some vp), .immediate none, .dead, .immediate (some (.bool true)), .immediate none, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory }
          { frames := [{ defId := 0, blockIdx := 6, stmtIdx := 2, locals := [.immediate (some vr), .immediate (some vs), .immediate (some vp), .dead, .dead, .dead, .dead, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } :=
        .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hB2_2⟩) ⟨0, rfl, hB2_3⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩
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

module
prelude
public import Expected
import Anneal.AiPcc
import Anneal.MirWp
import Anneal.InitLemmas
import Anneal.NatBitwise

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

private theorem land_one_eq_zero_imp_mod_two {n : Nat}
    (h : Nat.land n 1 = 0) : Nat.mod n 2 = 0 := by
  have hMod : Nat.land n 1 = Nat.mod n 2 :=
    Anneal.NatBitwise.land_two_pow_sub_one_eq_mod n 1
  rw [← hMod, h]

private theorem bitAnd_one_lt_i16 (n : Nat) :
    Nat.land n 1 < intWidthModulus .i16 := by
  rw [Anneal.NatBitwise.land_two_pow_sub_one_eq_mod n 1]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt n (by decide)) (by decide)

private theorem totalCorrectness : Spec.isEvenWeak Captured.program := by
  refine ⟨Captured.body_0, rfl, fun x hx => ?_⟩
  let vx : Val := .scalar ⟨.i16, false, x⟩
  have hCx : checkVal vx (.int .i16 false) = true := checkVal_int_iff.mpr ⟨x, rfl, hx⟩
  have hValid : ValidEntryArgs Captured.body_0 [vx] := by
    unfold ValidEntryArgs
    change checkArgsMatch [vx] [.int .i16 false] = true
    rw [checkArgsMatch_cons_iff]; exact ⟨vx, [], rfl, hCx, rfl⟩
  have hxM : x.toNat < intWidthModulus .i16 := by rw [← hx, toNat_truncateBits .i16 x]; exact Nat.mod_lt _ (by decide)
  let rBits : BitVec 128 := BitVec.ofNat 128 (Nat.land x.toNat 1)
  have hrBitsM : rBits.toNat < intWidthModulus .i16 := by
    dsimp only [rBits]
    change Nat.mod (Nat.land x.toNat 1) (Nat.pow 2 128) < intWidthModulus .i16
    have hM : Nat.mod (Nat.land x.toNat 1) (Nat.pow 2 128) = Nat.land x.toNat 1 :=
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (bitAnd_one_lt_i16 x.toNat) (intWidthModulus_le_pow_128 .i16))
    rw [hM]
    exact bitAnd_one_lt_i16 x.toNat
  have hrBitsTrunc : truncateBits .i16 rBits = rBits := truncateBits_of_toNat_lt hrBitsM
  let vAnd : Val := .scalar ⟨.i16, false, rBits⟩
  have hCand : checkVal vAnd (.int .i16 false) = true := checkVal_int_iff.mpr ⟨rBits, rfl, hrBitsTrunc⟩
  have hAnd : evalBinOp .bitAnd vx (.scalar ⟨.i16, false, BitVec.ofNat 128 1⟩) = .ok vAnd := by
    rw [evalBinOp_bitAnd_eq .i16 false x (BitVec.ofNat 128 1) hxM (by decide)]
    dsimp only [vAnd, rBits]
    rw [show (BitVec.ofNat 128 1).toNat = 1 from rfl, hrBitsTrunc]
  let rBool : Bool := decide (Nat.land x.toNat 1 = 0)
  have hEq : evalBinOp .eq vAnd (.scalar ⟨.i16, false, BitVec.ofNat 128 0⟩) = .ok (.bool rBool) := by
    rw [(evalBinOp_cmp_eq .i16 false rBits (BitVec.ofNat 128 0)).1,
        decodeScalar_unsigned_of_lt hrBitsM,
        decodeScalar_unsigned_of_lt (by decide : (BitVec.ofNat 128 0).toNat < intWidthModulus .i16)]
    have hrNat : rBits.toNat = Nat.land x.toNat 1 := by
      dsimp only [rBits]
      change Nat.mod (Nat.land x.toNat 1) (Nat.pow 2 128) = Nat.land x.toNat 1
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (bitAnd_one_lt_i16 x.toNat) (intWidthModulus_le_pow_128 .i16))
    have h0Nat : (BitVec.ofNat 128 0).toNat = 0 := rfl
    rw [hrNat, h0Nat]
    cases h : decide (Nat.land x.toNat 1 = 0) with
    | true =>
      have hZ : Nat.land x.toNat 1 = 0 := of_decide_eq_true h
      rw [hZ]
      dsimp only [rBool]
      rw [h]
      rfl
    | false =>
      have hNz : Nat.land x.toNat 1 ≠ 0 := fun hh => by rw [decide_eq_true hh] at h; cases h
      have hBeq : (Int.ofNat (Nat.land x.toNat 1) == Int.ofNat 0) = false := by
        cases hc : (Int.ofNat (Nat.land x.toNat 1) == Int.ofNat 0) with
        | false => rfl
        | true =>
          have hEqInt : Int.ofNat (Nat.land x.toNat 1) = Int.ofNat 0 := of_decide_eq_true hc
          exact False.elim (hNz (Int.ofNat.inj hEqInt))
      rw [hBeq]
      dsimp only [rBool]
      rw [h]
      rfl
  refine ⟨rBool, (fun hr => land_one_eq_zero_imp_mod_two (of_decide_eq_true hr)), ?_⟩
  unfold Behavior ReachesResult
  rw [initState_entryProgForBody (p := Captured.program) (defId := 0) (body := Captured.body_0) rfl rfl hValid]
  dsimp only [retagDefId, mkState, initLocalsLoop, List.map]
  have hW3 : writePlace [.immediate none, .immediate (some vx), .immediate none, .immediate none]
      entryMemory 3 (.int .i16 false) vx =
      .ok ([.immediate none, .immediate (some vx), .immediate none, .immediate (some vx)], entryMemory) :=
    write_scalar_ok hCx rfl rfl
  have hW2 : writePlace [.immediate none, .immediate (some vx), .immediate none, .immediate none]
      entryMemory 2 (.int .i16 false) vAnd =
      .ok ([.immediate none, .immediate (some vx), .immediate (some vAnd), .immediate none], entryMemory) :=
    write_scalar_ok hCand rfl rfl
  have hS2 : evalStep (entryProgForBody Captured.program 0) 0
      { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 2, locals := [.immediate none, .immediate (some vx), .immediate none, .immediate none] }], callerMem := ⟨[]⟩, mem := entryMemory } =
      .step { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 3, locals := [.immediate none, .immediate (some vx), .immediate none, .immediate (some vx)] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
    change (match writePlace _ entryMemory 3 (.int .i16 false) vx with
      | .error k => StepResult.fault k
      | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 0, stmtIdx := 3, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
    rw [hW3]
  have hS3 : evalStep (entryProgForBody Captured.program 0) 0
      { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 3, locals := [.immediate none, .immediate (some vx), .immediate none, .immediate (some vx)] }], callerMem := ⟨[]⟩, mem := entryMemory } =
      .step { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 4, locals := [.immediate none, .immediate (some vx), .immediate (some vAnd), .immediate none] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
    change (match (match evalBinOp .bitAnd vx (.scalar ⟨.i16, false, BitVec.ofNat 128 1⟩) with
      | .error k => Except.error k
      | .ok res => Except.ok (res, ([LocalSlot.immediate none, LocalSlot.immediate (some vx), LocalSlot.immediate none, LocalSlot.immediate none] : List LocalSlot), entryMemory)) with
      | .error k => StepResult.fault k
      | .ok (val, ls1, m1) => match writePlace ls1 m1 2 (.int .i16 false) val with
        | .error k => StepResult.fault k
        | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 0, stmtIdx := 4, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
    rw [hAnd]
    dsimp only
    rw [hW2]
  have hS5 : evalStep (entryProgForBody Captured.program 0) 0
      { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 5, locals := [.immediate none, .immediate (some vx), .immediate (some vAnd), .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } =
      .step { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 6, locals := [.immediate (some (.bool rBool)), .immediate (some vx), .immediate none, .dead] }], callerMem := ⟨[]⟩, mem := entryMemory } := by
    change (match evalBinOp .eq vAnd (.scalar ⟨.i16, false, BitVec.ofNat 128 0⟩) with
      | .error k => StepResult.fault k
      | .ok res => match writePlace [.immediate none, .immediate (some vx), .immediate none, .dead] entryMemory 0 .bool res with
        | .error k => StepResult.fault k
        | .ok (ls, m) => StepResult.step ({ frames := [{ defId := 0, blockIdx := 0, stmtIdx := 6, locals := ls }], callerMem := ⟨[]⟩, mem := m } : State)) = _
    rw [hEq]
    rfl
  exact ⟨_, .tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hS2⟩) ⟨0, rfl, hS3⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, hS5⟩) ⟨0, rfl, rfl⟩, 0, rfl, rfl⟩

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

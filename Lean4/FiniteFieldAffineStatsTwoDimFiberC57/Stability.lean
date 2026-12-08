/-
  FiniteFieldAffineStatsTwoDimFiberC57/Stability.lean
  Theorem 1 formalization in zero-dependency Lean 4.31.0:
    - Exact infinite Euler product lower bounds for q = 3, 4, 5,
    - Exact Bilinear Quotient-L^1 Basin inequality across [0, u_max] x [0, v_max],
    - Exact 5-branch Stability verification:
        * F_3^n (d=2 and d>=3) at eta0 = 1079/5000 (adaptive Stepped-SoS + 512 dyadic check),
        * F_4^n (d=2 and d>=3) at eta0 = 2499/10000 (et = 8/9*eta0, q_alpha = 8/3, 40-interval Cantelli),
        * F_5^n (d>=3) at eta0 = 667/2000 (et = 5/8*eta0, q_alpha = 5/2, 40-interval Cantelli
          + explicit pointwise slope condition + adaptive grouped S_3-triad box check).
-/

import FiniteFieldAffineStatsTwoDimFiberC57.Basic

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace C57

/-! ### 1. Exact Euler Product Tail Lower Bounds -/

def prodFactor (q j : Nat) : Q :=
  qNorm (Int.ofNat (q ^ j - 1)) (q ^ j)

def partialEulerProd (q : Nat) : Nat → Q
  | 0 => qOne
  | k + 1 => partialEulerProd q k * prodFactor q (k + 1)

def checkEulerBounds : Bool :=
  let N := 12
  let tail (q : Nat) : Q := qOne - qNorm 1 ((q - 1) * (q ^ N))
  let lb3 := partialEulerProd 3 N * tail 3
  let lb4 := partialEulerProd 4 N * tail 4
  let lb5 := partialEulerProd 5 N * tail 5
  qLt (qNorm 5601 10000) lb3 &&
  qLt (qNorm 6885 10000) lb4 &&
  qLt (qNorm 7603 10000) lb5 &&
  (partialEulerProd 3 2 == qNorm 16 27) &&
  (partialEulerProd 4 2 == qNorm 45 64)

theorem thm_euler_lower_bounds : checkEulerBounds = true := by decide

/-! ### 2. Exact Quotient-Projection L^1 Stability Bilinear Basin Checker -/

/-- Check corner non-positivity of bilinear/convex excess over `[0, u_max] x [0, v_max] x [ptr_lo, ptr_hi]`. -/
def checkBilinearBasin (q : Nat) (uMax vMax ptrLo ptrHi a0 aq : Q) : Bool :=
  let A0 := qOfNat 2 * a0 - qSq a0
  let Aq := qOfNat 2 * aq - qSq aq
  let corner (ptr u v : Q) : Bool :=
    let ex := ptr * (-A0 * u - Aq * v + (A0 + qOfNat 2 * Aq) * u * v + qSq aq * qSq v)
      + ((qOne - ptr) / qOfNat (q - 1)) * u + (qOne - ptr) * v
    qLe ex qZero
  qLe qZero a0 && qLe a0 qOne && qLe qZero aq && qLe aq qOne &&
  qLt qZero uMax && qLt uMax qOne && qLt qZero vMax && qLt vMax qOne &&
  corner ptrLo uMax qZero && corner ptrLo qZero vMax && corner ptrLo uMax vMax &&
  corner ptrHi uMax qZero && corner ptrHi qZero vMax && corner ptrHi uMax vMax &&
  corner qOne uMax qZero && corner qOne qZero vMax && corner qOne uMax vMax

/-- Universal scaled pointwise indicator bound:
    `D^2 * 1_{U=0,Z=0 or U=1,Z=1} <= (D - a0*U - aq*Z)^2 + (2*D*(a0+aq) - (a0+aq)^2)*U*Z`
    proved over `Int` for `0 <= D`, `0 <= a0 <= D`, `0 <= aq <= D`, `U in {0, 1}`, and `0 <= Z`. -/
theorem basin_indicator_quadratic_ineq_int (D a0 aq U Z : Int)
    (hD : 0 ≤ D) (ha0l : 0 ≤ a0) (ha0u : a0 ≤ D) (haql : 0 ≤ aq) (haqu : aq ≤ D)
    (hU : U = 0 ∨ U = 1) (hZ : 0 ≤ Z) :
    D * D * (if U = 0 ∧ Z = 0 then 1 else if U = 1 ∧ Z = 1 then 1 else 0) ≤
      (D - a0 * U - aq * Z) * (D - a0 * U - aq * Z) +
      (2 * D * (a0 + aq) - (a0 + aq) * (a0 + aq)) * U * Z := by
  have _ := hD
  have hsq : ∀ x : Int, 0 ≤ x * x := fun x =>
    match Int.le_total x 0 with
    | Or.inl h => Int.mul_nonneg_of_nonpos_of_nonpos h h
    | Or.inr h => Int.mul_nonneg h h
  rcases hU with hU0 | hU1
  · subst hU0
    by_cases hZ0 : Z = 0
    · subst hZ0; simp
    · simp [hZ0, Int.mul_zero, Int.sub_zero, Int.add_zero]
      exact hsq (D - aq * Z)
  · subst hU1
    by_cases hZ0 : Z = 0
    · subst hZ0; simp; exact hsq (D - a0)
    · by_cases hZ1 : Z = 1
      · subst hZ1
        have hId :
            (D - a0 - aq) * (D - a0 - aq) +
            (2 * D * (a0 + aq) - (a0 + aq) * (a0 + aq)) = D * D := by
          have hs : D - a0 - aq = D - (a0 + aq) := by omega
          rw [hs, Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have ha1 : (a0 + aq) * D = D * (a0 + aq) := Int.mul_comm (a0 + aq) D
          have h2 : 2 * D * (a0 + aq) = 2 * (D * (a0 + aq)) := Int.mul_assoc 2 D (a0 + aq)
          rw [ha1, h2]; omega
        simp
        rw [hId]
        exact Int.le_refl _
      · have hSqNonneg : 0 ≤ (D - a0 - aq * Z) * (D - a0 - aq * Z) := hsq _
        have hCoef : 0 ≤ (2 * D * (a0 + aq) - (a0 + aq) * (a0 + aq)) := by
          have hFact : 2 * D * (a0 + aq) - (a0 + aq) * (a0 + aq) = (a0 + aq) * (2 * D - (a0 + aq)) := by
            rw [Int.mul_sub, Int.mul_comm (a0 + aq) (2 * D)]
          rw [hFact]
          exact Int.mul_nonneg (by omega) (by omega)
        have hTail : 0 ≤ (2 * D * (a0 + aq) - (a0 + aq) * (a0 + aq)) * Z :=
          Int.mul_nonneg hCoef hZ
        simp [hZ1]
        exact Int.add_nonneg hSqNonneg hTail

/-- Exact discrete grouped `S_3`-triad pointwise indicator inequality:
    for `X1, X2, X3 in {0, 1}` and tail `T >= 0` with `1_{T=1} <= T - 2*P`. -/
theorem s3_triad_indicator_ineq_int (X1 X2 X3 T P : Int)
    (h1 : X1 = 0 ∨ X1 = 1) (h2 : X2 = 0 ∨ X2 = 1) (h3 : X3 = 0 ∨ X3 = 1)
    (hT : 0 ≤ T) (hP : (if T = 1 then (1 : Int) else 0) ≤ T - 2 * P) :
    (if X1 + X2 + X3 + T = 1 then (1 : Int) else 0) ≤
      (X1 + X2 + X3 - 2 * (X1 * X2 + X1 * X3 + X2 * X3) + 3 * X1 * X2 * X3) + (T - 2 * P) := by
  have _ := hT
  rcases h1 with h1v | h1v <;> rcases h2 with h2v | h2v <;> rcases h3 with h3v | h3v <;>
    (subst h1v; subst h2v; subst h3v; simp at *; try split at hP <;> split <;> omega)

/-! ### 3. Root / SoS / Adaptive Box Checkers (Fuel-Bounded, Zero `let rec` Issues) -/

def steppedSumSq (R U : Q) : Q :=
  if qLe R qZero || qLe U qZero then qZero
  else
    let k := qFloorNat (rDiv R U)
    let rem := rSub R (rMul (qOfNat k) U)
    rAdd (rMul (qOfNat k) (rSq U)) (rSq rem)

def f3BoxEmpty (fuel : Nat) (shi rm sig : Q) (checkCd : Bool) (MA MB rA rB : Q) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
    let cond := if checkCd then qLt (rMul (rSub qOne shi) MB) rA else qLt MB rA
    if cond then true
    else
      let diff := rSub MB rA
      let Rmax := if qLe diff qZero then qZero else diff
      let Umax := qMin rB (rDiv (rMul rm MB) rA)
      if qLt (rAdd (rSq rB) (steppedSumSq Rmax Umax)) (rMul sig (rSq MA)) then true
      else
        if qLe (rSub rB rA) (rSub MB MA) then
          let MM := rMid MA MB
          f3BoxEmpty f shi rm sig checkCd MA MM rA rB &&
          f3BoxEmpty f shi rm sig checkCd MM MB rA rB
        else
          let rM := rMid rA rB
          f3BoxEmpty f shi rm sig checkCd MA MB rA rM &&
          f3BoxEmpty f shi rm sig checkCd MA MB rM rB

def checkF3StabilityBranch (dMin : Nat) (cLb missCd a0 aq : Q) : Bool :=
  let eta0 := qNorm 1079 5000
  let disc := qNorm 46233 125000
  let rp := qMid qOne disc
  let rm := qDiv (qOne - disc) (qOfNat 2)
  let sig := ((qOne - eta0) * (qOne - eta0) - rm) / (qOne - rm)
  let Mmax := qNorm 22839 10000
  let slo := qNorm 677 5000
  let shi := qNorm 332 625
  let ptrHi := if dMin == 2 then qNorm 16 27 else qNorm 416 729
  let muMin := rp / (qOne - shi)
  let M1 := qNorm 9 5
  let pp := qNorm (Int.ofNat (3 ^ dMin - 1)) (3 * (3 ^ (dMin + 1) - 1))
  let cltd := missCd + (qOne - missCd) * qNorm 3 2 * rm
  let cgt2 := qOne / (qOfNat 9 * sig)
  let vtxOk := qLe (qSq disc) (qOne - qOfNat 4 * eta0) && qLt (qOfNat 2 * rm) rp
  let rootOk :=
    qLt (qOfNat 3 * qSq slo - qOfNat 2 * slo + eta0) qZero &&
    qLt (qOfNat 3 * qSq shi - qOfNat 2 * shi + eta0) qZero &&
    qLt qOne (sig * Mmax)
  let basinOk := checkBilinearBasin 3 (qOne - rp) (slo / (qOne - slo)) cLb ptrHi a0 aq
  let branchOk := qLt cltd cLb && qLt cgt2 cLb
  let boxesOk :=
    f3BoxEmpty 22 shi rm sig true muMin Mmax rp qOne &&
    f3BoxEmpty 22 shi rm sig false M1 Mmax rp qOne
  let cd1End := qLe (qOfNat 2 * pp * sig * M1) (qNorm 1 3) &&
    qLt (M1 / qOfNat 3 - pp * (sig * qSq M1 - qOne)) cLb &&
    qLt (rm * M1 / qOfNat 3) cLb
  vtxOk && rootOk && basinOk && branchOk && boxesOk && cd1End

def cantelli40CheckAux (sig rm cLb muMin step : Q) : Nat → Bool
  | 0 => true
  | i + 1 =>
    if !cantelli40CheckAux sig rm cLb muMin step i then false
    else
      let uA := muMin + qOfNat i * step
      let uB := muMin + qOfNat (i + 1) * step
      let vtx := qOne / (qOfNat 2 * sig)
      let v0 := qMax qZero (qMax (uA - sig * qSq uA) (uB - sig * qSq uB))
      let vmax := if qLe uA vtx && qLe vtx uB then qMax v0 (qOne / (qOfNat 4 * sig)) else v0
      let cant := vmax / (vmax + qSq (uA - qOne))
      let nt := qMin qOne (rm * uB)
      qLt cant cLb && qLt (cLb * cant + (qOne - cLb) * nt) cLb

def checkF4StabilityBranch (dMin : Nat) (cLb a0 aq : Q) : Bool :=
  let eta0 := qNorm 2499 10000
  let et := qNorm 8 9 * eta0
  let disc := qNorm 166933 500000
  let rp := qMid qOne disc
  let rm := qDiv (qOne - disc) (qOfNat 2)
  let sig := ((qOne - eta0) * (qOne - eta0) - rm) / (qOne - rm)
  let Mmax := qNorm 581 200
  let slo := qNorm 317 2000
  let shi := qNorm 1183 2000
  let ptrHi := if dMin == 2 then qNorm 45 64 else qNorm 2835 4096
  let muMin := rp / (qOne - shi)
  let pp := qNorm (Int.ofNat (4 ^ dMin - 1)) (4 * (4 ^ (dMin + 1) - 1))
  let missCd := if dMin == 2 then qNorm 1 16 else qNorm 1 16
  let qa := qNorm 8 3
  let step := (Mmax - muMin) / qOfNat 40
  qLe (qSq disc) (qOne - qOfNat 4 * et) &&
  qLt (qOfNat 2 * rm) rp &&
  qLt qOne (sig * Mmax) &&
  qLt (qa * qSq slo - qOfNat 2 * slo + eta0) qZero &&
  qLt (qa * qSq shi - qOfNat 2 * shi + eta0) qZero &&
  checkBilinearBasin 4 (qOne - rp) (slo / (qOne - slo)) cLb ptrHi a0 aq &&
  qLt (missCd + (qOne - missCd) * qNorm 4 3 * rm) cLb &&
  qLt (qOne / (qOfNat 16 * sig)) cLb &&
  qLt muMin Mmax &&
  cantelli40CheckAux sig rm cLb muMin step 40 &&
  qLe (qOfNat 2 * pp * sig * Mmax) (qNorm 1 4) &&
  qLt (Mmax / qOfNat 4 - pp * (sig * qSq Mmax - qOne)) cLb &&
  qLt (rm * Mmax / qOfNat 4) cLb

def f5TriadBox (fuel : Nat) (rm sig cLb : Q)
    (MA MB r1A r1B r2A r2B r3A r3B : Q) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
    if qLt MB r1A || qLt r1B r2A || qLt MB (rAdd r1A r2A) || qLt r2B r3A || qLt MB (rAdd (rAdd r1A r2A) r3A) then
      true
    else
      let remMax := rMax qZero (rSub (rSub (rSub MB r1A) r2A) r3A)
      let r4Ub := rMin r3B remMax
      let tailMax := steppedSumSq remMax r3B
      if qLt (rAdd (rAdd (rAdd (rSq r1B) (rSq r2B)) (rSq r3B)) tailMax) (rMul sig (rSq MA)) then true
      else
        let s123 := rSnap (rAdd (rAdd (rMul r1A r2A) (rMul r1A r3A)) (rMul r2A r3A))
        let p123 := rSnap (rMul (rMul r1A r2A) r3A)
        let z2Lb := rSnap (rMax qZero (rSub (rSub (rSub (rSub (rMul sig (rSq MA)) (rSq r1B)) (rSq r2B)) (rSq r3B)) (rSq r4Ub)))
        let pp5 := qNorm 31 780
        let pp5s := qNorm 62 780
        let p3Nc3 := qNorm 3 125
        let v1Nc := rSub (rSub (rDiv MB (qOfNat 5)) (rSub (rMul pp5s s123) (rMul p3Nc3 p123))) (rMul pp5 z2Lb)
        let isCol := qLe s123 (rScaleInt (rMul rm MB) 2)
        let leafOk : Bool :=
          if !qLt v1Nc cLb then false
          else if !isCol then true
          else
            let v1Col := rSub (rSub (rDiv MB (qOfNat 5)) (rMul pp5 (rSub (rScaleInt s123 2) (rScaleInt p123 3)))) (rMul pp5 z2Lb)
            if qLt v1Col cLb then true
            else if !qLt qZero z2Lb then false
            else
              let r1c := rMid r1A r1B
              let r2c := rMid r2A r2B
              let r3c := rMid r3A r3B
              let h1 := rDiv (rSub r1B r1A) (qOfNat 2)
              let h2 := rDiv (rSub r2B r2A) (qOfNat 2)
              let h3 := rDiv (rSub r3B r3A) (qOfNat 2)
              let r4Eq3 := qLe (rAdd (rAdd r1B r2B) (rScaleInt r3B 2)) MA
              let c3 := if r4Eq3 then qOfNat 2 else qOne
              let f1Lo := rSnap (rAdd (rSub (rScaleInt r1A 2) (rScaleInt (rAdd r2B r3B) 2)) (rScaleInt (rMul r2A r3A) 3))
              let f1Hi := rSnap (rAdd (rSub (rScaleInt r1B 2) (rScaleInt (rAdd r2A r3A) 2)) (rScaleInt (rMul r2B r3B) 3))
              let f2Lo := rSnap (rAdd (rSub (rScaleInt r2A 2) (rScaleInt (rAdd r1c r3B) 2)) (rScaleInt (rMul r1c r3A) 3))
              let f2Hi := rSnap (rAdd (rSub (rScaleInt r2B 2) (rScaleInt (rAdd r1c r3A) 2)) (rScaleInt (rMul r1c r3B) 3))
              let f3Lo := rSnap (rAdd (rSub (rMul (rScaleInt c3 2) r3A) (rScaleInt (rAdd r1c r2c) 2)) (rScaleInt (rMul r1c r2c) 3))
              let f3Hi := rSnap (rAdd (rSub (rMul (rScaleInt c3 2) r3B) (rScaleInt (rAdd r1c r2c) 2)) (rScaleInt (rMul r1c r2c) 3))
              let gColC := rSnap (rAdd (rSub (rAdd (rAdd (rSq r1c) (rSq r2c)) (rMul c3 (rSq r3c)))
                (rScaleInt (rAdd (rAdd (rMul r1c r2c) (rMul r1c r3c)) (rMul r2c r3c)) 2))
                (rScaleInt (rMul (rMul r1c r2c) r3c) 3))
              let gColUb := rSnap (rAdd (rAdd (rAdd gColC (rMul h1 (rMax (rAbs f1Lo) (rAbs f1Hi))))
                (rMul h2 (rMax (rAbs f2Lo) (rAbs f2Hi))))
                (rMul h3 (rMax (rAbs f3Lo) (rAbs f3Hi))))
              let extraR4 := if r4Eq3 then qZero else rSq r4Ub
              let v2Col := rAdd (rSub (rDiv MB (qOfNat 5)) (rMul (rMul pp5 sig) (rSq MB))) (rMul pp5 (rSnap (rAdd extraR4 gColUb)))
              qLt v2Col cLb
        if leafOk then true
        else
          let dM := rDiv (rSub MB MA) (qOfNat 5)
          let dr1 := rSub r1B r1A
          let dr2 := rSub r2B r2A
          let dr3 := rSub r3B r3A
          if qLe dr1 dM && qLe dr2 dM && qLe dr3 dM then
            let MM := rMid MA MB
            f5TriadBox f rm sig cLb MA MM r1A r1B r2A r2B r3A r3B &&
            f5TriadBox f rm sig cLb MM MB r1A r1B r2A r2B r3A r3B
          else if qLe dr2 dr1 && qLe dr3 dr1 then
            let rM := rMid r1A r1B
            f5TriadBox f rm sig cLb MA MB r1A rM r2A r2B r3A r3B &&
            f5TriadBox f rm sig cLb MA MB rM r1B r2A r2B r3A r3B
          else if qLe dr3 dr2 then
            let rM := rMid r2A r2B
            f5TriadBox f rm sig cLb MA MB r1A r1B r2A rM r3A r3B &&
            f5TriadBox f rm sig cLb MA MB r1A r1B rM r2B r3A r3B
          else
            let rM := rMid r3A r3B
            f5TriadBox f rm sig cLb MA MB r1A r1B r2A r2B r3A rM &&
            f5TriadBox f rm sig cLb MA MB r1A r1B r2A r2B rM r3B

def checkF5StabilityBranch : Bool :=
  let eta0 := qNorm 667 2000
  let et := qNorm 5 8 * eta0
  let cLb := qNorm 7603 10000
  let disc := qNorm 407737 1000000
  let rp := qMid qOne disc
  let rm := qDiv (qOne - disc) (qOfNat 2)
  let sig := ((qOne - eta0) * (qOne - eta0) - rm) / (qOne - rm)
  let Mmax := qNorm 4753 1000
  let slo := qNorm 237 1000
  let shi := qNorm 563 1000
  let muMin := rp / (qOne - shi)
  let pp5 := qNorm 31 780
  let M0 := qNorm 38 10
  let qa := qNorm 5 2
  let missCd := qNorm 1 25
  let step := (Mmax - muMin) / qOfNat 40
  qLe (qSq disc) (qOne - qOfNat 4 * et) &&
  qLt (qOfNat 2 * rm) rp &&
  qLt qOne (sig * Mmax) &&
  qLt (qa * qSq slo - qOfNat 2 * slo + eta0) qZero &&
  qLt (qa * qSq shi - qOfNat 2 * shi + eta0) qZero &&
  checkBilinearBasin 5 (qOne - rp) (slo / (qOne - slo)) cLb (qNorm 11904 15625) (qNorm 17 20) (qNorm 31 40) &&
  qLt (missCd + (qOne - missCd) * qNorm 5 4 * rm) cLb &&
  qLt (qOne / (qOfNat 25 * sig)) cLb &&
  cantelli40CheckAux sig rm cLb muMin step 40 &&
  qLe (qOfNat 2 * pp5 * sig * Mmax) (qNorm 1 5) &&
  qLt (rm * Mmax / qOfNat 5) cLb &&
  qLt (M0 / qOfNat 5 - pp5 * (sig * qSq M0 - qOne)) cLb &&
  f5TriadBox 36 rm sig cLb M0 Mmax rp qOne qZero qOne qZero qOne

theorem thm_f3_d2_stability : checkF3StabilityBranch 2 (qNorm 16 27) (qNorm 2 27) (qNorm 21 40) (qNorm 7 8) = true := by decide
theorem thm_f3_d3_stability : checkF3StabilityBranch 3 (qNorm 5601 10000) (qNorm 1 9) (qNorm 3 5) (qNorm 7 8) = true := by decide
theorem thm_f4_d2_stability : checkF4StabilityBranch 2 (qNorm 45 64) (qNorm 2 5) (qNorm 17 20) = true := by decide
theorem thm_f4_d3_stability : checkF4StabilityBranch 3 (qNorm 6885 10000) (qNorm 2 5) (qNorm 17 20) = true := by decide
theorem thm_f5_d3_stability : checkF5StabilityBranch = true := by decide

end C57

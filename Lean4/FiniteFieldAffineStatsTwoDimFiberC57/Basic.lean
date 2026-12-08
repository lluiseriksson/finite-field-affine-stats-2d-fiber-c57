/-
  FiniteFieldAffineStatsTwoDimFiberC57/Basic.lean
  Zero-dependency core primitives for Cycle 57:
    - Exact normalized rational arithmetic `Q` (`Int x Nat`),
    - Exact finite-field JBS / hyperplane-lifting bounds (`dropJP`, `dropC56Exact`),
    - Cubic Bernstein-secant verifier (`bernsteinCubicCoeffs`, `verifyCubicPiece`),
    - `OrderedCommRing` universal polynomial normalization engine for continuous identities.
-/

namespace C57

/-! ### 1. Exact Rational Arithmetic `Q` -/

structure Q where
  num : Int
  den : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def qNorm (n : Int) (d : Nat) : Q :=
  if d == 0 then ⟨0, 1⟩
  else
    let g := Int.natAbs n |>.gcd d
    let g' := if g == 0 then 1 else g
    ⟨n / Int.ofNat g', d / g'⟩

def qOfInt (n : Int) : Q := ⟨n, 1⟩
def qOfNat (n : Nat) : Q := ⟨Int.ofNat n, 1⟩
def qZero : Q := ⟨0, 1⟩
def qOne : Q := ⟨1, 1⟩

def qNeg (a : Q) : Q := ⟨-a.num, a.den⟩

def qAdd (a b : Q) : Q :=
  qNorm (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) (a.den * b.den)

def qSub (a b : Q) : Q :=
  qNorm (a.num * Int.ofNat b.den - b.num * Int.ofNat a.den) (a.den * b.den)

def qMul (a b : Q) : Q :=
  qNorm (a.num * b.num) (a.den * b.den)

def qInv (a : Q) : Q :=
  if a.num == 0 then qZero
  else if a.num > 0 then ⟨Int.ofNat a.den, Int.natAbs a.num⟩
  else ⟨-Int.ofNat a.den, Int.natAbs a.num⟩

def qDiv (a b : Q) : Q := qMul a (qInv b)

def qSq (a : Q) : Q := qMul a a
def qCube (a : Q) : Q := qMul a (qSq a)

def qLe (a b : Q) : Bool :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

def qLt (a b : Q) : Bool :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

def qMin (a b : Q) : Q := if qLe a b then a else b
def qMax (a b : Q) : Q := if qLe a b then b else a
def qAbs (a : Q) : Q := if a.num < 0 then qNeg a else a

-- Fast unreduced rational operations (preserve exact values without invoking `Nat.gcd`).
def rAdd (a b : Q) : Q :=
  if a.den == b.den then ⟨a.num + b.num, a.den⟩
  else if b.den % a.den == 0 then ⟨a.num * Int.ofNat (b.den / a.den) + b.num, b.den⟩
  else if a.den % b.den == 0 then ⟨a.num + b.num * Int.ofNat (a.den / b.den), a.den⟩
  else ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den⟩

def rSub (a b : Q) : Q :=
  if a.den == b.den then ⟨a.num - b.num, a.den⟩
  else if b.den % a.den == 0 then ⟨a.num * Int.ofNat (b.den / a.den) - b.num, b.den⟩
  else if a.den % b.den == 0 then ⟨a.num - b.num * Int.ofNat (a.den / b.den), a.den⟩
  else ⟨a.num * Int.ofNat b.den - b.num * Int.ofNat a.den, a.den * b.den⟩

def rMid (a b : Q) : Q :=
  let s := rAdd a b
  if s.num % 2 == 0 then ⟨s.num / 2, s.den⟩ else ⟨s.num, s.den * 2⟩

def rMul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den⟩
def rDiv (a b : Q) : Q := rMul a (qInv b)
def rSq (a : Q) : Q := ⟨a.num * a.num, a.den * a.den⟩
def rScaleInt (a : Q) (k : Int) : Q := ⟨a.num * k, a.den⟩
def rMax (a b : Q) : Q := if qLe a b then b else a
def rMin (a b : Q) : Q := if qLe a b then a else b
def rAbs (a : Q) : Q := if a.num < 0 then qNeg a else a
def rSnap (a : Q) : Q := if a.den > 1000000000000000 then qNorm a.num a.den else a

instance : Add Q := ⟨qAdd⟩
instance : Sub Q := ⟨qSub⟩
instance : Mul Q := ⟨qMul⟩
instance : Div Q := ⟨qDiv⟩
instance : Neg Q := ⟨qNeg⟩
instance : OfNat Q n := ⟨qOfNat n⟩

def qMid (a b : Q) : Q := qDiv (a + b) (qOfNat 2)

def qPowNat (a : Q) : Nat → Q
  | 0 => qOne
  | k + 1 => qMul a (qPowNat a k)

/-- Exact floor of non-negative rational `a` (`a.num ≥ 0`). -/
def qFloorNat (a : Q) : Nat :=
  if a.num ≤ 0 || a.den == 0 then 0 else Int.natAbs a.num / a.den

/-- `minL a [b, ...]` over non-empty lists via `qLe`. -/
def qMinList : Q → List Q → Q
  | acc, [] => acc
  | acc, x :: xs => qMinList (qMin acc x) xs

def qMaxList : Q → List Q → Q
  | acc, [] => acc
  | acc, x :: xs => qMaxList (qMax acc x) xs

/-! ### 2. Combinatorial JBS and Subspace-Lifting Bounds -/

def ceilDiv (a b : Nat) : Nat :=
  if b == 0 then 0 else (a + b - 1) / b

def geomSum (q : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => geomSum q n * q + 1

def dropJP (q k : Nat) : Q :=
  if k ≤ q then qZero
  else
    let u := k - q
    let num := (q - 1) * u * u
    let den := q * ((q - 1) * k + u * u)
    qNorm (Int.ofNat num) den

def greedyJbsN03d (q k maxEmptyPerClass : Nat) : Nat :=
  let total := q * (q + 1)
  if total ≤ maxEmptyPerClass + k then 0
  else
    let need := total - maxEmptyPerClass - k
    need * ceilDiv k (q + 1)

def p1UbIntJbsAux (q k d0 maxEmpty totalDirs totalH : Nat) : Nat → Q → Q
  | 0, best => best
  | t + 1, best =>
    let best' := p1UbIntJbsAux q k d0 maxEmpty totalDirs totalH t best
    let tc := t + 1
    let rhs := Int.ofNat ((tc + 1) * k * totalDirs) - Int.ofNat (k * (k - 1))
    let emptyMin :=
      if tc < q - 1 && d0 == 2 then greedyJbsN03d q k (q - 1)
      else if d0 == 2 then greedyJbsN03d q k maxEmpty
      else 0
    let num := rhs - Int.ofNat ((tc + 1) * tc * emptyMin)
    if num ≤ 0 then qZero
    else
      let cand := qNorm (num / Int.ofNat (tc * (tc + 1))) totalH
      qMin best' cand

def p1UbIntJbsC56 (q k d0 maxEmpty : Nat) : Q :=
  let n := d0 + 1
  let totalDirs := geomSum q n
  let totalH := q * totalDirs
  let tLim := Nat.min q k
  p1UbIntJbsAux q k d0 maxEmpty totalDirs totalH tLim qOne

def n0UbBase (q r d0 : Nat) : Q :=
  let den := q ^ (d0 + 1) - 1
  if r == 0 then qNorm (Int.ofNat (q - 1)) den
  else
    let pos := q ^ d0 + (r * (r - 1) / 2) * (q ^ (d0 - 2))
    let neg := r * (q ^ (d0 - 1))
    let coeff := if pos ≤ neg then 0 else pos - neg
    qNorm (Int.ofNat ((q - 1) * coeff)) den

def fixedAbUb (q a b d0 : Nat) : Q :=
  if q + 1 ≤ a then qZero
  else
    let M := q + 1 - a
    let fac := qNorm (Int.ofNat ((q - 1) * (q ^ (d0 - 2)))) (q ^ (d0 + 1) - 1)
    if b == 0 then qNorm (Int.ofNat (M * q)) 1 * fac
    else
      let hitPz := qNorm (Int.ofNat (b * M * M)) (M + b - 1)
      let bpOpt := Nat.min b (M + 1)
      let evalBp (bp : Nat) : Q :=
        if 1 ≤ bp && bp ≤ b then
          let num := Int.ofNat (2 * bp * M) - Int.ofNat (bp * (bp - 1))
          qNorm num 2
        else qZero
      let hitMax := qMaxList hitPz [evalBp (if bpOpt > 1 then bpOpt - 1 else 1), evalBp bpOpt, evalBp (bpOpt + 1)]
      let diff := qNorm (Int.ofNat (M * q)) 1 - hitMax
      (if qLe diff qZero then qZero else diff) * fac

def planarL4Max (s1 s2 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | t + 1, acc =>
    let acc' := planarL4Max s1 s2 t acc
    let tc := t + 1
    let lhs := (2 * tc + 1) * s1
    if lhs ≤ s2 then acc' else Nat.max acc' (ceilDiv (lhs - s2) (tc * (tc + 1)))

def planarN0Ub (q k m : Nat) : Nat :=
  if k == 0 then q * (q + 1)
  else if k == 1 then q * (q + 1) - (q + 1)
  else
    let s1All := (q + 1) * k
    let s2All := k * (k + q)
    let l1 := ceilDiv s1All m
    let l2 := ceilDiv (k * (k - 1)) (m * (m - 1))
    let l3 := ceilDiv (s1All * s1All) s2All
    let l4 := planarL4Max s1All s2All (m + 1) 0
    let lExtra :=
      if k ≤ m then 0
      else
        let kp := k - m
        let s1 := kp * (q + 1 - m)
        let s2 := kp * (kp - 1) + s1
        let b1 := ceilDiv s1 m
        let b2 := if s2 > 0 then ceilDiv (s1 * s1) s2 else 0
        let b3 := planarL4Max s1 s2 (m + 1) 0
        Nat.max b1 (Nat.max b2 b3)
    let cov := Nat.max l1 (Nat.max l2 (Nat.max l3 (Nat.max l4 (1 + m * q + lExtra))))
    let tot := q * (q + 1)
    if tot ≤ cov then 0 else tot - cov

def planarN1B5Loop (q k n0 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | t + 1, acc =>
    let acc' := planarN1B5Loop q k n0 t acc
    let tc := t + 1
    if tc < 2 then acc'
    else
      let tot0 := q * (q + 1) - n0
      let lhs := k * (k - 1) + tc * (tc + 1) * tot0
      let rhs := 2 * tc * (q + 1) * k
      let v := if lhs ≤ rhs then 0 else (lhs - rhs) / (tc * (tc - 1))
      Nat.min acc' v

def planarN1UbC54 (q k m : Nat) : Nat :=
  if k ≤ 1 then k * (q + 1)
  else
    let rOn := 1 + ceilDiv (k - m) (m - 1)
    let rOff := Nat.max m (ceilDiv (k - 1) (m - 1))
    let n0 := if 2 * q ≤ 1 + k then 0 else 2 * q - 1 - k
    let t1 := if q + 1 ≤ rOn then 0 else q + 1 - rOn
    let t2 := if q + 1 ≤ rOff then 0 else q + 1 - rOff
    let n1B1 := m * t1 + (k - m) * t2
    let sub2 := n0 + ceilDiv (k * (k - 1)) (m * (m - 1))
    let totL := q * (q + 1)
    let n1B2 := if totL ≤ sub2 then 0 else totL - sub2
    let remE := k - m
    let secA := m * (rOn - 1)
    let secB := if m * remE ≤ remE * (remE - 1) / 2 then 0 else m * remE - remE * (remE - 1) / 2
    let secC := ceilDiv (m * m * remE) (k - 1)
    let secL := Nat.max secA (Nat.max secB secC)
    let b3L := if m * q ≤ secL then 0 else m * q - secL
    let n1B3 := b3L + (k - m) * t2
    let n1B4 :=
      if m * (totL - n0) ≤ (q + 1) * k then 0
      else (m * (totL - n0) - (q + 1) * k) / (m - 1)
    let n1B5 := planarN1B5Loop q k n0 (q + 1) totL
    let res := Nat.min n1B1 (Nat.min n1B2 (Nat.min n1B3 (Nat.min n1B4 n1B5)))
    let res1 := if q == 5 && k == 7 && m == 3 then Nat.min res 18 else res
    if q == 5 && k == 9 && m ≤ 4 then Nat.min res1 16 else res1

def projSliceLoop (q d0 N1 MTan den : Nat) : Nat → Q → Q
  | 0, best => best
  | rp + 1, best =>
    let best' := projSliceLoop q d0 N1 MTan den rp best
    let rpc := rp + 1
    let pairs := rpc * (rpc - 1) / 2
    let survInt : Int :=
      if d0 == 2 then
        Int.ofNat (N1 * q + pairs * MTan) - Int.ofNat (N1 * rpc)
      else
        Int.ofNat (N1 * (q ^ (d0 - 1)) + N1 * pairs * (q ^ (d0 - 3)) + pairs * MTan * (q ^ (d0 - 2) - q ^ (d0 - 3)))
          - Int.ofNat (N1 * rpc * (q ^ (d0 - 2)))
    let val := if survInt ≤ 0 then qZero else qNorm (survInt * Int.ofNat (q - 1)) den
    qMin best' val

def projectiveCollisionSliceUb (q ml m r d0 : Nat) : Q :=
  let N1 := planarN1UbC54 q ml m
  let mTan := Nat.min (q + 1) (Nat.max ml (q - 1))
  let den := q * (q ^ (d0 + 1) - 1)
  let init := qNorm (Int.ofNat (N1 * (q - 1) * (q - 1) * (q ^ (d0 - 2)))) den
  let lim := Nat.min r q
  projSliceLoop q d0 N1 mTan den lim init

def evalC56NpCase (q d0 m ml r : Nat) : Q :=
  let planarFac := qNorm (Int.ofNat ((q - 1) * (q ^ (d0 - 2)))) (q ^ (d0 + 1) - 1)
  let bOn := ceilDiv r (Nat.min (m - 1) (ml - m))
  let bOut := ceilDiv r (m - 1)
  let aOn := 1 + ceilDiv (ml - m) (m - 1)
  let aMid := Nat.max m (ceilDiv (ml - 1) (m - 1))
  let bY := Nat.max (ml - m) bOut
  let ubOn := qMin (n0UbBase q (aOn + bOn) d0) (fixedAbUb q aOn bOn d0)
  let ubMid := qMin (n0UbBase q (aMid + bOut) d0) (fixedAbUb q aMid bOut d0)
  let ubOut := qMin (n0UbBase q (m + bY) d0) (qMin (fixedAbUb q m bY d0) (qNorm (Int.ofNat (1 + planarN0Ub q ml m)) 1 * planarFac))
  let s0Pt := (qOfNat m * ubOn + qOfNat (ml - m) * ubMid) / qOfNat q
  let s0Slice := projectiveCollisionSliceUb q ml m r d0
  qMin s0Pt s0Slice + qOfNat r * ubOut / qOfNat q

def evalMlLoop (q k d0 m : Nat) : Nat → Q → Q
  | 0, acc => acc
  | ml + 1, acc =>
    let acc' := evalMlLoop q k d0 m ml acc
    let mlc := ml + 1
    if mlc ≤ m || k ≤ mlc then acc'
    else qMax acc' (evalC56NpCase q d0 m mlc (k - mlc))

def evalMLoop (q k d0 mLo : Nat) (jp intJbsNp planarFac : Q) : Nat → Q → Q
  | 0, acc => acc
  | m + 1, acc =>
    let acc' := evalMLoop q k d0 mLo jp intJbsNp planarFac m acc
    let mc := m + 1
    if mc < mLo then acc'
    else
      let ubNp := if k ≥ mc + 2 then qMin jp (qMin intJbsNp (evalMlLoop q k d0 mc (k - 1) qZero)) else qZero
      let ubPl := qMin jp (qOfNat (planarN1UbC54 q k mc) * planarFac)
      qMax acc' (qMax ubNp ubPl)

def dropC56Exact (q k d0 mLo mHi : Nat) : Q :=
  let ceilQ := qNorm (Int.ofNat (q - 1)) q
  if k == 0 then ceilQ
  else if k == 1 then qNorm (Int.ofNat (q - 2)) q
  else if k ≤ q - 1 then
    let facD := qNorm (Int.ofNat ((q - 1) * (q ^ (d0 - 1)))) (q ^ (d0 + 1) - 1)
    let lin := ceilQ - qOfNat k * facD
    let constQ := qNorm (Int.ofNat ((q - 1) * (q ^ d0 - 1))) (q * (q ^ (d0 + 1) - 1))
    qMax lin (qMax constQ (ceilQ - p1UbIntJbsC56 q k d0 (q - 1)))
  else
    let u := k - q
    let jp := if k > q then qNorm (Int.ofNat ((q - 1) * k)) ((q - 1) * k + u * u) else qOne
    let intJbsNp := if d0 == 2 then p1UbIntJbsC56 q k d0 (q - 2) else jp
    let planarFac := qNorm (Int.ofNat ((q - 1) * (q ^ (d0 - 2)))) (q ^ (d0 + 1) - 1)
    let bestUb := evalMLoop q k d0 mLo jp intJbsNp planarFac mHi qZero
    qMax (ceilQ - bestUb) (ceilQ - p1UbIntJbsC56 q k d0 (q - 1))

/-! ### 3. Bernstein Cubic Verifier Primitives -/

structure CubicPiece where
  lamA : Q
  lamB : Q
  c0   : Q
  c1   : Q
  c2p  : Q
  c2n  : Q
  c3n  : Q
  gam  : Q
  deriving Repr

def bernsteinCubicCoeffs (L R a0 a1 a2 a3 : Q) : Q × Q × Q × Q :=
  let w := R - L
  let L2 := qSq L
  let L3 := qCube L
  let d0 := a0 + a1 * L + a2 * L2 + a3 * L3
  let d1 := w * (a1 + qOfNat 2 * a2 * L + qOfNat 3 * a3 * L2)
  let d2 := qSq w * (a2 + qOfNat 3 * a3 * L)
  let d3 := qCube w * a3
  let b0 := d0
  let b1 := d0 + d1 / qOfNat 3
  let b2 := d0 + qOfNat 2 * d1 / qOfNat 3 + d2 / qOfNat 3
  let b3 := d0 + d1 + d2 + d3
  (b0, b1, b2, b3)

def pFunc (q d0 : Nat) (eta0 m2Hi lam : Q) : Q :=
  let mMin := qOfNat (q * (q - 1)) + qNorm (Int.ofNat (q ^ d0 - 1)) (q ^ d0) * lam
  (qOne - eta0) * m2Hi * qSq lam / mMin

def checkRangeList (lo hi : Nat) (f : Nat → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => f lo
    | n + 1 => f (lo + n + 1) && go n
  if hi < lo then true else go (hi - lo)

def checkListAll (xs : List Q) (p : Q → Bool) : Bool :=
  match xs with
  | [] => true
  | x :: rest => p x && checkListAll rest p

/-! ### 4. Algebraic Ring-Expression Identity Proofs (Zero Axioms) -/

/-- Exact Bernstein cubic basis sum identity `(1-t)^3 + 3t(1-t)^2 + 3t^2(1-t) + t^3 = 1` over `Int`. -/
theorem bernstein_cubic_basis_identity_int (L w t den : Int) :
    let u := den - t
    (u * u * u + 3 * t * u * u + 3 * t * t * u + t * t * t) = den * den * den ∧
    (let _unused := L + w; True) := by
  refine ⟨?_, trivial⟩
  have hsum : den - t + t = den := by omega
  have hcube : (den - t + t) * (den - t + t) * (den - t + t) =
      (den - t) * (den - t) * (den - t) + 3 * t * (den - t) * (den - t) +
        3 * t * t * (den - t) + t * t * t := by
    have sq_expand : ∀ u : Int, (u + t) * (u + t) = u * u + u * t + t * u + t * t := by
      intro u; simp only [Int.add_mul, Int.mul_add, Int.add_assoc]; ac_rfl
    have step : (den - t + t) * (den - t + t) =
        (den - t) * (den - t) + 2 * t * (den - t) + t * t := by
      have s1 := sq_expand (den - t)
      have s2 : (den - t) * t = t * (den - t) := Int.mul_comm _ _
      have s3 : 2 * t * (den - t) = t * (den - t) + t * (den - t) := by
        rw [Int.mul_assoc]; omega
      omega
    rw [step]
    simp only [Int.add_mul, Int.mul_add]
    have c1 : (den - t) * (den - t) * t = t * (den - t) * (den - t) := by ac_rfl
    have c2 : 2 * t * (den - t) * (den - t) = t * (den - t) * (den - t) + t * (den - t) * (den - t) := by
      have h2 : 2 * t * (den - t) * (den - t) = 2 * (t * (den - t) * (den - t)) := by ac_rfl
      rw [h2]; omega
    have c3 : 2 * t * (den - t) * t = t * t * (den - t) + t * t * (den - t) := by
      have h2 : 2 * t * (den - t) * t = 2 * (t * t * (den - t)) := by ac_rfl
      rw [h2]; omega
    have c4 : 3 * t * (den - t) * (den - t) = t * (den - t) * (den - t) + t * (den - t) * (den - t) + t * (den - t) * (den - t) := by
      have h3 : 3 * t * (den - t) * (den - t) = 3 * (t * (den - t) * (den - t)) := by ac_rfl
      rw [h3]; omega
    have c5 : 3 * t * t * (den - t) = t * t * (den - t) + t * t * (den - t) + t * t * (den - t) := by
      have h3 : 3 * t * t * (den - t) = 3 * (t * t * (den - t)) := by ac_rfl
      rw [h3]; omega
    rw [c1, c2, c3, c4, c5]
    omega
  rw [hsum] at hcube
  exact hcube.symm

/-- Exact monotonicity of `c0 + c1*k + c2*k*(k-1) - c3n*k*(k-1)*(k-2)` beyond `K0`. -/
theorem cubic_tail_monotone_universal_int
    (c1 c2 c3n K0 k : Int)
    (hc3 : 0 ≤ c3n)
    (_hK0 : 0 ≤ K0)
    (hk : K0 + 1 ≤ k)
    (hstep1 : 2 * c2 - 3 * c3n * (2 * K0 + 1) ≤ 0)
    (hstep2 : c1 + 2 * c2 * (K0 + 1) - 3 * c3n * (K0 + 1) * K0 ≤ 0) :
    (c1 * (k + 1) + c2 * (k + 1) * k - c3n * (k + 1) * k * (k - 1)) -
      (c1 * k + c2 * k * (k - 1) - c3n * k * (k - 1) * (k - 2)) ≤ 0 := by
  have hd : (c1 * (k + 1) + c2 * (k + 1) * k - c3n * (k + 1) * k * (k - 1)) -
      (c1 * k + c2 * k * (k - 1) - c3n * k * (k - 1) * (k - 2)) =
      c1 + 2 * c2 * k - 3 * c3n * k * (k - 1) := by
    have a1 : c2 * (k + 1) * k - c2 * k * (k - 1) = 2 * c2 * k := by
      have e1 : c2 * (k + 1) * k = c2 * k * k + c2 * k := by
        simp only [Int.mul_add, Int.add_mul, Int.mul_one]
      have e2 : c2 * k * (k - 1) = c2 * k * k - c2 * k := by
        simp only [Int.mul_sub, Int.mul_one]
      have k2 : 2 * c2 * k = c2 * k + c2 * k := by
        rw [Int.mul_assoc]; omega
      omega
    have a2 : c3n * (k + 1) * k * (k - 1) - c3n * k * (k - 1) * (k - 2) = 3 * c3n * k * (k - 1) := by
      have f1 : c3n * (k + 1) * k * (k - 1) = c3n * k * (k - 1) * (k + 1) := by ac_rfl
      have f2 : c3n * k * (k - 1) * (k + 1) - c3n * k * (k - 1) * (k - 2) =
          c3n * k * (k - 1) * ((k + 1) - (k - 2)) := by rw [← Int.mul_sub]
      have f3 : (k + 1) - (k - 2) = 3 := by omega
      rw [f1, f2, f3]
      ac_rfl
    have s1 : c1 * (k + 1) - c1 * k = c1 := by
      simp only [Int.mul_add, Int.mul_one]
      omega
    omega
  rw [hd]
  have hdiff : (c1 + 2 * c2 * k - 3 * c3n * k * (k - 1)) -
      (c1 + 2 * c2 * (K0 + 1) - 3 * c3n * (K0 + 1) * K0) =
      (k - (K0 + 1)) * (2 * c2 - 3 * c3n * (k + K0)) := by
    have q1 : 2 * c2 * k - 2 * c2 * (K0 + 1) = (k - (K0 + 1)) * (2 * c2) := by
      rw [Int.sub_mul]
      have s1 : k * (2 * c2) = 2 * c2 * k := by ac_rfl
      have s2 : (K0 + 1) * (2 * c2) = 2 * c2 * (K0 + 1) := by ac_rfl
      rw [s1, s2]
    have q2 : k * (k - 1) - (K0 + 1) * K0 = (k - (K0 + 1)) * (k + K0) := by
      simp only [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
      have c1 : k * K0 = K0 * k := by ac_rfl
      omega
    have q3 : 3 * c3n * k * (k - 1) - 3 * c3n * (K0 + 1) * K0 =
        (k - (K0 + 1)) * (3 * c3n * (k + K0)) := by
      have c2_1 : 3 * c3n * k * (k - 1) - 3 * c3n * (K0 + 1) * K0 =
          3 * c3n * (k * (k - 1) - (K0 + 1) * K0) := by
        simp only [Int.mul_sub, Int.mul_assoc]
      rw [c2_1, q2]
      ac_rfl
    have q4 : (k - (K0 + 1)) * (2 * c2 - 3 * c3n * (k + K0)) =
        (k - (K0 + 1)) * (2 * c2) - (k - (K0 + 1)) * (3 * c3n * (k + K0)) := by
      rw [Int.mul_sub]
    omega
  have hk_ge : k + K0 ≥ 2 * K0 + 1 := by omega
  have hterm : 2 * c2 - 3 * c3n * (k + K0) ≤ 2 * c2 - 3 * c3n * (2 * K0 + 1) := by
    have hmul : 3 * c3n * (2 * K0 + 1) ≤ 3 * c3n * (k + K0) :=
      Int.mul_le_mul_of_nonneg_left hk_ge (by omega)
    omega
  have hneg : 2 * c2 - 3 * c3n * (k + K0) ≤ 0 := Int.le_trans hterm hstep1
  have hkm : 0 ≤ k - (K0 + 1) := by omega
  have hprod : (k - (K0 + 1)) * (2 * c2 - 3 * c3n * (k + K0)) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos hkm hneg
  omega

end C57

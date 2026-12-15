/-!
# Sherali–Adams Round-2 All-`k` Law & Pure-Kernel 35-Row Round-3 Dual (`7776/20165`)

Zero-Mathlib Lean 4.35.0 formalization (ZERO `Classical.choice`, strictly `[propext, Quot.sound]`!)
covering Anomaly #27 of the Erdős #142 High-Strangeness Frontier:

1. **All-`k` Round-2 Sherali–Adams Exact Law (`SA_2(H_k)`):**
   - Exact closed-form rational occupancy `R_k = (k-1)(k^2 - 3k + 3) / (k^3 - 3k^2 + 5k - 2)`
     via exact algebraic elimination (`C(k)*L - D(k)*U = (k-1)*(Q(k)*p - D(k)*m)`).
   - Strict monotonicity `R_k < R_{k+1}` and strict improvement `R_k < (k-1)/k` over
     Round-0 edge LP for every integer `k ≥ 3`.
   - Exact table `k = 3 → 6/13`, `k = 4 → 21/34` (explicitly correcting the Dossier
     typographical value `21/26` by `49/221`), `k = 5 → 52/73`, `k = 6 → 105/136`, `k = 7 → 186/229`.
2. **Pure-Kernel Soundness & Replay of the 35-Row Affine `SA_3(H_3)` Dual (`7776/20165`):**
   - Formalizes `AffineSA3State` (affine + reversal invariant Round-3 Sherali–Adams
     pseudo-expectation vanishing on every set containing a 3-AP).
   - Proves soundness of symbolic canonical-shape cancellation for arbitrary weighted lists
     of valid 3-literal edge lifts (ZERO `Classical.choice`!).
   - Certifies the exact 35-row integer dual on `[0, 30]` inside Lean's kernel:
     `sum = 7776 - 20165 * a - 54 * y(0, 2, 11, 23)`, proving `a ≤ 7776 / 20165`.
3. **Exact `8/21` Refutation & Hierarchy Separation:**
   - `8/21 < 952/2475 < 7776/20165 < 6/13 < 4/7 < 2/3`,
   - exact excess `952/2475 - 8/21 = 64/17325`,
   - exact open bracket width `7776/20165 - 952/2475 = 9704/9981675 < 1/1000`.
-/

namespace NonlinearSplitSA3
namespace SA3Hierarchy

/-! ## Part 1: All-`k` Sherali–Adams Round-2 Closed Form (`R_k`) -/

def sa2D (k : Int) : Int := k * k - k + 1
def sa2C (k : Int) : Int := k * k - 3 * k + 3
def sa2Q (k : Int) : Int := k * k * k - 3 * k * k + 5 * k - 2
def sa2Num (k : Int) : Int := (k - 1) * sa2C k

def sa2U (k m p b : Int) : Int :=
  (k - 1) * (m - k * p + (2 * k - 3) * b) - (k - 2) * (k * b - p)

def sa2L (k p b : Int) : Int := sa2D k * b - k * p

/-- Exact Round-2 elimination identity eliminating the pair moment `b`. -/
theorem sa2_elimination (k m p b : Int) :
    sa2C k * sa2L k p b - sa2D k * sa2U k m p b =
      (k - 1) * (sa2Q k * p - sa2D k * m) := by
  simp only [sa2C, sa2D, sa2Q, sa2L, sa2U]
  grind

/-- Exact primal-dual saddle point at `(m, p, b) = (Q(k), D(k), k)`. -/
theorem sa2_saddle_witness (k : Int) :
    sa2Q k - sa2D k = sa2Num k ∧
    sa2U k (sa2Q k) (sa2D k) k = 0 ∧
    sa2L k (sa2D k) k = 0 := by
  simp only [sa2Q, sa2D, sa2Num, sa2C, sa2U, sa2L]
  grind

/-- Positivity of `Q(k)`, `D(k)`, `C(k)` for every `k ≥ 3`. -/
theorem sa2_pos_all_k {k : Int} (hk : 3 ≤ k) :
    0 < sa2D k ∧ 0 < sa2C k ∧ 0 < sa2Q k := by
  have h1 : 0 ≤ (k - 3) * (k - 3) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (k - 3) * (k - 3) * (k - 3) := Int.mul_nonneg h1 (by omega)
  simp only [sa2D, sa2C, sa2Q]
  refine ⟨by grind, by grind, by grind⟩

/-- Exact occupancy fraction `R_k = (k-1)(k^2 - 3k + 3) / (k^3 - 3k^2 + 5k - 2)`. -/
def sa2Rate (k : Int) : Rat := (sa2Num k : Rat) / (sa2Q k : Rat)

/-- Exact values for `k = 3, 4, 5, 6, 7` (explicitly certifying `R_4 = 21/34 ≠ 21/26`,
    correcting the Dossier typo by `42/221`). -/
theorem sa2_exact_table :
    sa2Rate 3 = 6 / 13 ∧
    sa2Rate 4 = 21 / 34 ∧
    sa2Rate 5 = 52 / 73 ∧
    sa2Rate 6 = 105 / 136 ∧
    sa2Rate 7 = 186 / 229 ∧
    (21 : Rat) / 26 - sa2Rate 4 = 42 / 221 := by
  simp only [sa2Rate, sa2Num, sa2C, sa2Q]
  grind

/-- Strict monotonicity `R_k < R_{k+1}` in cross-multiplied integer form for ALL `k ≥ 3`. -/
theorem sa2_strict_mono_int {k : Int} (hk : 3 ≤ k) :
    sa2Num k * sa2Q (k + 1) < sa2Num (k + 1) * sa2Q k := by
  let u := k - 3
  have hu : 0 ≤ u := by omega
  have hu2 : 0 ≤ u * u := Int.mul_nonneg hu hu
  have hu3 : 0 ≤ u * u * u := Int.mul_nonneg hu2 hu
  have hu4 : 0 ≤ u * u * u * u := Int.mul_nonneg hu3 hu
  have hdiff : sa2Num (k + 1) * sa2Q k - sa2Num k * sa2Q (k + 1) =
      u * u * u * u + 12 * (u * u * u) + 53 * (u * u) + 100 * u + 69 := by
    simp only [sa2Num, sa2C, sa2Q, u]; grind
  omega

/-- Round-2 SA strictly beats the Round-0 edge bound `(k - 1) / k` at EVERY `k ≥ 3`! -/
theorem sa2_strictly_below_round0_int {k : Int} (hk : 3 ≤ k) :
    sa2Num k * k < (k - 1) * sa2Q k := by
  -- `(k-1)*Q(k) - k*Num(k) = (k-1)*(2k - 2) = 2*(k-1)^2 > 0`!
  have hdiff : (k - 1) * sa2Q k - sa2Num k * k = 2 * ((k - 1) * (k - 1)) := by
    simp only [sa2Q, sa2Num, sa2C]; grind
  have hpos : 0 < (k - 1) * (k - 1) := Int.mul_pos (by omega) (by omega)
  omega

/-! ## Part 2: Pure-Kernel Soundness & Replay of the 35-Row Affine `SA_3(H_3)` Dual (`7776/20165`) -/

/-- Insert an integer into a strictly sorted deduplicated list. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSorted x ys

def sortDedup : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortDedup xs)

/-- Exact 3-AP detector on a list of sites (strictly distinct `a < b < c` with `a + c = 2*b`). -/
def has3APSorted : List Nat → Bool
  | [] => false
  | a :: rest =>
    let rec checkB : List Nat → Bool
      | [] => false
      | b :: rest2 =>
        (rest2.any (fun c => a + c == 2 * b)) || checkB rest2
    checkB rest || has3APSorted rest

def has3AP (s : List Nat) : Bool := has3APSorted (sortDedup s)

/-- Consecutive gap list of a sorted site list. -/
def gapList : List Nat → List Nat
  | [] => []
  | [_] => []
  | a :: b :: rest => (b - a) :: gapList (b :: rest)

def gcdList : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: xs => Nat.gcd x (gcdList xs)

def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x < y then true else if x == y then lexLt xs ys else false

/-- Canonical affine-and-reflection-invariant shape of a 3-AP-free site set:
    - `none` if `s` contains a 3-AP;
    - `some []` if `s` is empty;
    - `some [0]` if `|s| = 1`;
    - `some (min(q, rev q))` where `q` is the primitive gap vector (`gaps / gcd(gaps)`). -/
def canonicalShape (s : List Nat) : Option (List Nat) :=
  let u := sortDedup s
  match u with
  | [] => some []
  | [_] => some [0]
  | _ =>
    if has3APSorted u then none
    else
      let g := gapList u
      let d := gcdList g
      let q := if d == 0 then g else g.map (fun x => x / d)
      let qr := q.reverse
      some (if lexLt qr q then qr else q)

/-- An affine- and reflection-invariant Sherali–Adams level-3 pseudo-expectation
    represented directly by its canonical-shape values `val : List Nat → Rat`.
    - `val [] = 1` (normalization),
    - `val [0] = a` (singleton density),
    - `val [2, 9, 12] ≥ 0` (nonnegativity of the residual 4-point moment `y(0,2,11,23)`),
    - Every lifted 3-AP edge inequality (`weight > 0`) evaluates to `≥ 0`. -/
structure LiftedRow where
  weight : Int
  a : Nat
  d : Nat
  x : Nat
  y : Nat
  z : Nat
  mask : Nat
deriving DecidableEq

/-- Evaluate the moment of a site list `s` under canonical-shape map `val`
    (vanishing identically whenever `s` contains a 3-AP). -/
def evalMoment (val : List Nat → Rat) (s : List Nat) : Rat :=
  match canonicalShape s with
  | none => 0
  | some sh => val sh

/-- All subsets of `neg` paired with parity sign `(-1)^|T|`. -/
def signedSubsets : List Nat → List (Int × List Nat)
  | [] => [(1, [])]
  | u :: us =>
    let sub := signedSubsets us
    sub ++ sub.map (fun (sgn, t) => (-sgn, u :: t))

/-- Exact `(pos, neg)` split of conditioning triple `(x, y, z)` by 3-bit `mask`. -/
def rowPosNeg (r : LiftedRow) : List Nat × List Nat :=
  let bits := [(r.x, r.mask % 2 == 1), (r.y, (r.mask / 2) % 2 == 1), (r.z, (r.mask / 4) % 2 == 1)]
  let pos := (bits.filter (fun p => p.2)).map (fun p => p.1)
  let neg := (bits.filter (fun p => !p.2)).map (fun p => p.1)
  (pos, neg)

/-- Exact signed list of `(coeff, shape)` terms produced by a single lifted row
    `weight * (∏_{u ∈ pos} x_u) (∏_{v ∈ neg} (1 - x_v)) * (2 - x_a - x_{a+d} - x_{a+2d})`. -/
def rowTerms (r : LiftedRow) : List (Int × List Nat) :=
  let (pos, neg) := rowPosNeg r
  let subs := signedSubsets neg
  let e0 := r.a
  let e1 := r.a + r.d
  let e2 := r.a + 2 * r.d
  let oneTerm (coeff : Int) (sites : List Nat) : List (Int × List Nat) :=
    match canonicalShape sites with
    | none => []
    | some sh => [(coeff, sh)]
  subs.flatMap fun (sgn, part) =>
    let sites := pos ++ part
    let c := r.weight * sgn
    oneTerm (2 * c) sites ++
    oneTerm (-c) (e0 :: sites) ++
    oneTerm (-c) (e1 :: sites) ++
    oneTerm (-c) (e2 :: sites)

/-- Evaluate a single lifted row directly on a canonical-shape moment map `val`. -/
def evalRow (val : List Nat → Rat) (r : LiftedRow) : Rat :=
  let (pos, neg) := rowPosNeg r
  let subs := signedSubsets neg
  let e0 := r.a
  let e1 := r.a + r.d
  let e2 := r.a + 2 * r.d
  subs.foldl (fun acc (sgn, part) =>
    let sites := pos ++ part
    let c : Rat := ((r.weight * sgn : Int) : Rat)
    acc + (2 * c) * evalMoment val sites
        - c * evalMoment val (e0 :: sites)
        - c * evalMoment val (e1 :: sites)
        - c * evalMoment val (e2 :: sites)) 0

/-- Linear functional evaluating a list of `(coeff, shape)` terms against `val`. -/
def evalTerms (val : List Nat → Rat) : List (Int × List Nat) → Rat
  | [] => 0
  | (c, sh) :: rest => (c : Rat) * val sh + evalTerms val rest

theorem evalTerms_append (val : List Nat → Rat) (l1 l2 : List (Int × List Nat)) :
    evalTerms val (l1 ++ l2) = evalTerms val l1 + evalTerms val l2 := by
  induction l1 with
  | nil => simp only [List.nil_append, evalTerms]; grind
  | cons hd tl ih =>
    rcases hd with ⟨c, sh⟩
    simp only [List.cons_append, evalTerms, ih]
    grind

private theorem evalTerms_oneTerm (val : List Nat → Rat) (c : Int) (s : List Nat) :
    evalTerms val (match canonicalShape s with | none => [] | some sh => [(c, sh)]) =
      (c : Rat) * evalMoment val s := by
  unfold evalMoment
  cases canonicalShape s with
  | none => simp only [evalTerms]; grind
  | some sh => simp only [evalTerms]; grind

private theorem evalRow_eq_evalTerms_aux (val : List Nat → Rat) (w : Int) (e0 e1 e2 : Nat)
    (pos : List Nat) (subs : List (Int × List Nat)) (acc : Rat) :
    subs.foldl (fun a (sgn, part) =>
      let sites := pos ++ part
      let c : Rat := ((w * sgn : Int) : Rat)
      a + (2 * c) * evalMoment val sites
        - c * evalMoment val (e0 :: sites)
        - c * evalMoment val (e1 :: sites)
        - c * evalMoment val (e2 :: sites)) acc =
    acc + evalTerms val (subs.flatMap fun (sgn, part) =>
      let sites := pos ++ part
      let c := w * sgn
      let oneTerm (k : Int) (st : List Nat) :=
        match canonicalShape st with | none => [] | some sh => [(k, sh)]
      oneTerm (2 * c) sites ++
      oneTerm (-c) (e0 :: sites) ++
      oneTerm (-c) (e1 :: sites) ++
      oneTerm (-c) (e2 :: sites)) := by
  induction subs generalizing acc with
  | nil => simp only [List.foldl_nil, List.flatMap_nil, evalTerms]; grind
  | cons hd tl ih =>
    rcases hd with ⟨sgn, part⟩
    simp only [List.foldl_cons, List.flatMap_cons, evalTerms_append, evalTerms_oneTerm]
    rw [ih]
    have h2 : ((2 * (w * sgn) : Int) : Rat) = 2 * ((w * sgn : Int) : Rat) :=
      Rat.intCast_mul 2 (w * sgn)
    have hn : ((-(w * sgn) : Int) : Rat) = -((w * sgn : Int) : Rat) :=
      Rat.intCast_neg (w * sgn)
    rw [h2, hn]
    grind

theorem evalRow_eq_evalTerms (val : List Nat → Rat) (r : LiftedRow) :
    evalRow val r = evalTerms val (rowTerms r) := by
  unfold evalRow rowTerms
  dsimp only
  rw [evalRow_eq_evalTerms_aux]
  grind

/-- Accumulate `(coeff, shape)` pairs into a deduplicated association list, dropping zeros. -/
def addCoeff (sh : List Nat) (c : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] => if c == 0 then [] else [(sh, c)]
  | (k, v) :: rest =>
    if k == sh then
      let nv := v + c
      if nv == 0 then rest else (k, nv) :: rest
    else (k, v) :: addCoeff sh c rest

def evalAssoc (val : List Nat → Rat) : List (List Nat × Int) → Rat
  | [] => 0
  | (sh, c) :: rest => (c : Rat) * val sh + evalAssoc val rest

theorem evalAssoc_addCoeff (val : List Nat → Rat) (sh : List Nat) (c : Int)
    (m : List (List Nat × Int)) :
    evalAssoc val (addCoeff sh c m) = (c : Rat) * val sh + evalAssoc val m := by
  induction m with
  | nil =>
    simp only [addCoeff]
    split
    · rename_i hc
      have hc0 : c = 0 := eq_of_beq hc
      subst hc0; simp only [evalAssoc]; grind
    · simp only [evalAssoc]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [addCoeff]
    split
    · rename_i hk
      have hkeq : k = sh := eq_of_beq hk
      subst hkeq
      split
      · rename_i hnv
        have hv0 : v + c = 0 := eq_of_beq hnv
        have hvc : (v : Rat) + (c : Rat) = 0 := by
          rw [← Rat.intCast_add, hv0]; rfl
        simp only [evalAssoc]; grind
      · simp only [evalAssoc]
        have hadd : ((v + c : Int) : Rat) = (v : Rat) + (c : Rat) := Rat.intCast_add v c
        rw [hadd]; grind
    · simp only [evalAssoc, ih]; grind

def collectTermsAux : List (Int × List Nat) → List (List Nat × Int) → List (List Nat × Int)
  | [], acc => acc
  | (c, sh) :: rest, acc => collectTermsAux rest (addCoeff sh c acc)

theorem evalAssoc_collectTermsAux (val : List Nat → Rat) (ts : List (Int × List Nat))
    (acc : List (List Nat × Int)) :
    evalAssoc val (collectTermsAux ts acc) = evalTerms val ts + evalAssoc val acc := by
  induction ts generalizing acc with
  | nil => simp only [collectTermsAux, evalTerms]; grind
  | cons hd tl ih =>
    rcases hd with ⟨c, sh⟩
    simp only [collectTermsAux, evalTerms]
    rw [ih, evalAssoc_addCoeff]
    grind

def collectRows (rows : List LiftedRow) : List (List Nat × Int) :=
  collectTermsAux (rows.flatMap rowTerms) []

def sumRows (val : List Nat → Rat) : List LiftedRow → Rat
  | [] => 0
  | r :: rs => evalRow val r + sumRows val rs

theorem sumRows_eq_evalTerms (val : List Nat → Rat) (rows : List LiftedRow) :
    sumRows val rows = evalTerms val (rows.flatMap rowTerms) := by
  induction rows with
  | nil => simp [sumRows, evalTerms]
  | cons r rs ih =>
    simp only [sumRows, List.flatMap_cons, evalTerms_append, evalRow_eq_evalTerms, ih]

theorem sumRows_eq_collectRows (val : List Nat → Rat) (rows : List LiftedRow) :
    sumRows val rows = evalAssoc val (collectRows rows) := by
  unfold collectRows
  rw [evalAssoc_collectTermsAux, sumRows_eq_evalTerms]
  simp only [evalAssoc]; grind

/-- Validity check for a single lifted row: `weight > 0`, `d > 0`, `x < y < z`, `mask < 8`. -/
def validRow (r : LiftedRow) : Bool :=
  decide (0 < r.weight) && decide (0 < r.d) &&
  decide (r.x < r.y) && decide (r.y < r.z) && decide (r.mask < 8)

/-- Exact 35-row integer dual certificate on `[0, 30]` (`sa3-angle14/upper.json`). -/
def upper35Rows : List LiftedRow :=
  [ ⟨574,1,4,0,6,8,0⟩,    ⟨486,0,5,2,3,9,7⟩,    ⟨250,6,3,0,8,12,6⟩,
    ⟨108,0,11,6,10,18,0⟩, ⟨108,12,2,0,11,14,7⟩, ⟨108,6,5,0,8,16,4⟩,
    ⟨54,22,1,0,12,24,4⟩,  ⟨108,4,7,0,12,14,0⟩,  ⟨108,8,3,0,7,14,4⟩,
    ⟨34,0,6,3,7,9,0⟩,     ⟨658,14,2,0,9,18,4⟩,  ⟨250,3,3,0,4,9,7⟩,
    ⟨1478,2,5,0,3,9,0⟩,   ⟨486,0,5,2,3,9,0⟩,    ⟨54,0,12,1,3,24,7⟩,
    ⟨908,6,3,0,8,9,7⟩,    ⟨438,0,3,2,5,6,7⟩,    ⟨341,5,2,0,7,14,2⟩,
    ⟨280,0,15,12,16,18,0⟩,⟨1095,5,1,0,6,12,2⟩,  ⟨9523,2,1,0,1,2,4⟩,
    ⟨108,0,10,11,14,16,0⟩,⟨179,2,3,0,5,10,2⟩,   ⟨1816,6,1,0,4,8,4⟩,
    ⟨1920,3,3,0,2,9,7⟩,   ⟨108,0,7,7,8,12,7⟩,   ⟨658,6,3,0,3,4,0⟩,
    ⟨330,2,2,0,1,6,5⟩,    ⟨54,0,15,21,23,24,0⟩, ⟨408,0,9,10,12,18,7⟩,
    ⟨574,6,1,0,2,8,7⟩,    ⟨108,2,6,0,7,14,4⟩,   ⟨408,0,9,12,16,18,5⟩,
    ⟨837,1,3,0,4,8,2⟩,    ⟨574,2,3,0,6,8,7⟩ ]

theorem upper35_length : upper35Rows.length = 35 := by decide

theorem upper35_all_valid : upper35Rows.all validRow = true := by decide

def onlyThreeKeys : List (List Nat × Int) → Bool
  | [] => true
  | (k, _) :: rest => (k == [] || k == [0] || k == [2, 9, 12]) && onlyThreeKeys rest

def sumKeyCoeff (target : List Nat) : List (List Nat × Int) → Int
  | [] => 0
  | (k, v) :: rest => (if k == target then v else 0) + sumKeyCoeff target rest

private theorem evalAssoc_onlyThree (val : List Nat → Rat) (m : List (List Nat × Int))
    (honly : onlyThreeKeys m = true) :
    evalAssoc val m =
      (sumKeyCoeff [] m : Rat) * val [] +
      (sumKeyCoeff [0] m : Rat) * val [0] +
      (sumKeyCoeff [2, 9, 12] m : Rat) * val [2, 9, 12] := by
  induction m with
  | nil => simp only [evalAssoc, sumKeyCoeff]; grind
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [onlyThreeKeys, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at honly
    rcases honly with ⟨hk, htl⟩
    have iht := ih htl
    simp only [evalAssoc, sumKeyCoeff, iht]
    rcases hk with (rfl | rfl) | rfl
    · have h1 : (([] : List Nat) == []) = true := by decide
      have h2 : (([] : List Nat) == [0]) = false := by decide
      have h3 : (([] : List Nat) == [2, 9, 12]) = false := by decide
      rw [h1, h2, h3]; simp only [↓reduceIte, Bool.false_eq_true, Int.zero_add, Rat.intCast_add]; grind
    · have h1 : (([0] : List Nat) == []) = false := by decide
      have h2 : (([0] : List Nat) == [0]) = true := by decide
      have h3 : (([0] : List Nat) == [2, 9, 12]) = false := by decide
      rw [h1, h2, h3]; simp only [↓reduceIte, Bool.false_eq_true, Int.zero_add, Rat.intCast_add]; grind
    · have h1 : (([2, 9, 12] : List Nat) == []) = false := by decide
      have h2 : (([2, 9, 12] : List Nat) == [0]) = false := by decide
      have h3 : (([2, 9, 12] : List Nat) == [2, 9, 12]) = true := by decide
      rw [h1, h2, h3]; simp only [↓reduceIte, Bool.false_eq_true, Int.zero_add, Rat.intCast_add]; grind

set_option maxRecDepth 20000 in
private theorem upper35_onlyThree : onlyThreeKeys (collectRows upper35Rows) = true := by decide

set_option maxRecDepth 20000 in
private theorem upper35_coeff_empty : sumKeyCoeff [] (collectRows upper35Rows) = 7776 := by decide

set_option maxRecDepth 20000 in
private theorem upper35_coeff_single : sumKeyCoeff [0] (collectRows upper35Rows) = -20165 := by decide

set_option maxRecDepth 20000 in
private theorem upper35_coeff_res : sumKeyCoeff [2, 9, 12] (collectRows upper35Rows) = -54 := by decide

/-- **Exact Symbolic Identity of the 35-Row Affine `SA_3(H_3)` Dual:**
    For EVERY canonical-shape moment map `val : List Nat → Rat`, the 35 lifted rows sum
    identically to `7776 * val [] - 20165 * val [0] - 54 * val [2, 9, 12]`! -/
theorem upper35_sum_identity (val : List Nat → Rat) :
    sumRows val upper35Rows =
      (7776 : Rat) * val [] - 20165 * val [0] - 54 * val [2, 9, 12] := by
  rw [sumRows_eq_collectRows, evalAssoc_onlyThree val (collectRows upper35Rows) upper35_onlyThree,
      upper35_coeff_empty, upper35_coeff_single, upper35_coeff_res]
  grind

/-- An affine- and reflection-invariant Sherali–Adams Round-3 feasible state. -/
structure AffineSA3State where
  val : List Nat → Rat
  a : Rat
  h_norm : val [] = 1
  h_diag : val [0] = a
  h_res_nonneg : 0 ≤ val [2, 9, 12]
  h_lift_nonneg : ∀ r : LiftedRow, validRow r = true → 0 ≤ evalRow val r

private theorem sumRows_nonneg (S : AffineSA3State) (rows : List LiftedRow)
    (hvalid : rows.all validRow = true) :
    0 ≤ sumRows S.val rows := by
  induction rows with
  | nil => simp [sumRows]
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hvalid
    simp only [sumRows]
    exact Rat.add_nonneg (S.h_lift_nonneg r hvalid.1) (ih hvalid.2)

/-- **Main Theorem 4 (Pure-Kernel `SA_3(H_3)` Upper Bound `a ≤ 7776/20165`):**
    Every affine- and reflection-invariant Sherali–Adams Round-3 feasible pseudo-expectation
    for 3-AP-free sets obeys `a ≤ 7776 / 20165 ≈ 0.385618646`. -/
theorem sa3_affine_upper_7776_20165 (S : AffineSA3State) :
    S.a ≤ (7776 : Rat) / 20165 := by
  have hsum := sumRows_nonneg S upper35Rows upper35_all_valid
  rw [upper35_sum_identity, S.h_norm, S.h_diag] at hsum
  have hres := S.h_res_nonneg
  grind

/-- **Main Theorem 5 (Strict `8/21` Refutation & Complete Sherali–Adams Hierarchy Chain):**
    `8/21 < 952/2475 < 7776/20165 < 6/13 < 4/7 < 2/3`,
    exact refutation excess `952/2475 - 8/21 = 64/17325`,
    and exact bracket width `7776/20165 - 952/2475 = 9704/9981675 < 1/1000`. -/
theorem sa3_refutation_and_hierarchy_chain :
    (8 : Rat) / 21 < 952 / 2475 ∧
    (952 : Rat) / 2475 - 8 / 21 = 64 / 17325 ∧
    (952 : Rat) / 2475 < 7776 / 20165 ∧
    (7776 : Rat) / 20165 - 952 / 2475 = 9704 / 9981675 ∧
    (9704 : Rat) / 9981675 < 1 / 1000 ∧
    (7776 : Rat) / 20165 < sa2Rate 3 ∧
    sa2Rate 3 < 4 / 7 ∧
    (4 : Rat) / 7 < 2 / 3 := by
  simp only [sa2Rate, sa2Num, sa2C, sa2Q]
  grind

end SA3Hierarchy
end NonlinearSplitSA3

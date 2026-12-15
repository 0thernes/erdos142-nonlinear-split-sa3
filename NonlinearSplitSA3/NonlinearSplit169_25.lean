/-!
# Nonlinear Dyadic Split Potential Breakthrough (`169/25 = 6.76 < 34/5 = 6.80 < 7`)
# & Exact Universal Nonlinear Lower Bound (`487729/72240 ≈ 6.751509`)

Zero-Mathlib Lean 4.35.0 formalization breaking the exact linear-potential optimality
barrier `34/5 = 6.80` (Pillar 11) via a 4-piece rational nonlinear telescoping potential
`phi4` with ZERO new combinatorial axioms:

1. **New World-Record Universal Dyadic Split Charge Bound (`169/25 = 6.76 < 34/5`):**
   Using the continuous 4-piece rational potential `phi4 : Rat → Rat` with knots
   `(0, 0), (1/2, 1), (7/10, 701/500), (4/5, 8/5), (1, 9/5)`:
   for ALL `d, b, c, l : Rat` with `0 ≤ d < 2`, `0 ≤ b ≤ 1`, `0 ≤ c ≤ 1`,
   `(2 - d) * c ≤ b + 2 * d`, `l ≤ 4/5`, `l ≤ b + d`:
   `l ≤ phi4 b - phi4 c + (169 / 25) * (2 * d / (4 - d))`.
2. **Exact Universal Dyadic Telescoping Theorem (`9/5 + (169/25) * Δ`):**
   Preserves the exact `9/5` additive intercept (`phi4 1 = 9/5`) while strictly lowering the
   universal telescoping slope from `7` (Atlas) and `34/5 = 6.80` (sharp linear optimum) to
   `169/25 = 6.76`!
3. **Exact Universal Nonlinear Lower Bound (`487729 / 72240 ≈ 6.751509`):**
   For **EVERY** function `Φ : Rat → Rat` whatsoever (arbitrary nonlinear or discontinuous!),
   the 2-step closed cycle `(0, 43/56, 43/112, 43/56)` + `(129/310, 43/112, 43/56, 4/5)`
   forces `C ≥ 487729 / 72240`, trapping the true nonlinear continuum optimum inside
   `[487729/72240, 169/25] = [6.751508..., 6.760000]` (width `< 0.0085`).
-/

namespace NonlinearSplitSA3
namespace NonlinearSplit

/-! ## Section 1: Exact `Int`-Pair Rationals `Q` for Fast Kernel `decide` -/

/-- Exact rational `n / d` (`d > 0`) for fast structural kernel reduction. -/
structure Q where
  n : Int
  d : Int
  hd : 0 < d
deriving DecidableEq

def Q.of (n : Int) (d : Int) (hd : 0 < d := by decide) : Q := ⟨n, d, hd⟩

def Q.toRat (q : Q) : Rat := (q.n : Rat) / (q.d : Rat)

def Q.neg (a : Q) : Q := ⟨-a.n, a.d, a.hd⟩

def Q.add (a b : Q) : Q :=
  ⟨a.n * b.d + b.n * a.d, a.d * b.d, Int.mul_pos a.hd b.hd⟩

def Q.sub (a b : Q) : Q :=
  ⟨a.n * b.d - b.n * a.d, a.d * b.d, Int.mul_pos a.hd b.hd⟩

def Q.mul (a b : Q) : Q :=
  ⟨a.n * b.n, a.d * b.d, Int.mul_pos a.hd b.hd⟩

def Q.norm (a : Q) : Q := a

def Q.le (a b : Q) : Bool := decide (a.n * b.d ≤ b.n * a.d)
def Q.lt (a b : Q) : Bool := decide (a.n * b.d < b.n * a.d)
def Q.eq (a b : Q) : Bool := decide (a.n * b.d == b.n * a.d)

private theorem int_cast_lt_rat {x y : Int} (h : x < y) : (x : Rat) < (y : Rat) := by
  show Rat.ofInt x < Rat.ofInt y
  simp only [Rat.lt_iff, Rat.ofInt]
  omega

private theorem int_cast_pos_rat {x : Int} (hx : 0 < x) : (0 : Rat) < (x : Rat) :=
  int_cast_lt_rat hx

private theorem int_cast_le_rat {x y : Int} (h : x ≤ y) : (x : Rat) ≤ (y : Rat) := by
  by_cases heq : x = y
  · subst heq; exact Rat.le_refl
  · exact Rat.le_of_lt (int_cast_lt_rat (by omega))

private theorem int_cast_mul_rat (x y : Int) : ((x * y : Int) : Rat) = (x : Rat) * (y : Rat) :=
  Rat.intCast_mul x y

private theorem int_cast_add_rat (x y : Int) : ((x + y : Int) : Rat) = (x : Rat) + (y : Rat) :=
  Rat.intCast_add x y

private theorem int_cast_sub_rat (x y : Int) : ((x - y : Int) : Rat) = (x : Rat) - (y : Rat) :=
  Rat.intCast_sub x y

private theorem int_cast_neg_rat (x : Int) : ((-x : Int) : Rat) = -(x : Rat) :=
  Rat.intCast_neg x

theorem Q.toRat_neg (a : Q) : a.neg.toRat = -a.toRat := by
  simp only [Q.neg, Q.toRat, int_cast_neg_rat]; grind

theorem Q.toRat_add (a b : Q) : (a.add b).toRat = a.toRat + b.toRat := by
  have ha : (0 : Rat) < (a.d : Rat) := int_cast_pos_rat a.hd
  have hb : (0 : Rat) < (b.d : Rat) := int_cast_pos_rat b.hd
  simp only [Q.add, Q.toRat, int_cast_add_rat, int_cast_mul_rat]
  grind

theorem Q.toRat_sub (a b : Q) : (a.sub b).toRat = a.toRat - b.toRat := by
  have ha : (0 : Rat) < (a.d : Rat) := int_cast_pos_rat a.hd
  have hb : (0 : Rat) < (b.d : Rat) := int_cast_pos_rat b.hd
  simp only [Q.sub, Q.toRat, int_cast_sub_rat, int_cast_mul_rat]
  grind

theorem Q.toRat_mul (a b : Q) : (a.mul b).toRat = a.toRat * b.toRat := by
  have ha : (0 : Rat) < (a.d : Rat) := int_cast_pos_rat a.hd
  have hb : (0 : Rat) < (b.d : Rat) := int_cast_pos_rat b.hd
  simp only [Q.mul, Q.toRat, int_cast_mul_rat]
  grind

theorem Q.le_sound {a b : Q} (h : a.le b = true) : a.toRat ≤ b.toRat := by
  have h1 : (a.n : Rat) * (b.d : Rat) ≤ (b.n : Rat) * (a.d : Rat) := by
    rw [← int_cast_mul_rat, ← int_cast_mul_rat]
    exact int_cast_le_rat (of_decide_eq_true h)
  have ha : (0 : Rat) < (a.d : Rat) := int_cast_pos_rat a.hd
  have hb : (0 : Rat) < (b.d : Rat) := int_cast_pos_rat b.hd
  have hab : (0 : Rat) < (a.d : Rat) * (b.d : Rat) := Rat.mul_pos ha hb
  have hinv := Rat.mul_le_mul_of_nonneg_right h1
    (by have := Rat.inv_pos.mpr hab; grind : 0 ≤ ((a.d : Rat) * (b.d : Rat))⁻¹)
  have hL : (a.n : Rat) * (b.d : Rat) * ((a.d : Rat) * (b.d : Rat))⁻¹ = a.toRat := by
    simp only [Q.toRat]; grind
  have hR : (b.n : Rat) * (a.d : Rat) * ((a.d : Rat) * (b.d : Rat))⁻¹ = b.toRat := by
    simp only [Q.toRat]; grind
  rw [hL, hR] at hinv; exact hinv

theorem Q.lt_sound {a b : Q} (h : a.lt b = true) : a.toRat < b.toRat := by
  have h1 : (a.n : Rat) * (b.d : Rat) < (b.n : Rat) * (a.d : Rat) := by
    rw [← int_cast_mul_rat, ← int_cast_mul_rat]
    exact int_cast_lt_rat (of_decide_eq_true h)
  have ha : (0 : Rat) < (a.d : Rat) := int_cast_pos_rat a.hd
  have hb : (0 : Rat) < (b.d : Rat) := int_cast_pos_rat b.hd
  have hab : (0 : Rat) < (a.d : Rat) * (b.d : Rat) := Rat.mul_pos ha hb
  have hinv := Rat.mul_lt_mul_of_pos_right h1 (Rat.inv_pos.mpr hab)
  have hL : (a.n : Rat) * (b.d : Rat) * ((a.d : Rat) * (b.d : Rat))⁻¹ = a.toRat := by
    simp only [Q.toRat]; grind
  have hR : (b.n : Rat) * (a.d : Rat) * ((a.d : Rat) * (b.d : Rat))⁻¹ = b.toRat := by
    simp only [Q.toRat]; grind
  rw [hL, hR] at hinv; exact hinv

theorem Q.eq_sound {a b : Q} (h : a.eq b = true) : a.toRat = b.toRat := by
  have h0 : a.n * b.d = b.n * a.d := eq_of_beq (of_decide_eq_true h)
  have h1 : (a.n : Rat) * (b.d : Rat) = (b.n : Rat) * (a.d : Rat) := by
    rw [← int_cast_mul_rat, ← int_cast_mul_rat, h0]
  have ha : (0 : Rat) < (a.d : Rat) := int_cast_pos_rat a.hd
  have hb : (0 : Rat) < (b.d : Rat) := int_cast_pos_rat b.hd
  simp only [Q.toRat]; grind

theorem Q.toRat_norm (a : Q) : a.norm.toRat = a.toRat := rfl

private theorem Q.of_toRat (n d : Int) (hd : 0 < d) :
    (Q.of n d hd).toRat = (n : Rat) / (d : Rat) := rfl

/-! ## Section 2: The 4-Piece Nonlinear Potential `phi4` -/

/-- Exact 4-piece rational nonlinear telescoping potential `Φ_4 : Rat → Rat`.
    Knots: `(0, 0) → (1/2, 1) → (7/10, 701/500) → (4/5, 8/5) → (1, 9/5)`. -/
def phi4 (b : Rat) : Rat :=
  if b ≤ 1 / 2 then 2 * b
  else if b ≤ 7 / 10 then (201 / 100) * b - 1 / 200
  else if b ≤ 4 / 5 then (99 / 50) * b + 2 / 125
  else b + 4 / 5

theorem phi4_zero : phi4 0 = 0 := by unfold phi4; grind
theorem phi4_half : phi4 (1 / 2) = 1 := by unfold phi4; grind
theorem phi4_seven_tenths : phi4 (7 / 10) = 701 / 500 := by unfold phi4; grind
theorem phi4_four_fifths : phi4 (4 / 5) = 8 / 5 := by unfold phi4; grind
theorem phi4_one : phi4 1 = 9 / 5 := by unfold phi4; grind

theorem phi4_nonneg {b : Rat} (hb0 : 0 ≤ b) : 0 ≤ phi4 b := by
  unfold phi4
  split
  · grind
  · split
    · grind
    · split <;> grind

theorem phi4_le_9_5 {b : Rat} (hb1 : b ≤ 1) : phi4 b ≤ 9 / 5 := by
  unfold phi4
  split
  · grind
  · split
    · grind
    · split <;> grind

private theorem mul_nonneg_rat {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Rat.mul_nonneg ha hb

private theorem le_div_of_mul_le {a b c : Rat} (hb : 0 < b) (h : c * b ≤ a) : c ≤ a / b := by
  have h1 := Rat.mul_le_mul_of_nonneg_right h (by have := Rat.inv_pos.mpr hb; grind : 0 ≤ b⁻¹)
  have hcan : c * b * b⁻¹ = c := by grind
  rw [hcan] at h1; rw [Rat.div_def]; exact h1

/-! ## Section 3: Degree-3 Rational Bernstein Positivity Engine (via `Q`) -/

structure Poly3Q where
  c0 : Q
  c1 : Q
  c2 : Q
  c3 : Q

def Poly3Q.evalRat (p : Poly3Q) (x : Rat) : Rat :=
  p.c0.toRat + x * (p.c1.toRat + x * (p.c2.toRat + x * p.c3.toRat))

def Poly3Q.evalQ (p : Poly3Q) (x : Q) : Q :=
  (p.c0.add (x.mul (p.c1.add (x.mul (p.c2.add (x.mul p.c3)))))).norm

theorem Poly3Q.evalQ_toRat (p : Poly3Q) (x : Q) : (p.evalQ x).toRat = p.evalRat x.toRat := by
  simp only [Poly3Q.evalQ, Poly3Q.evalRat, Q.toRat_norm, Q.toRat_add, Q.toRat_mul]

/-- Exact degree-3 Bernstein certificate on `[lo, hi]` using pure `Int` arithmetic. -/
def bernstein3Ok (p : Poly3Q) (lo hi : Q) : Bool :=
  if hi.lt lo then false
  else if lo.eq hi then Q.le (Q.of 0 1) (p.evalQ lo)
  else
    let h := (hi.sub lo).norm
    let a0 := p.evalQ lo
    let t1 := (p.c1.add (lo.mul (((Q.of 2 1).mul p.c2).add (((Q.of 3 1).mul lo).mul p.c3)))).norm
    let a1 := (h.mul t1).norm
    let t2 := (p.c2.add (((Q.of 3 1).mul lo).mul p.c3)).norm
    let a2 := ((h.mul h).mul t2).norm
    let a3 := (((h.mul h).mul h).mul p.c3).norm
    let q0 := Q.of 0 1
    let q3 := Q.of 3 1
    let q2 := Q.of 2 1
    Q.le q0 a0 &&
    Q.le q0 ((q3.mul a0).add a1) &&
    Q.le q0 (((q3.mul a0).add (q2.mul a1)).add a2) &&
    Q.le q0 (((a0.add a1).add a2).add a3)

theorem bernstein3Ok_sound (p : Poly3Q) (lo hi : Q) (hok : bernstein3Ok p lo hi = true) :
    ∀ d : Rat, lo.toRat ≤ d → d ≤ hi.toRat → 0 ≤ p.evalRat d := by
  intro d hlo hhi
  unfold bernstein3Ok at hok
  split at hok
  · cases hok
  · split at hok
    · rename_i heq
      have hdeq : d = lo.toRat := by have := Q.eq_sound heq; grind
      rw [hdeq, ← p.evalQ_toRat]
      have h0 := Q.le_sound hok
      rw [Q.of_toRat] at h0
      simp only [Rat.intCast_ofNat] at h0; grind
    · rename_i hne_lt hne_eq
      have hlt : lo.toRat < hi.toRat := by
        have hnotlt : ¬(hi.n * lo.d < lo.n * hi.d) := fun h => by
          have : hi.lt lo = true := decide_eq_true h
          rw [this] at hne_lt; exact hne_lt rfl
        have hnoteq : ¬(lo.n * hi.d = hi.n * lo.d) := fun h => by
          have : lo.eq hi = true := decide_eq_true (beq_iff_eq.mpr h)
          rw [this] at hne_eq; exact hne_eq rfl
        exact Q.lt_sound (decide_eq_true (by omega))
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨⟨⟨hB0, hB1⟩, hB2⟩, hB3⟩
      have h0 : 0 ≤ p.evalRat lo.toRat := by
        have h := Q.le_sound hB0
        rw [p.evalQ_toRat, Q.of_toRat] at h; simp only [Rat.intCast_ofNat] at h; grind
      have h1 : 0 ≤ 3 * p.evalRat lo.toRat +
          (hi.toRat - lo.toRat) * (p.c1.toRat + lo.toRat * (2 * p.c2.toRat + 3 * lo.toRat * p.c3.toRat)) := by
        have h := Q.le_sound hB1
        simp only [Q.toRat_add, Q.toRat_mul, Q.toRat_sub, Q.toRat_norm, Poly3Q.evalQ_toRat,
          Q.of_toRat, Rat.intCast_ofNat] at h; grind
      have h2 : 0 ≤ 3 * p.evalRat lo.toRat +
          2 * ((hi.toRat - lo.toRat) * (p.c1.toRat + lo.toRat * (2 * p.c2.toRat + 3 * lo.toRat * p.c3.toRat))) +
          (hi.toRat - lo.toRat) * (hi.toRat - lo.toRat) * (p.c2.toRat + 3 * lo.toRat * p.c3.toRat) := by
        have h := Q.le_sound hB2
        simp only [Q.toRat_add, Q.toRat_mul, Q.toRat_sub, Q.toRat_norm, Poly3Q.evalQ_toRat,
          Q.of_toRat, Rat.intCast_ofNat] at h; grind
      have h3 : 0 ≤ p.evalRat lo.toRat +
          (hi.toRat - lo.toRat) * (p.c1.toRat + lo.toRat * (2 * p.c2.toRat + 3 * lo.toRat * p.c3.toRat)) +
          (hi.toRat - lo.toRat) * (hi.toRat - lo.toRat) * (p.c2.toRat + 3 * lo.toRat * p.c3.toRat) +
          (hi.toRat - lo.toRat) * (hi.toRat - lo.toRat) * (hi.toRat - lo.toRat) * p.c3.toRat := by
        have h := Q.le_sound hB3
        simp only [Q.toRat_add, Q.toRat_mul, Q.toRat_sub, Q.toRat_norm, Poly3Q.evalQ_toRat,
          Q.of_toRat, Rat.intCast_ofNat] at h; grind
      let h := hi.toRat - lo.toRat
      let u := hi.toRat - d
      let v := d - lo.toRat
      have hh : 0 < h := by simp only [h]; grind
      have hu : 0 ≤ u := by simp only [u]; grind
      have hv : 0 ≤ v := by simp only [v]; grind
      have hid : p.evalRat d * (h * h * h) =
          p.evalRat lo.toRat * (u * u * u) +
          (3 * p.evalRat lo.toRat + h * (p.c1.toRat + lo.toRat * (2 * p.c2.toRat + 3 * lo.toRat * p.c3.toRat))) * (u * u * v) +
          (3 * p.evalRat lo.toRat + 2 * (h * (p.c1.toRat + lo.toRat * (2 * p.c2.toRat + 3 * lo.toRat * p.c3.toRat))) +
            h * h * (p.c2.toRat + 3 * lo.toRat * p.c3.toRat)) * (u * v * v) +
          (p.evalRat lo.toRat + h * (p.c1.toRat + lo.toRat * (2 * p.c2.toRat + 3 * lo.toRat * p.c3.toRat)) +
            h * h * (p.c2.toRat + 3 * lo.toRat * p.c3.toRat) + h * h * h * p.c3.toRat) * (v * v * v) := by
        simp only [Poly3Q.evalRat, h, u, v]; grind
      have ht0 : 0 ≤ p.evalRat lo.toRat * (u * u * u) :=
        mul_nonneg_rat h0 (mul_nonneg_rat (mul_nonneg_rat hu hu) hu)
      have ht1 : 0 ≤ (3 * p.evalRat lo.toRat + h * (p.c1.toRat + lo.toRat * (2 * p.c2.toRat + 3 * lo.toRat * p.c3.toRat))) * (u * u * v) :=
        mul_nonneg_rat h1 (mul_nonneg_rat (mul_nonneg_rat hu hu) hv)
      have ht2 : 0 ≤ (3 * p.evalRat lo.toRat + 2 * (h * (p.c1.toRat + lo.toRat * (2 * p.c2.toRat + 3 * lo.toRat * p.c3.toRat))) +
            h * h * (p.c2.toRat + 3 * lo.toRat * p.c3.toRat)) * (u * v * v) :=
        mul_nonneg_rat h2 (mul_nonneg_rat (mul_nonneg_rat hu hv) hv)
      have ht3 : 0 ≤ (p.evalRat lo.toRat + h * (p.c1.toRat + lo.toRat * (2 * p.c2.toRat + 3 * lo.toRat * p.c3.toRat)) +
            h * h * (p.c2.toRat + 3 * lo.toRat * p.c3.toRat) + h * h * h * p.c3.toRat) * (v * v * v) :=
        mul_nonneg_rat h3 (mul_nonneg_rat (mul_nonneg_rat hv hv) hv)
      have hprod : 0 ≤ p.evalRat d * (h * h * h) := by rw [hid]; grind
      have hh3 : 0 < h * h * h := Rat.mul_pos (Rat.mul_pos hh hh) hh
      have hinv : 0 ≤ (h * h * h)⁻¹ := by have := Rat.inv_pos.mpr hh3; grind
      have hfin := mul_nonneg_rat hprod hinv
      have hcan : p.evalRat d * (h * h * h) * (h * h * h)⁻¹ = p.evalRat d := by grind
      rw [hcan] at hfin; exact hfin

/-- Affine interpolation lemma on `[L, U]`. -/
theorem affine_nonneg_of_endpoints {α β L U b : Rat}
    (hLb : L ≤ b) (hbU : b ≤ U)
    (hL : 0 ≤ α * L + β) (hU : 0 ≤ α * U + β) :
    0 ≤ α * b + β := by
  by_cases hLU : L = U
  · have hb : b = L := by grind
    rw [hb]; exact hL
  · have hpos : 0 < U - L := by grind
    have h1 : 0 ≤ U - b := by grind
    have h2 : 0 ≤ b - L := by grind
    have hid : (α * b + β) * (U - L) = (α * L + β) * (U - b) + (α * U + β) * (b - L) := by grind
    have hprod : 0 ≤ (α * b + β) * (U - L) := by
      rw [hid]
      exact Rat.add_nonneg (mul_nonneg_rat hL h1) (mul_nonneg_rat hU h2)
    have hinv : 0 ≤ (U - L)⁻¹ := by have := Rat.inv_pos.mpr hpos; grind
    have hfin := mul_nonneg_rat hprod hinv
    have hcan : (α * b + β) * (U - L) * (U - L)⁻¹ = α * b + β := by grind
    rw [hcan] at hfin; exact hfin

/-! ## Section 4: 64-Mode Certificate Engine over `Q` -/

structure PieceQ where
  lo : Q
  hi : Q
  s  : Q
  k  : Q

def pieceOf (i : Nat) : PieceQ :=
  match i with
  | 0 => ⟨Q.of 0 1,   Q.of 1 2,  Q.of 2 1,     Q.of 0 1⟩
  | 1 => ⟨Q.of 1 2,   Q.of 7 10, Q.of 201 100, Q.of (-1) 200⟩
  | 2 => ⟨Q.of 7 10,  Q.of 4 5,  Q.of 99 50,   Q.of 2 125⟩
  | _ => ⟨Q.of 4 5,   Q.of 1 1,  Q.of 1 1,     Q.of 4 5⟩

theorem phi4_eq_piece {b : Rat} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∃ i : Nat, i < 4 ∧ (pieceOf i).lo.toRat ≤ b ∧ b ≤ (pieceOf i).hi.toRat ∧
      phi4 b = (pieceOf i).s.toRat * b + (pieceOf i).k.toRat := by
  unfold phi4
  by_cases h0 : b ≤ 1 / 2
  · refine ⟨0, by decide, ?_, ?_, ?_⟩ <;> simp only [h0, ↓reduceIte, pieceOf, Q.of, Q.toRat, Rat.intCast_ofNat] <;> grind
  · by_cases h1 : b ≤ 7 / 10
    · refine ⟨1, by decide, ?_, ?_, ?_⟩ <;> simp only [h0, h1, ↓reduceIte, pieceOf, Q.of, Q.toRat, Rat.intCast_ofNat, Rat.intCast_neg] <;> grind
    · by_cases h2 : b ≤ 4 / 5
      · refine ⟨2, by decide, ?_, ?_, ?_⟩ <;> simp only [h0, h1, h2, ↓reduceIte, pieceOf, Q.of, Q.toRat, Rat.intCast_ofNat] <;> grind
      · refine ⟨3, by decide, ?_, ?_, ?_⟩ <;> simp only [h0, h1, h2, ↓reduceIte, pieceOf, Q.of, Q.toRat, Rat.intCast_ofNat] <;> grind

structure LinDQ where
  sd : Q
  cd : Q

def LinDQ.evalRat (l : LinDQ) (d : Rat) : Rat := l.sd.toRat * d + l.cd.toRat
def LinDQ.evalQ (l : LinDQ) (d : Q) : Q := (l.sd.mul d).add l.cd

theorem LinDQ.evalQ_toRat (l : LinDQ) (d : Q) : (l.evalQ d).toRat = l.evalRat d.toRat := by
  simp only [LinDQ.evalQ, LinDQ.evalRat, Q.toRat_add, Q.toRat_mul]

def lowerBounds (pb pc : PieceQ) (mode : Nat) : List LinDQ :=
  let q0 := Q.of 0 1
  let q2 := Q.of 2 1
  let qm1 := Q.of (-1) 1
  let q45 := Q.of 4 5
  match mode with
  | 0 => [⟨q0, pb.lo⟩, ⟨pc.lo.neg.sub q2, q2.mul pc.lo⟩]
  | 1 => [⟨q0, pb.lo⟩, ⟨qm1, q45⟩, ⟨pc.lo.neg.sub q2, q2.mul pc.lo⟩]
  | 2 => [⟨q0, pb.lo⟩, ⟨pc.hi.neg.sub q2, q2.mul pc.hi⟩]
  | _ => [⟨q0, pb.lo⟩, ⟨qm1, q45⟩, ⟨pc.hi.neg.sub q2, q2.mul pc.hi⟩]

def upperBounds (pb pc : PieceQ) (mode : Nat) : List LinDQ :=
  let q0 := Q.of 0 1
  let q2 := Q.of 2 1
  let qm1 := Q.of (-1) 1
  let q45 := Q.of 4 5
  match mode with
  | 0 => [⟨q0, pb.hi⟩, ⟨qm1, q45⟩, ⟨pc.hi.neg.sub q2, q2.mul pc.hi⟩]
  | 1 => [⟨q0, pb.hi⟩, ⟨pc.hi.neg.sub q2, q2.mul pc.hi⟩]
  | 2 => [⟨q0, pb.hi⟩, ⟨qm1, q45⟩]
  | _ => [⟨q0, pb.hi⟩]

def evalModeTarget (pb pc : PieceQ) (mode : Nat) (d b : Rat) : Rat :=
  let C : Rat := 169 / 25
  match mode with
  | 0 => ((pb.s.toRat * b + pb.k.toRat) * (2 - d) - pc.s.toRat * (b + 2 * d) - pc.k.toRat * (2 - d) - (b + d) * (2 - d)) * (4 - d) + 2 * C * d * (2 - d)
  | 1 => ((pb.s.toRat * b + pb.k.toRat) * (2 - d) - pc.s.toRat * (b + 2 * d) - pc.k.toRat * (2 - d) - (4 / 5) * (2 - d)) * (4 - d) + 2 * C * d * (2 - d)
  | 2 => ((pb.s.toRat * b + pb.k.toRat) - (pc.s.toRat * pc.hi.toRat + pc.k.toRat) - (b + d)) * (4 - d) + 2 * C * d
  | _ => ((pb.s.toRat * b + pb.k.toRat) - (pc.s.toRat * pc.hi.toRat + pc.k.toRat) - (4 / 5)) * (4 - d) + 2 * C * d

def modeEndpointPoly (pb pc : PieceQ) (mode : Nat) (lin : LinDQ) : Poly3Q :=
  let C := Q.of 169 25
  let q0 := Q.of 0 1; let q1 := Q.of 1 1; let q2 := Q.of 2 1
  let q4 := Q.of 4 1; let q45 := Q.of 4 5
  let s := lin.sd; let c := lin.cd
  match mode with
  | 0 =>
    let u0 := ((pb.s.mul c).add pb.k).sub (pc.k.add c)
    let q0p := ((q2.mul u0).sub (pc.s.mul c)).norm
    let u1 := ((pb.s.mul s).sub s).sub q1
    let q1p := (((q2.mul u1).sub u0).sub (pc.s.mul (s.add q2))).norm
    let q2p := u1.neg.norm
    ⟨(q4.mul q0p).norm,
     (((q4.mul q1p).sub q0p).add (q4.mul C)).norm,
     (((q4.mul q2p).sub q1p).sub (q2.mul C)).norm,
     q2p.neg.norm⟩
  | 1 =>
    let u0 := ((pb.s.mul c).add pb.k).sub (pc.k.add q45)
    let q0p := ((q2.mul u0).sub (pc.s.mul c)).norm
    let u1 := pb.s.mul s
    let q1p := (((q2.mul u1).sub u0).sub (pc.s.mul (s.add q2))).norm
    let q2p := u1.neg.norm
    ⟨(q4.mul q0p).norm,
     (((q4.mul q1p).sub q0p).add (q4.mul C)).norm,
     (((q4.mul q2p).sub q1p).sub (q2.mul C)).norm,
     q2p.neg.norm⟩
  | 2 =>
    let q0p := ((((pb.s.mul c).add pb.k).sub ((pc.s.mul pc.hi).add pc.k)).sub c).norm
    let q1p := (((pb.s.mul s).sub s).sub q1).norm
    ⟨(q4.mul q0p).norm,
     (((q4.mul q1p).sub q0p).add (q2.mul C)).norm,
     q1p.neg.norm, q0⟩
  | _ =>
    let q0p := ((((pb.s.mul c).add pb.k).sub ((pc.s.mul pc.hi).add pc.k)).sub q45).norm
    let q1p := (pb.s.mul s).norm
    ⟨(q4.mul q0p).norm,
     (((q4.mul q1p).sub q0p).add (q2.mul C)).norm,
     q1p.neg.norm, q0⟩

private theorem modeEndpointPoly_eval (pb pc : PieceQ) (mode : Nat) (lin : LinDQ) (d : Rat) :
    (modeEndpointPoly pb pc mode lin).evalRat d = evalModeTarget pb pc mode d (lin.evalRat d) := by
  match mode with
  | 0 =>
    simp only [modeEndpointPoly, evalModeTarget, Poly3Q.evalRat, LinDQ.evalRat,
      Q.toRat_norm, Q.toRat_add, Q.toRat_sub, Q.toRat_mul, Q.toRat_neg, Q.of_toRat, Rat.intCast_ofNat]
    grind
  | 1 =>
    simp only [modeEndpointPoly, evalModeTarget, Poly3Q.evalRat, LinDQ.evalRat,
      Q.toRat_norm, Q.toRat_add, Q.toRat_sub, Q.toRat_mul, Q.toRat_neg, Q.of_toRat, Rat.intCast_ofNat]
    grind
  | 2 =>
    simp only [modeEndpointPoly, evalModeTarget, Poly3Q.evalRat, LinDQ.evalRat,
      Q.toRat_norm, Q.toRat_add, Q.toRat_sub, Q.toRat_mul, Q.toRat_neg, Q.of_toRat, Rat.intCast_ofNat]
    grind
  | m + 3 =>
    simp only [modeEndpointPoly, evalModeTarget, Poly3Q.evalRat, LinDQ.evalRat,
      Q.toRat_norm, Q.toRat_add, Q.toRat_sub, Q.toRat_mul, Q.toRat_neg, Q.of_toRat, Rat.intCast_ofNat]
    grind

private theorem evalModeTarget_affine (pb pc : PieceQ) (mode : Nat) (d L U b : Rat)
    (hLb : L ≤ b) (hbU : b ≤ U)
    (hL : 0 ≤ evalModeTarget pb pc mode d L) (hU : 0 ≤ evalModeTarget pb pc mode d U) :
    0 ≤ evalModeTarget pb pc mode d b := by
  match mode with
  | 0 =>
    let α := (pb.s.toRat * (2 - d) - pc.s.toRat - (2 - d)) * (4 - d)
    let β := ((pb.k.toRat - pc.k.toRat - d) * (2 - d) - pc.s.toRat * (2 * d)) * (4 - d) + 2 * (169 / 25 : Rat) * d * (2 - d)
    have hE : ∀ x, evalModeTarget pb pc 0 d x = α * x + β := fun x => by
      simp only [evalModeTarget, α, β]; grind
    rw [hE] at hL hU ⊢; exact affine_nonneg_of_endpoints hLb hbU hL hU
  | 1 =>
    let α := (pb.s.toRat * (2 - d) - pc.s.toRat) * (4 - d)
    let β := ((pb.k.toRat - pc.k.toRat - 4 / 5) * (2 - d) - pc.s.toRat * (2 * d)) * (4 - d) + 2 * (169 / 25 : Rat) * d * (2 - d)
    have hE : ∀ x, evalModeTarget pb pc 1 d x = α * x + β := fun x => by
      simp only [evalModeTarget, α, β]; grind
    rw [hE] at hL hU ⊢; exact affine_nonneg_of_endpoints hLb hbU hL hU
  | 2 =>
    let α := (pb.s.toRat - 1) * (4 - d)
    let β := (pb.k.toRat - (pc.s.toRat * pc.hi.toRat + pc.k.toRat) - d) * (4 - d) + 2 * (169 / 25 : Rat) * d
    have hE : ∀ x, evalModeTarget pb pc 2 d x = α * x + β := fun x => by
      simp only [evalModeTarget, α, β]; grind
    rw [hE] at hL hU ⊢; exact affine_nonneg_of_endpoints hLb hbU hL hU
  | m + 3 =>
    let α := pb.s.toRat * (4 - d)
    let β := (pb.k.toRat - (pc.s.toRat * pc.hi.toRat + pc.k.toRat) - 4 / 5) * (4 - d) + 2 * (169 / 25 : Rat) * d
    have hE : ∀ x, evalModeTarget pb pc (m + 3) d x = α * x + β := fun x => by
      simp only [evalModeTarget, α, β]; grind
    rw [hE] at hL hU ⊢; exact affine_nonneg_of_endpoints hLb hbU hL hU

structure SegCert where
  a0   : Q
  a1   : Q
  lIdx : Nat
  uIdx : Nat

structure ModeCert where
  pbIdx : Nat
  pcIdx : Nat
  mode  : Nat
  dLo   : Q
  dHi   : Q
  segs  : List SegCert

def linLeOn (l1 l2 : LinDQ) (a0 a1 : Q) : Bool :=
  Q.le (l1.evalQ a0) (l2.evalQ a0) && Q.le (l1.evalQ a1) (l2.evalQ a1)

private theorem linLeOn_sound (l1 l2 : LinDQ) (a0 a1 : Q) (h : linLeOn l1 l2 a0 a1 = true) :
    ∀ d : Rat, a0.toRat ≤ d → d ≤ a1.toRat → l1.evalRat d ≤ l2.evalRat d := by
  intro d hd0 hd1
  unfold linLeOn at h
  simp only [Bool.and_eq_true] at h
  have h0 := Q.le_sound h.1
  have h1 := Q.le_sound h.2
  rw [LinDQ.evalQ_toRat, LinDQ.evalQ_toRat] at h0 h1
  have hA := affine_nonneg_of_endpoints (α := l2.sd.toRat - l1.sd.toRat) (β := l2.cd.toRat - l1.cd.toRat)
    hd0 hd1 (by simp only [LinDQ.evalRat] at h0; grind) (by simp only [LinDQ.evalRat] at h1; grind)
  simp only [LinDQ.evalRat]; grind

def certifiesLeftEmpty (Ls Us : List LinDQ) (dLo : Q) : Bool :=
  Q.le dLo (Q.of 0 1) ||
  Ls.any fun l => Us.any fun u =>
    Q.lt (u.evalQ (Q.of 0 1)) (l.evalQ (Q.of 0 1)) && Q.le (u.evalQ dLo) (l.evalQ dLo)

def certifiesRightEmpty (Ls Us : List LinDQ) (dHi : Q) : Bool :=
  Q.le (Q.of 2 1) dHi ||
  Ls.any fun l => Us.any fun u =>
    Q.le (u.evalQ dHi) (l.evalQ dHi) && Q.lt (u.evalQ (Q.of 2 1)) (l.evalQ (Q.of 2 1))

def certifiesAllEmpty (Ls Us : List LinDQ) : Bool :=
  Ls.any fun l => Us.any fun u =>
    Q.lt (u.evalQ (Q.of 0 1)) (l.evalQ (Q.of 0 1)) && Q.lt (u.evalQ (Q.of 2 1)) (l.evalQ (Q.of 2 1))

def checkSeg (pb pc : PieceQ) (mode : Nat) (Ls Us : List LinDQ) (s : SegCert) : Bool :=
  match Ls[s.lIdx]?, Us[s.uIdx]? with
  | some lAct, some uAct =>
    Q.le s.a0 s.a1 &&
    Ls.all (fun l => linLeOn l lAct s.a0 s.a1) &&
    Us.all (fun u => linLeOn uAct u s.a0 s.a1) &&
    bernstein3Ok (modeEndpointPoly pb pc mode lAct) s.a0 s.a1 &&
    bernstein3Ok (modeEndpointPoly pb pc mode uAct) s.a0 s.a1
  | _, _ => false

def checkSegsCover (pb pc : PieceQ) (mode : Nat) (Ls Us : List LinDQ)
    (cur target : Q) : List SegCert → Bool
  | [] => Q.eq cur target
  | s :: rest =>
    Q.eq s.a0 cur && checkSeg pb pc mode Ls Us s && checkSegsCover pb pc mode Ls Us s.a1 target rest

def checkModeCert (mc : ModeCert) : Bool :=
  let pb := pieceOf mc.pbIdx
  let pc := pieceOf mc.pcIdx
  let Ls := lowerBounds pb pc mc.mode
  let Us := upperBounds pb pc mc.mode
  if mc.segs.isEmpty then
    if Q.eq mc.dLo mc.dHi then
      certifiesLeftEmpty Ls Us mc.dLo &&
      certifiesRightEmpty Ls Us mc.dHi &&
      Ls.any (fun l => Us.any (fun u =>
        Q.eq (l.evalQ mc.dLo) (u.evalQ mc.dLo) &&
        Q.le (Q.of 0 1) ((modeEndpointPoly pb pc mc.mode l).evalQ mc.dLo)))
    else
      certifiesAllEmpty Ls Us ||
      (mc.dHi.lt mc.dLo && certifiesLeftEmpty Ls Us mc.dLo && certifiesRightEmpty Ls Us mc.dHi)
  else
    certifiesLeftEmpty Ls Us mc.dLo &&
    certifiesRightEmpty Ls Us mc.dHi &&
    checkSegsCover pb pc mc.mode Ls Us mc.dLo mc.dHi mc.segs

/-- Complete 64-mode certificate (`141` segments, all depth-0 degree-3 Bernstein positive!). -/
def allModesCert : List ModeCert :=
[
  ⟨0, 0, 0, Q.of 0 1, Q.of 2 5, [⟨Q.of 0 1, Q.of 2 15, 0, 0⟩, ⟨Q.of 2 15, Q.of 1 5, 0, 0⟩, ⟨Q.of 1 5, Q.of 3 10, 0, 2⟩, ⟨Q.of 3 10, Q.of 2 5, 0, 2⟩]⟩,
  ⟨0, 0, 1, Q.of 3 10, Q.of 2 15, []⟩,
  ⟨0, 0, 2, Q.of 1 5, Q.of 4 5, [⟨Q.of 1 5, Q.of 3 10, 1, 0⟩, ⟨Q.of 3 10, Q.of 2 5, 1, 1⟩, ⟨Q.of 2 5, Q.of 4 5, 0, 1⟩]⟩,
  ⟨0, 0, 3, Q.of 3 10, Q.of 2 1, [⟨Q.of 3 10, Q.of 2 5, 1, 0⟩, ⟨Q.of 2 5, Q.of 4 5, 1, 0⟩, ⟨Q.of 4 5, Q.of 2 1, 0, 0⟩]⟩,
  ⟨0, 1, 0, Q.of 1 5, Q.of 14 27, [⟨Q.of 1 5, Q.of 3 10, 1, 0⟩, ⟨Q.of 3 10, Q.of 1 3, 1, 1⟩, ⟨Q.of 1 3, Q.of 6 17, 1, 1⟩, ⟨Q.of 6 17, Q.of 2 5, 1, 2⟩, ⟨Q.of 2 5, Q.of 14 27, 0, 2⟩]⟩,
  ⟨0, 1, 1, Q.of 3 10, Q.of 6 17, [⟨Q.of 3 10, Q.of 1 3, 1, 0⟩, ⟨Q.of 1 3, Q.of 6 17, 1, 1⟩]⟩,
  ⟨0, 1, 2, Q.of 6 17, Q.of 4 5, [⟨Q.of 6 17, Q.of 14 27, 1, 1⟩, ⟨Q.of 14 27, Q.of 4 5, 0, 1⟩]⟩,
  ⟨0, 1, 3, Q.of 1 3, Q.of 2 1, [⟨Q.of 1 3, Q.of 6 17, 2, 0⟩, ⟨Q.of 6 17, Q.of 14 27, 1, 0⟩, ⟨Q.of 14 27, Q.of 4 5, 1, 0⟩, ⟨Q.of 4 5, Q.of 2 1, 0, 0⟩]⟩,
  ⟨0, 2, 0, Q.of 6 17, Q.of 4 7, [⟨Q.of 6 17, Q.of 11 28, 1, 1⟩, ⟨Q.of 11 28, Q.of 4 9, 1, 1⟩, ⟨Q.of 4 9, Q.of 14 27, 1, 2⟩, ⟨Q.of 14 27, Q.of 4 7, 0, 2⟩]⟩,
  ⟨0, 2, 1, Q.of 1 3, Q.of 4 9, [⟨Q.of 1 3, Q.of 6 17, 2, 0⟩, ⟨Q.of 6 17, Q.of 11 28, 1, 0⟩, ⟨Q.of 11 28, Q.of 4 9, 1, 1⟩]⟩,
  ⟨0, 2, 2, Q.of 4 9, Q.of 4 5, [⟨Q.of 4 9, Q.of 4 7, 1, 1⟩, ⟨Q.of 4 7, Q.of 4 5, 0, 1⟩]⟩,
  ⟨0, 2, 3, Q.of 11 28, Q.of 2 1, [⟨Q.of 11 28, Q.of 4 9, 2, 0⟩, ⟨Q.of 4 9, Q.of 4 7, 1, 0⟩, ⟨Q.of 4 7, Q.of 4 5, 1, 0⟩, ⟨Q.of 4 5, Q.of 2 1, 0, 0⟩]⟩,
  ⟨0, 3, 0, Q.of 4 9, Q.of 2 3, [⟨Q.of 4 9, Q.of 1 2, 1, 1⟩, ⟨Q.of 1 2, Q.of 4 7, 1, 1⟩, ⟨Q.of 4 7, Q.of 3 5, 0, 1⟩, ⟨Q.of 3 5, Q.of 2 3, 0, 2⟩]⟩,
  ⟨0, 3, 1, Q.of 11 28, Q.of 3 5, [⟨Q.of 11 28, Q.of 4 9, 2, 0⟩, ⟨Q.of 4 9, Q.of 1 2, 1, 0⟩, ⟨Q.of 1 2, Q.of 4 7, 1, 1⟩, ⟨Q.of 4 7, Q.of 3 5, 1, 1⟩]⟩,
  ⟨0, 3, 2, Q.of 3 5, Q.of 4 5, [⟨Q.of 3 5, Q.of 2 3, 1, 1⟩, ⟨Q.of 2 3, Q.of 4 5, 0, 1⟩]⟩,
  ⟨0, 3, 3, Q.of 1 2, Q.of 2 1, [⟨Q.of 1 2, Q.of 3 5, 2, 0⟩, ⟨Q.of 3 5, Q.of 2 3, 1, 0⟩, ⟨Q.of 2 3, Q.of 4 5, 1, 0⟩, ⟨Q.of 4 5, Q.of 2 1, 0, 0⟩]⟩,
  ⟨1, 0, 0, Q.of 0 1, Q.of 1 5, [⟨Q.of 0 1, Q.of 1 10, 0, 0⟩, ⟨Q.of 1 10, Q.of 3 25, 0, 1⟩, ⟨Q.of 3 25, Q.of 2 15, 0, 1⟩, ⟨Q.of 2 15, Q.of 1 5, 0, 2⟩]⟩,
  ⟨1, 0, 1, Q.of 1 10, Q.of 2 15, [⟨Q.of 1 10, Q.of 3 25, 1, 0⟩, ⟨Q.of 3 25, Q.of 2 15, 1, 1⟩]⟩,
  ⟨1, 0, 2, Q.of 2 15, Q.of 3 10, [⟨Q.of 2 15, Q.of 1 5, 1, 1⟩, ⟨Q.of 1 5, Q.of 3 10, 0, 1⟩]⟩,
  ⟨1, 0, 3, Q.of 3 25, Q.of 2 1, [⟨Q.of 3 25, Q.of 2 15, 2, 0⟩, ⟨Q.of 2 15, Q.of 1 5, 1, 0⟩, ⟨Q.of 1 5, Q.of 3 10, 1, 0⟩, ⟨Q.of 3 10, Q.of 2 1, 0, 0⟩]⟩,
  ⟨1, 1, 0, Q.of 2 15, Q.of 3 10, [⟨Q.of 2 15, Q.of 1 5, 1, 1⟩, ⟨Q.of 1 5, Q.of 7 27, 0, 1⟩, ⟨Q.of 7 27, Q.of 3 10, 0, 1⟩]⟩,
  ⟨1, 1, 1, Q.of 3 25, Q.of 1 3, [⟨Q.of 3 25, Q.of 2 15, 2, 0⟩, ⟨Q.of 2 15, Q.of 1 5, 1, 0⟩, ⟨Q.of 1 5, Q.of 7 27, 1, 0⟩, ⟨Q.of 7 27, Q.of 3 10, 1, 1⟩, ⟨Q.of 3 10, Q.of 1 3, 0, 1⟩]⟩,
  ⟨1, 1, 2, Q.of 6 17, Q.of 3 10, []⟩,
  ⟨1, 1, 3, Q.of 7 27, Q.of 2 1, [⟨Q.of 7 27, Q.of 3 10, 2, 0⟩, ⟨Q.of 3 10, Q.of 1 3, 2, 0⟩, ⟨Q.of 1 3, Q.of 6 17, 0, 0⟩, ⟨Q.of 6 17, Q.of 2 1, 0, 0⟩]⟩,
  ⟨1, 2, 0, Q.of 6 17, Q.of 3 10, []⟩,
  ⟨1, 2, 1, Q.of 7 27, Q.of 11 28, [⟨Q.of 7 27, Q.of 3 10, 2, 0⟩, ⟨Q.of 3 10, Q.of 9 28, 2, 0⟩, ⟨Q.of 9 28, Q.of 1 3, 2, 1⟩, ⟨Q.of 1 3, Q.of 6 17, 0, 1⟩, ⟨Q.of 6 17, Q.of 11 28, 0, 1⟩]⟩,
  ⟨1, 2, 2, Q.of 4 9, Q.of 3 10, []⟩,
  ⟨1, 2, 3, Q.of 9 28, Q.of 2 1, [⟨Q.of 9 28, Q.of 11 28, 2, 0⟩, ⟨Q.of 11 28, Q.of 4 9, 0, 0⟩, ⟨Q.of 4 9, Q.of 2 1, 0, 0⟩]⟩,
  ⟨1, 3, 0, Q.of 4 9, Q.of 3 10, []⟩,
  ⟨1, 3, 1, Q.of 9 28, Q.of 1 2, [⟨Q.of 9 28, Q.of 11 28, 2, 0⟩, ⟨Q.of 11 28, Q.of 13 30, 0, 0⟩, ⟨Q.of 13 30, Q.of 4 9, 0, 1⟩, ⟨Q.of 4 9, Q.of 1 2, 0, 1⟩]⟩,
  ⟨1, 3, 2, Q.of 3 5, Q.of 3 10, []⟩,
  ⟨1, 3, 3, Q.of 13 30, Q.of 2 1, [⟨Q.of 13 30, Q.of 1 2, 2, 0⟩, ⟨Q.of 1 2, Q.of 3 5, 0, 0⟩, ⟨Q.of 3 5, Q.of 2 1, 0, 0⟩]⟩,
  ⟨2, 0, 0, Q.of 0 1, Q.of 1 10, [⟨Q.of 0 1, Q.of 2 25, 0, 1⟩, ⟨Q.of 2 25, Q.of 1 10, 0, 1⟩]⟩,
  ⟨2, 0, 1, Q.of 0 1, Q.of 3 25, [⟨Q.of 0 1, Q.of 2 25, 1, 0⟩, ⟨Q.of 2 25, Q.of 1 10, 1, 1⟩, ⟨Q.of 1 10, Q.of 3 25, 0, 1⟩]⟩,
  ⟨2, 0, 2, Q.of 2 15, Q.of 1 10, []⟩,
  ⟨2, 0, 3, Q.of 2 25, Q.of 2 1, [⟨Q.of 2 25, Q.of 1 10, 2, 0⟩, ⟨Q.of 1 10, Q.of 3 25, 2, 0⟩, ⟨Q.of 3 25, Q.of 2 15, 0, 0⟩, ⟨Q.of 2 15, Q.of 2 1, 0, 0⟩]⟩,
  ⟨2, 1, 0, Q.of 2 15, Q.of 1 10, []⟩,
  ⟨2, 1, 1, Q.of 2 25, Q.of 7 27, [⟨Q.of 2 25, Q.of 1 10, 2, 0⟩, ⟨Q.of 1 10, Q.of 3 25, 2, 0⟩, ⟨Q.of 3 25, Q.of 2 15, 0, 0⟩, ⟨Q.of 2 15, Q.of 2 9, 0, 0⟩, ⟨Q.of 2 9, Q.of 7 27, 0, 1⟩]⟩,
  ⟨2, 1, 2, Q.of 6 17, Q.of 1 10, []⟩,
  ⟨2, 1, 3, Q.of 2 9, Q.of 2 1, [⟨Q.of 2 9, Q.of 7 27, 2, 0⟩, ⟨Q.of 7 27, Q.of 6 17, 0, 0⟩, ⟨Q.of 6 17, Q.of 2 1, 0, 0⟩]⟩,
  ⟨2, 2, 0, Q.of 6 17, Q.of 1 10, []⟩,
  ⟨2, 2, 1, Q.of 2 9, Q.of 9 28, [⟨Q.of 2 9, Q.of 7 27, 2, 0⟩, ⟨Q.of 7 27, Q.of 2 7, 0, 0⟩, ⟨Q.of 2 7, Q.of 9 28, 0, 1⟩]⟩,
  ⟨2, 2, 2, Q.of 4 9, Q.of 1 10, []⟩,
  ⟨2, 2, 3, Q.of 2 7, Q.of 2 1, [⟨Q.of 2 7, Q.of 9 28, 2, 0⟩, ⟨Q.of 9 28, Q.of 4 9, 0, 0⟩, ⟨Q.of 4 9, Q.of 2 1, 0, 0⟩]⟩,
  ⟨2, 3, 0, Q.of 4 9, Q.of 1 10, []⟩,
  ⟨2, 3, 1, Q.of 2 7, Q.of 13 30, [⟨Q.of 2 7, Q.of 9 28, 2, 0⟩, ⟨Q.of 9 28, Q.of 2 5, 0, 0⟩, ⟨Q.of 2 5, Q.of 13 30, 0, 1⟩]⟩,
  ⟨2, 3, 2, Q.of 3 5, Q.of 1 10, []⟩,
  ⟨2, 3, 3, Q.of 2 5, Q.of 2 1, [⟨Q.of 2 5, Q.of 13 30, 2, 0⟩, ⟨Q.of 13 30, Q.of 3 5, 0, 0⟩, ⟨Q.of 3 5, Q.of 2 1, 0, 0⟩]⟩,
  ⟨3, 0, 0, Q.of 0 1, Q.of 0 1, []⟩,
  ⟨3, 0, 1, Q.of 0 1, Q.of 2 25, [⟨Q.of 0 1, Q.of 2 25, 0, 1⟩]⟩,
  ⟨3, 0, 2, Q.of 2 15, Q.of 0 1, []⟩,
  ⟨3, 0, 3, Q.of 0 1, Q.of 2 1, [⟨Q.of 0 1, Q.of 2 25, 2, 0⟩, ⟨Q.of 2 25, Q.of 2 15, 0, 0⟩, ⟨Q.of 2 15, Q.of 2 1, 0, 0⟩]⟩,
  ⟨3, 1, 0, Q.of 2 15, Q.of 0 1, []⟩,
  ⟨3, 1, 1, Q.of 0 1, Q.of 2 9, [⟨Q.of 0 1, Q.of 2 25, 2, 0⟩, ⟨Q.of 2 25, Q.of 2 15, 0, 0⟩, ⟨Q.of 2 15, Q.of 4 27, 0, 0⟩, ⟨Q.of 4 27, Q.of 2 9, 0, 1⟩]⟩,
  ⟨3, 1, 2, Q.of 6 17, Q.of 0 1, []⟩,
  ⟨3, 1, 3, Q.of 4 27, Q.of 2 1, [⟨Q.of 4 27, Q.of 2 9, 2, 0⟩, ⟨Q.of 2 9, Q.of 6 17, 0, 0⟩, ⟨Q.of 6 17, Q.of 2 1, 0, 0⟩]⟩,
  ⟨3, 2, 0, Q.of 6 17, Q.of 0 1, []⟩,
  ⟨3, 2, 1, Q.of 4 27, Q.of 2 7, [⟨Q.of 4 27, Q.of 3 14, 2, 0⟩, ⟨Q.of 3 14, Q.of 2 9, 2, 1⟩, ⟨Q.of 2 9, Q.of 2 7, 0, 1⟩]⟩,
  ⟨3, 2, 2, Q.of 4 9, Q.of 0 1, []⟩,
  ⟨3, 2, 3, Q.of 3 14, Q.of 2 1, [⟨Q.of 3 14, Q.of 2 7, 2, 0⟩, ⟨Q.of 2 7, Q.of 4 9, 0, 0⟩, ⟨Q.of 4 9, Q.of 2 1, 0, 0⟩]⟩,
  ⟨3, 3, 0, Q.of 4 9, Q.of 0 1, []⟩,
  ⟨3, 3, 1, Q.of 3 14, Q.of 2 5, [⟨Q.of 3 14, Q.of 2 7, 2, 0⟩, ⟨Q.of 2 7, Q.of 1 3, 0, 0⟩, ⟨Q.of 1 3, Q.of 2 5, 0, 1⟩]⟩,
  ⟨3, 3, 2, Q.of 3 5, Q.of 0 1, []⟩,
  ⟨3, 3, 3, Q.of 1 3, Q.of 2 1, [⟨Q.of 1 3, Q.of 2 5, 2, 0⟩, ⟨Q.of 2 5, Q.of 3 5, 0, 0⟩, ⟨Q.of 3 5, Q.of 2 1, 0, 0⟩]⟩
]

def checkAll64 : Bool :=
  allModesCert.length == 64 &&
  (List.range 4).all fun pb =>
    (List.range 4).all fun pc =>
      (List.range 4).all fun m =>
        match allModesCert[pb * 16 + pc * 4 + m]? with
        | some mc => mc.pbIdx == pb && mc.pcIdx == pc && mc.mode == m && checkModeCert mc
        | none => false

/-- **Kernel Certification of ALL 64 `(pb, pc, mode)` Regimes (`141` Segments = `282` Endpoint Cubics)!** -/
theorem all64_verified : checkAll64 = true := by decide

/-! ## Section 5: Soundness Proof of the 64-Mode Certificate -/

private theorem strict_lin_left {l u : LinDQ} {d0 d : Rat}
    (h0 : u.evalRat 0 < l.evalRat 0) (hd0 : u.evalRat d0 ≤ l.evalRat d0)
    (h1 : 0 ≤ d) (h2 : d < d0) :
    u.evalRat d < l.evalRat d := by
  have hpos : 0 < d0 := by grind
  have hid : (l.evalRat d - u.evalRat d) * d0 =
      (l.evalRat 0 - u.evalRat 0) * (d0 - d) + (l.evalRat d0 - u.evalRat d0) * d := by
    simp only [LinDQ.evalRat]; grind
  have hA : 0 < (l.evalRat 0 - u.evalRat 0) * (d0 - d) := Rat.mul_pos (by grind) (by grind)
  have hB : 0 ≤ (l.evalRat d0 - u.evalRat d0) * d := mul_nonneg_rat (by grind) h1
  have hprod : 0 < (l.evalRat d - u.evalRat d) * d0 := by rw [hid]; grind
  have hinv := Rat.mul_lt_mul_of_pos_right hprod (Rat.inv_pos.mpr hpos)
  have hcan : (l.evalRat d - u.evalRat d) * d0 * d0⁻¹ = l.evalRat d - u.evalRat d := by grind
  rw [hcan] at hinv; grind

private theorem strict_lin_right {l u : LinDQ} {d1 d : Rat}
    (hd1 : u.evalRat d1 ≤ l.evalRat d1) (h2 : u.evalRat 2 < l.evalRat 2)
    (h1 : d1 < d) (h3 : d ≤ 2) :
    u.evalRat d < l.evalRat d := by
  have hpos : 0 < 2 - d1 := by grind
  have hid : (l.evalRat d - u.evalRat d) * (2 - d1) =
      (l.evalRat d1 - u.evalRat d1) * (2 - d) + (l.evalRat 2 - u.evalRat 2) * (d - d1) := by
    simp only [LinDQ.evalRat]; grind
  have hA : 0 ≤ (l.evalRat d1 - u.evalRat d1) * (2 - d) := mul_nonneg_rat (by grind) (by grind)
  have hB : 0 < (l.evalRat 2 - u.evalRat 2) * (d - d1) := Rat.mul_pos (by grind) (by grind)
  have hprod : 0 < (l.evalRat d - u.evalRat d) * (2 - d1) := by rw [hid]; grind
  have hinv := Rat.mul_lt_mul_of_pos_right hprod (Rat.inv_pos.mpr hpos)
  have hcan : (l.evalRat d - u.evalRat d) * (2 - d1) * (2 - d1)⁻¹ = l.evalRat d - u.evalRat d := by grind
  rw [hcan] at hinv; grind

private theorem checkSeg_sound (pb pc : PieceQ) (mode : Nat) (Ls Us : List LinDQ) (s : SegCert)
    (hok : checkSeg pb pc mode Ls Us s = true) (d b : Rat)
    (hd0 : s.a0.toRat ≤ d) (hd1 : d ≤ s.a1.toRat)
    (hL : ∀ l ∈ Ls, l.evalRat d ≤ b) (hU : ∀ u ∈ Us, b ≤ u.evalRat d) :
    0 ≤ evalModeTarget pb pc mode d b := by
  unfold checkSeg at hok
  split at hok
  · rename_i lAct uAct hlAct huAct
    simp only [Bool.and_eq_true, List.all_eq_true] at hok
    rcases hok with ⟨⟨⟨⟨_, _⟩, _⟩, hBL⟩, hBU⟩
    have hlMem : lAct ∈ Ls := List.mem_of_getElem? hlAct
    have huMem : uAct ∈ Us := List.mem_of_getElem? huAct
    have hLb : lAct.evalRat d ≤ b := hL lAct hlMem
    have hbU : b ≤ uAct.evalRat d := hU uAct huMem
    have hEL : 0 ≤ evalModeTarget pb pc mode d (lAct.evalRat d) := by
      rw [← modeEndpointPoly_eval]; exact bernstein3Ok_sound _ _ _ hBL d hd0 hd1
    have hEU : 0 ≤ evalModeTarget pb pc mode d (uAct.evalRat d) := by
      rw [← modeEndpointPoly_eval]; exact bernstein3Ok_sound _ _ _ hBU d hd0 hd1
    exact evalModeTarget_affine pb pc mode d (lAct.evalRat d) (uAct.evalRat d) b hLb hbU hEL hEU
  · cases hok

private theorem checkSegsCover_sound (pb pc : PieceQ) (mode : Nat) (Ls Us : List LinDQ)
    (segs : List SegCert) (hne : segs ≠ []) (cur target : Q)
    (hok : checkSegsCover pb pc mode Ls Us cur target segs = true)
    (d b : Rat) (h0 : cur.toRat ≤ d) (h1 : d ≤ target.toRat)
    (hL : ∀ l ∈ Ls, l.evalRat d ≤ b) (hU : ∀ u ∈ Us, b ≤ u.evalRat d) :
    0 ≤ evalModeTarget pb pc mode d b := by
  induction segs generalizing cur with
  | nil => exact False.elim (hne rfl)
  | cons s rest ih =>
    simp only [checkSegsCover, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨ha0, hseg⟩, hrest⟩
    have ha0' : s.a0.toRat = cur.toRat := Q.eq_sound ha0
    by_cases hd : d ≤ s.a1.toRat
    · exact checkSeg_sound pb pc mode Ls Us s hseg d b (by grind) hd hL hU
    · cases rest with
      | nil =>
        simp only [checkSegsCover] at hrest
        have heq : s.a1.toRat = target.toRat := Q.eq_sound hrest
        grind
      | cons s2 rest2 =>
        exact ih (List.cons_ne_nil _ _) s.a1 hrest (by grind)

private theorem checkModeCert_sound (mc : ModeCert) (hok : checkModeCert mc = true)
    (d b : Rat) (hd0 : 0 ≤ d) (hd2 : d ≤ 2)
    (hL : ∀ l ∈ lowerBounds (pieceOf mc.pbIdx) (pieceOf mc.pcIdx) mc.mode, l.evalRat d ≤ b)
    (hU : ∀ u ∈ upperBounds (pieceOf mc.pbIdx) (pieceOf mc.pcIdx) mc.mode, b ≤ u.evalRat d) :
    0 ≤ evalModeTarget (pieceOf mc.pbIdx) (pieceOf mc.pcIdx) mc.mode d b := by
  have hLU : ∀ l ∈ lowerBounds (pieceOf mc.pbIdx) (pieceOf mc.pcIdx) mc.mode,
             ∀ u ∈ upperBounds (pieceOf mc.pbIdx) (pieceOf mc.pcIdx) mc.mode,
             l.evalRat d ≤ u.evalRat d := fun l hl u hu => Rat.le_trans (hL l hl) (hU u hu)
  have hLeft : certifiesLeftEmpty (lowerBounds (pieceOf mc.pbIdx) (pieceOf mc.pcIdx) mc.mode)
      (upperBounds (pieceOf mc.pbIdx) (pieceOf mc.pcIdx) mc.mode) mc.dLo = true → mc.dLo.toRat ≤ d := by
    intro hle
    unfold certifiesLeftEmpty at hle
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hle
    rcases hle with h0 | ⟨l, hl, u, hu, hlt, h1⟩
    · have h0' := Q.le_sound h0; simp only [Q.of_toRat, Rat.intCast_ofNat] at h0'; grind
    · by_cases hok_d : mc.dLo.toRat ≤ d
      · exact hok_d
      · have hlt' := Q.lt_sound hlt
        have h1' := Q.le_sound h1
        rw [LinDQ.evalQ_toRat, LinDQ.evalQ_toRat] at hlt' h1'
        simp only [Q.of_toRat, Rat.intCast_ofNat] at hlt'
        have h0rat : (0 : Rat) / (1 : Rat) = 0 := by grind
        rw [h0rat] at hlt'
        have hbad := strict_lin_left hlt' h1' hd0 (by grind)
        have hok_lu := hLU l hl u hu
        grind
  have hRight : certifiesRightEmpty (lowerBounds (pieceOf mc.pbIdx) (pieceOf mc.pcIdx) mc.mode)
      (upperBounds (pieceOf mc.pbIdx) (pieceOf mc.pcIdx) mc.mode) mc.dHi = true → d ≤ mc.dHi.toRat := by
    intro hri
    unfold certifiesRightEmpty at hri
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hri
    rcases hri with h2 | ⟨l, hl, u, hu, h0, hlt⟩
    · have h2' := Q.le_sound h2; simp only [Q.of_toRat, Rat.intCast_ofNat] at h2'; grind
    · by_cases hok_d : d ≤ mc.dHi.toRat
      · exact hok_d
      · have h0' := Q.le_sound h0
        have hlt' := Q.lt_sound hlt
        rw [LinDQ.evalQ_toRat, LinDQ.evalQ_toRat] at h0' hlt'
        simp only [Q.of_toRat, Rat.intCast_ofNat] at hlt'
        have h2rat : (2 : Rat) / (1 : Rat) = 2 := by grind
        rw [h2rat] at hlt'
        have hbad := strict_lin_right h0' hlt' (by grind) hd2
        have hok_lu := hLU l hl u hu
        grind
  unfold checkModeCert at hok
  dsimp only at hok
  split at hok
  · split at hok
    · rename_i _ heq
      simp only [Bool.and_eq_true, List.any_eq_true] at hok
      rcases hok with ⟨⟨hlf, hrt⟩, ⟨l, hl, u, hu, hlu_eq, hval⟩⟩
      have hd_lo := hLeft hlf
      have hd_hi := hRight hrt
      have hdeq : mc.dLo.toRat = mc.dHi.toRat := Q.eq_sound heq
      have hd_eq : d = mc.dLo.toRat := by grind
      have hb_eq : b = l.evalRat mc.dLo.toRat := by
        have h1 := hL l hl; have h2 := hU u hu
        have h3 := Q.eq_sound hlu_eq
        rw [LinDQ.evalQ_toRat, LinDQ.evalQ_toRat] at h3
        rw [hd_eq] at h1 h2; grind
      have hval' := Q.le_sound hval
      rw [Poly3Q.evalQ_toRat, modeEndpointPoly_eval, Q.of_toRat] at hval'
      simp only [Rat.intCast_ofNat] at hval'
      rw [hd_eq, hb_eq]; grind
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at hok
      rcases hok with hall | ⟨⟨hlt_hi_lo, hlf⟩, hrt⟩
      · unfold certifiesAllEmpty at hall
        simp only [List.any_eq_true, Bool.and_eq_true] at hall
        rcases hall with ⟨l, hl, u, hu, h0, h2⟩
        have h0' := Q.lt_sound h0; have h2' := Q.lt_sound h2
        rw [LinDQ.evalQ_toRat, LinDQ.evalQ_toRat] at h0' h2'
        simp only [Q.of_toRat, Rat.intCast_ofNat] at h0' h2'
        have h0rat : (0 : Rat) / (1 : Rat) = 0 := by grind
        have h2rat : (2 : Rat) / (1 : Rat) = 2 := by grind
        rw [h0rat] at h0'; rw [h2rat] at h2'
        have hpos : 0 < (l.evalRat d - u.evalRat d) * 2 := by
          have hid : (l.evalRat d - u.evalRat d) * 2 =
              (l.evalRat 0 - u.evalRat 0) * (2 - d) + (l.evalRat 2 - u.evalRat 2) * d := by
            simp only [LinDQ.evalRat]; grind
          rw [hid]
          by_cases h0d : d = 0
          · rw [h0d]; grind
          · have hA : 0 ≤ (l.evalRat 0 - u.evalRat 0) * (2 - d) := mul_nonneg_rat (by grind) (by grind)
            have hB : 0 < (l.evalRat 2 - u.evalRat 2) * d := Rat.mul_pos (by grind) (by grind)
            grind
        have hok_lu := hLU l hl u hu
        grind
      · have hd_lo := hLeft hlf
        have hd_hi := hRight hrt
        have hlt := Q.lt_sound hlt_hi_lo
        grind
  · rename_i hne
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨⟨hlf, hrt⟩, hcov⟩
    have hd_lo := hLeft hlf
    have hd_hi := hRight hrt
    cases hsegs : mc.segs with
    | nil => simp [hsegs] at hne
    | cons s rest =>
      rw [hsegs] at hcov
      exact checkSegsCover_sound _ _ _ _ _ (s :: rest) (List.cons_ne_nil _ _) mc.dLo mc.dHi hcov d b hd_lo hd_hi hL hU

private theorem checkAll64_lookup (pb pc m : Nat) (hpb : pb < 4) (hpc : pc < 4) (hm : m < 4) :
    ∃ mc : ModeCert, mc.pbIdx = pb ∧ mc.pcIdx = pc ∧ mc.mode = m ∧ checkModeCert mc = true := by
  have h := all64_verified
  unfold checkAll64 at h
  have h0 : ((List.range 4).all fun pb =>
      (List.range 4).all fun pc =>
        (List.range 4).all fun m =>
          match allModesCert[pb * 16 + pc * 4 + m]? with
          | some mc => mc.pbIdx == pb && mc.pcIdx == pc && mc.mode == m && checkModeCert mc
          | none => false) = true := (Bool.and_eq_true _ _ |>.mp h).2
  have h1 := List.all_eq_true.mp h0 pb (List.mem_range.mpr hpb)
  have h2 := List.all_eq_true.mp h1 pc (List.mem_range.mpr hpc)
  have h3 := List.all_eq_true.mp h2 m (List.mem_range.mpr hm)
  cases hget : allModesCert[pb * 16 + pc * 4 + m]? with
  | none => simp [hget] at h3
  | some mc =>
    simp only [hget, Bool.and_eq_true] at h3
    exact ⟨mc, eq_of_beq h3.1.1.1, eq_of_beq h3.1.1.2, eq_of_beq h3.1.2, h3.2⟩

/-! ## Section 6: Main Theorems -/

/-- **Main Theorem 1 (NEW WORLD RECORD — Nonlinear Dyadic Split Charge Bound `169/25 = 6.76`):**
    Strictly beats both `three_part_splits` (`7`) AND Pillar 11's sharp linear-potential
    optimum (`34/5 = 6.80`), with ZERO new combinatorial axioms! -/
theorem nonlinear_charge_bound_169_25 {d b c l : Rat}
    (hd0 : 0 ≤ d) (hd2 : d < 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hstep : (2 - d) * c ≤ b + 2 * d)
    (hl45 : l ≤ 4 / 5)
    (hlbd : l ≤ b + d) :
    l ≤ phi4 b - phi4 c + (169 / 25) * (2 * d / (4 - d)) := by
  have h4d : 0 < 4 - d := by grind
  have h2d : 0 < 2 - d := by grind
  obtain ⟨pbIdx, hpb_lt, hblo, hbhi, hphib⟩ := phi4_eq_piece hb0 hb1
  obtain ⟨pcIdx, hpc_lt, hclo, hchi, hphic⟩ := phi4_eq_piece hc0 hc1
  let pb := pieceOf pbIdx
  let pc := pieceOf pcIdx
  have hsc_pos : 0 ≤ pc.s.toRat := by
    have hcases : pcIdx = 0 ∨ pcIdx = 1 ∨ pcIdx = 2 ∨ pcIdx = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> simp only [pc, pieceOf, Q.of, Q.toRat, Rat.intCast_ofNat] <;> grind
  have htarget : 0 ≤ (phi4 b - phi4 c - l) * (4 - d) + (338 / 25) * d →
      l ≤ phi4 b - phi4 c + (169 / 25) * (2 * d / (4 - d)) := by
    intro h
    have h1 := le_div_of_mul_le h4d (by grind : (l - (phi4 b - phi4 c)) * (4 - d) ≤ (169 / 25) * (2 * d))
    grind
  apply htarget
  rw [hphib, hphic]
  by_cases hmode : (2 - d) * pc.hi.toRat ≤ b + 2 * d
  · by_cases hlcase : 4 / 5 ≤ b + d
    · obtain ⟨mc, hpb_eq, hpc_eq, hm_eq, hmc⟩ := checkAll64_lookup pbIdx pcIdx 3 hpb_lt hpc_lt (by decide)
      have hE := checkModeCert_sound mc hmc d b hd0 (by grind)
        (fun x hx => by
          rw [hpb_eq, hpc_eq, hm_eq] at hx
          simp only [lowerBounds, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;>
            simp only [LinDQ.evalRat, Q.toRat_neg, Q.toRat_sub, Q.toRat_mul, Q.of_toRat,
              Rat.intCast_ofNat, Rat.intCast_neg] <;> grind)
        (fun x hx => by
          rw [hpb_eq, hpc_eq, hm_eq] at hx
          simp only [upperBounds, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl
          simp only [LinDQ.evalRat, Q.of_toRat, Rat.intCast_ofNat]; grind)
      rw [hpb_eq, hpc_eq, hm_eq] at hE; simp only [evalModeTarget] at hE
      have hsc_hi : pc.s.toRat * c ≤ pc.s.toRat * pc.hi.toRat := by
        have := mul_nonneg_rat hsc_pos (by grind : 0 ≤ pc.hi.toRat - c); grind
      have hmul := mul_nonneg_rat (by grind : 0 ≤ (pb.s.toRat * b + pb.k.toRat - (pc.s.toRat * c + pc.k.toRat) - l) -
          (pb.s.toRat * b + pb.k.toRat - (pc.s.toRat * pc.hi.toRat + pc.k.toRat) - 4 / 5)) (by grind : 0 ≤ 4 - d)
      grind
    · obtain ⟨mc, hpb_eq, hpc_eq, hm_eq, hmc⟩ := checkAll64_lookup pbIdx pcIdx 2 hpb_lt hpc_lt (by decide)
      have hE := checkModeCert_sound mc hmc d b hd0 (by grind)
        (fun x hx => by
          rw [hpb_eq, hpc_eq, hm_eq] at hx
          simp only [lowerBounds, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;>
            simp only [LinDQ.evalRat, Q.toRat_neg, Q.toRat_sub, Q.toRat_mul, Q.of_toRat,
              Rat.intCast_ofNat] <;> grind)
        (fun x hx => by
          rw [hpb_eq, hpc_eq, hm_eq] at hx
          simp only [upperBounds, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;>
            simp only [LinDQ.evalRat, Q.of_toRat, Rat.intCast_ofNat, Rat.intCast_neg] <;> grind)
      rw [hpb_eq, hpc_eq, hm_eq] at hE; simp only [evalModeTarget] at hE
      have hsc_hi : pc.s.toRat * c ≤ pc.s.toRat * pc.hi.toRat := by
        have := mul_nonneg_rat hsc_pos (by grind : 0 ≤ pc.hi.toRat - c); grind
      have hmul := mul_nonneg_rat (by grind : 0 ≤ (pb.s.toRat * b + pb.k.toRat - (pc.s.toRat * c + pc.k.toRat) - l) -
          (pb.s.toRat * b + pb.k.toRat - (pc.s.toRat * pc.hi.toRat + pc.k.toRat) - (b + d))) (by grind : 0 ≤ 4 - d)
      grind
  · have hclo_step : (2 - d) * pc.lo.toRat ≤ b + 2 * d := by
      have h1 : (2 - d) * pc.lo.toRat ≤ (2 - d) * c := by
        have := mul_nonneg_rat (by grind : 0 ≤ 2 - d) (by grind : 0 ≤ c - pc.lo.toRat); grind
      grind
    suffices hsuf : 0 ≤ ((pb.s.toRat * b + pb.k.toRat - (pc.s.toRat * c + pc.k.toRat) - l) * (4 - d) +
        (338 / 25) * d) * (2 - d) by
      have hinv : 0 ≤ (2 - d)⁻¹ := by have := Rat.inv_pos.mpr h2d; grind
      have hfin := mul_nonneg_rat hsuf hinv
      have hcan : ((pb.s.toRat * b + pb.k.toRat - (pc.s.toRat * c + pc.k.toRat) - l) * (4 - d) +
          (338 / 25) * d) * (2 - d) * (2 - d)⁻¹ =
          (pb.s.toRat * b + pb.k.toRat - (pc.s.toRat * c + pc.k.toRat) - l) * (4 - d) + (338 / 25) * d := by grind
      rw [hcan] at hfin; exact hfin
    by_cases hlcase : 4 / 5 ≤ b + d
    · obtain ⟨mc, hpb_eq, hpc_eq, hm_eq, hmc⟩ := checkAll64_lookup pbIdx pcIdx 1 hpb_lt hpc_lt (by decide)
      have hE := checkModeCert_sound mc hmc d b hd0 (by grind)
        (fun x hx => by
          rw [hpb_eq, hpc_eq, hm_eq] at hx
          simp only [lowerBounds, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;>
            simp only [LinDQ.evalRat, Q.toRat_neg, Q.toRat_sub, Q.toRat_mul, Q.of_toRat,
              Rat.intCast_ofNat, Rat.intCast_neg] <;> grind)
        (fun x hx => by
          rw [hpb_eq, hpc_eq, hm_eq] at hx
          simp only [upperBounds, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;>
            simp only [LinDQ.evalRat, Q.toRat_neg, Q.toRat_sub, Q.toRat_mul, Q.of_toRat,
              Rat.intCast_ofNat] <;> grind)
      rw [hpb_eq, hpc_eq, hm_eq] at hE; simp only [evalModeTarget] at hE
      have hsc_step : pc.s.toRat * ((2 - d) * c) ≤ pc.s.toRat * (b + 2 * d) := by
        have := mul_nonneg_rat hsc_pos (by grind : 0 ≤ b + 2 * d - (2 - d) * c); grind
      have hl_step : l * (2 - d) ≤ (4 / 5) * (2 - d) := by
        have := mul_nonneg_rat (by grind : 0 ≤ 4 / 5 - l) (by grind : 0 ≤ 2 - d); grind
      have hmul := mul_nonneg_rat
        (by grind : 0 ≤ ((pb.s.toRat * b + pb.k.toRat - pc.s.toRat * c - pc.k.toRat - l) * (2 - d)) -
          ((pb.s.toRat * b + pb.k.toRat) * (2 - d) - pc.s.toRat * (b + 2 * d) - pc.k.toRat * (2 - d) - (4 / 5) * (2 - d)))
        (by grind : 0 ≤ 4 - d)
      grind
    · obtain ⟨mc, hpb_eq, hpc_eq, hm_eq, hmc⟩ := checkAll64_lookup pbIdx pcIdx 0 hpb_lt hpc_lt (by decide)
      have hE := checkModeCert_sound mc hmc d b hd0 (by grind)
        (fun x hx => by
          rw [hpb_eq, hpc_eq, hm_eq] at hx
          simp only [lowerBounds, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;>
            simp only [LinDQ.evalRat, Q.toRat_neg, Q.toRat_sub, Q.toRat_mul, Q.of_toRat,
              Rat.intCast_ofNat] <;> grind)
        (fun x hx => by
          rw [hpb_eq, hpc_eq, hm_eq] at hx
          simp only [upperBounds, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;>
            simp only [LinDQ.evalRat, Q.toRat_neg, Q.toRat_sub, Q.toRat_mul, Q.of_toRat,
              Rat.intCast_ofNat, Rat.intCast_neg] <;> grind)
      rw [hpb_eq, hpc_eq, hm_eq] at hE; simp only [evalModeTarget] at hE
      have hsc_step : pc.s.toRat * ((2 - d) * c) ≤ pc.s.toRat * (b + 2 * d) := by
        have := mul_nonneg_rat hsc_pos (by grind : 0 ≤ b + 2 * d - (2 - d) * c); grind
      have hl_step : l * (2 - d) ≤ (b + d) * (2 - d) := by
        have := mul_nonneg_rat (by grind : 0 ≤ b + d - l) (by grind : 0 ≤ 2 - d); grind
      have hmul := mul_nonneg_rat
        (by grind : 0 ≤ ((pb.s.toRat * b + pb.k.toRat - pc.s.toRat * c - pc.k.toRat - l) * (2 - d)) -
          ((pb.s.toRat * b + pb.k.toRat) * (2 - d) - pc.s.toRat * (b + 2 * d) - pc.k.toRat * (2 - d) - (b + d) * (2 - d)))
        (by grind : 0 ≤ 4 - d)
      grind

/-- **Main Theorem 2 (Universal Dyadic Split Telescoping Bound `9/5 + (169/25) * Δ`):**
    Preserves the exact `9/5` intercept while strictly beating both `7` and `34/5 = 6.80`! -/
def sumRat (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumRat f n + f n

theorem nonlinear_telescoping_169_25 (N : Nat) (d b l : Nat → Rat)
    (hd0 : ∀ j, 0 ≤ d j) (hd2 : ∀ j, d j < 2)
    (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1)
    (hstep : ∀ j, (2 - d j) * b (j + 1) ≤ b j + 2 * d j)
    (hl45 : ∀ j, l j ≤ 4 / 5)
    (hlbd : ∀ j, l j ≤ b j + d j) :
    sumRat l N ≤ 9 / 5 + (169 / 25) * sumRat (fun j => 2 * d j / (4 - d j)) N := by
  have htel : ∀ n, sumRat l n ≤ phi4 (b 0) - phi4 (b n) +
      (169 / 25) * sumRat (fun j => 2 * d j / (4 - d j)) n := by
    intro n; induction n with
    | zero => simp only [sumRat]; grind
    | succ k ih =>
      simp only [sumRat]
      have hcur := nonlinear_charge_bound_169_25 (hd0 k) (hd2 k) (hb0 k) (hb1 k)
        (hb0 (k + 1)) (hb1 (k + 1)) (hstep k) (hl45 k) (hlbd k)
      grind
  have hN := htel N
  have hphi0 := phi4_le_9_5 (hb1 0)
  have hphiN := phi4_nonneg (hb0 N)
  grind

/-- **Main Theorem 3 (Universal Nonlinear Lower Bound `487729 / 72240 ≈ 6.751509`):**
    For **EVERY** function `Φ : Rat → Rat` whatsoever, any valid telescoping slope `C`
    MUST satisfy `C ≥ 487729 / 72240`! -/
theorem universal_nonlinear_lower_bound (Φ : Rat → Rat) (C : Rat)
    (hvalid : ∀ d b c l : Rat,
      0 ≤ d → d < 2 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      (2 - d) * c ≤ b + 2 * d → l ≤ 4 / 5 → l ≤ b + d →
      l ≤ Φ b - Φ c + C * (2 * d / (4 - d))) :
    (487729 : Rat) / 72240 ≤ C := by
  have h1 := hvalid 0 (43 / 56) (43 / 112) (43 / 56)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind)
  have h2 := hvalid (129 / 310) (43 / 112) (43 / 56) (4 / 5)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind)
  have hd0 : (2 * (0 : Rat)) / (4 - 0) = 0 := by grind
  have hd1 : (2 * ((129 : Rat) / 310)) / (4 - 129 / 310) = 258 / 1111 := by grind
  rw [hd0] at h1
  rw [hd1] at h2
  grind

/-- **Strict Linear-vs.-Nonlinear Separation:**
    `487729 / 72240 < 169 / 25 < 34 / 5 < 7` and gap width `< 9 / 1000`! -/
theorem strict_linear_vs_nonlinear_separation :
    (487729 : Rat) / 72240 < 169 / 25 ∧
    (169 : Rat) / 25 < 34 / 5 ∧
    (34 : Rat) / 5 < 7 ∧
    (169 : Rat) / 25 - 487729 / 72240 < 9 / 1000 := by
  grind

end NonlinearSplit
end NonlinearSplitSA3

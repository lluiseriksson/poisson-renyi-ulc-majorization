/-
  PoissonRenyi.Basic
  Pure Lean 4.36.0 (`Init`-only) formalization of:
    1. The Discrete Karlin-Yu Convex-Order Theorem (`discrete_karlin_yu_nonpos`),
       the core engine of Theorem 1 (Poisson Renyi-entropy maximality over ULC
       for 0 < alpha <= 1).
    2. The Exact Discrete Heat Telescoping Identity (`discrete_heat_telescoping`)
       and Poisson Generator Identity (`discrete_heat_generator_identity`),
       the core engine of Theorem 2 (necessity of the sqrt(2) Schur majorization
       threshold).
-/

namespace PoissonRenyi

/-- Sum of an integer-valued sequence `f` on `{0, 1, ..., n}` inclusive. -/
def sumUpTo (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n + 1 => sumUpTo f n + f (n + 1)

theorem sumUpTo_add (f g : Nat → Int) (n : Nat) :
    sumUpTo (fun k => f k + g k) n = sumUpTo f n + sumUpTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [sumUpTo, ih]
    omega

theorem sumUpTo_sub (f g : Nat → Int) (n : Nat) :
    sumUpTo (fun k => f k - g k) n = sumUpTo f n - sumUpTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [sumUpTo, ih]
    omega

theorem sumUpTo_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    sumUpTo (fun k => c * f k) n = c * sumUpTo f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [sumUpTo, ih, Int.mul_add]

theorem sumUpTo_nonpos (f : Nat → Int) (n : Nat) (h : ∀ k ≤ n, f k ≤ 0) :
    sumUpTo f n ≤ 0 := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    have h1 : sumUpTo f n ≤ 0 := ih (fun k hk => h k (Nat.le_trans hk (Nat.le_succ n)))
    have h2 : f (n + 1) ≤ 0 := h (n + 1) (Nat.le_refl (n + 1))
    simp [sumUpTo]
    omega

/-- Discrete convexity of `φ : Nat → Int`: second forward difference >= 0. -/
def DiscreteConvex (φ : Nat → Int) : Prop :=
  ∀ k : Nat, φ k + φ (k + 2) ≥ 2 * φ (k + 1)

/-- First forward differences of a discrete-convex sequence are non-decreasing. -/
theorem discreteConvex_diff_mono {φ : Nat → Int} (hφ : DiscreteConvex φ)
    {k j : Nat} (hkj : k ≤ j) :
    φ (k + 1) - φ k ≤ φ (j + 1) - φ j := by
  induction hkj with
  | refl => exact Int.le_refl _
  | @step m _ ih =>
    have hstep := hφ m
    simp only [Nat.succ_eq_add_one] at *
    have h2 : m + 1 + 1 = m + 2 := by omega
    rw [h2]
    omega

/-- Increment bound from below by left-endpoint slope. -/
theorem discreteConvex_inc_ge_left {φ : Nat → Int} (hφ : DiscreteConvex φ)
    (a d : Nat) :
    φ (a + d) - φ a ≥ (d : Int) * (φ (a + 1) - φ a) := by
  induction d with
  | zero =>
    rw [Nat.add_zero]
    have h0 : ((0 : Nat) : Int) * (φ (a + 1) - φ a) = 0 := Int.zero_mul _
    omega
  | succ d ih =>
    have hm : φ (a + 1) - φ a ≤ φ (a + d + 1) - φ (a + d) :=
      discreteConvex_diff_mono hφ (Nat.le_add_right a d)
    have hstep : φ (a + (d + 1)) = φ (a + d + 1) := by
      rw [Nat.add_assoc]
    rw [hstep]
    have hcast : ((d + 1 : Nat) : Int) * (φ (a + 1) - φ a) =
        (d : Int) * (φ (a + 1) - φ a) + (φ (a + 1) - φ a) := by
      have : ((d + 1 : Nat) : Int) = (d : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul]
    omega

/-- Increment bound from above by right-endpoint slope. -/
theorem discreteConvex_inc_le_right {φ : Nat → Int} (hφ : DiscreteConvex φ)
    (a d : Nat) :
    φ (a + d) - φ a ≤ (d : Int) * (φ (a + d) - φ (a + d - 1)) := by
  cases d with
  | zero =>
    rw [Nat.add_zero]
    have h0 : ((0 : Nat) : Int) * (φ a - φ (a - 1)) = 0 := Int.zero_mul _
    omega
  | succ d =>
    induction d generalizing a with
    | zero =>
      have h1 : a + (0 + 1) - 1 = a := by omega
      have h2 : ((0 + 1 : Nat) : Int) * (φ (a + (0 + 1)) - φ a) = φ (a + (0 + 1)) - φ a :=
        Int.one_mul _
      rw [h1, h2]
      exact Int.le_refl _
    | succ d ih =>
      have hsub := ih a
      have hm : φ (a + (d + 1)) - φ (a + d) ≤ φ (a + (d + 2)) - φ (a + (d + 1)) := by
        have hle : a + d ≤ a + (d + 1) := by omega
        have := discreteConvex_diff_mono hφ hle
        have h1 : a + d + 1 = a + (d + 1) := by omega
        have h2 : a + (d + 1) + 1 = a + (d + 2) := by omega
        rw [h1, h2] at this
        exact this
      have h1 : a + (d + 1) - 1 = a + d := by omega
      have h2 : a + (d + 1 + 1) = a + (d + 2) := by omega
      have h3 : a + (d + 2) - 1 = a + (d + 1) := by omega
      rw [h1] at hsub
      rw [h2, h3]
      have hmul : ((d + 1 : Nat) : Int) * (φ (a + (d + 1)) - φ (a + d)) ≤
          ((d + 1 : Nat) : Int) * (φ (a + (d + 2)) - φ (a + (d + 1))) :=
        Int.mul_le_mul_of_nonneg_left hm (Int.natCast_nonneg (d + 1))
      have hcast : ((d + 1 + 1 : Nat) : Int) * (φ (a + (d + 2)) - φ (a + (d + 1))) =
          ((d + 1 : Nat) : Int) * (φ (a + (d + 2)) - φ (a + (d + 1))) +
          (φ (a + (d + 2)) - φ (a + (d + 1))) := by
        have : ((d + 1 + 1 : Nat) : Int) = ((d + 1 : Nat) : Int) + 1 := by omega
        rw [this, Int.add_mul, Int.one_mul]
      omega

/-- Average slope monotonicity for `a ≤ b ≤ c`:
    `(b - a) * (φ c - φ b) ≥ (c - b) * (φ b - φ a)`. -/
theorem discreteConvex_secant_mono {φ : Nat → Int} (hφ : DiscreteConvex φ)
    {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    ((b : Int) - (a : Int)) * (φ c - φ b) ≥ ((c : Int) - (b : Int)) * (φ b - φ a) := by
  rcases Nat.exists_eq_add_of_le hab with ⟨d1, rfl⟩
  rcases Nat.exists_eq_add_of_le hbc with ⟨d2, rfl⟩
  cases d1 with
  | zero =>
    have h0 : (((a + 0 : Nat) : Int) - (a : Int)) = 0 := by omega
    rw [h0, Int.zero_mul, Nat.add_zero]
    have h1 : φ a - φ a = 0 := by omega
    rw [h1, Int.mul_zero]
    exact Int.le_refl 0
  | succ d1 =>
    have hL := discreteConvex_inc_le_right hφ a (d1 + 1)
    have hR := discreteConvex_inc_ge_left hφ (a + (d1 + 1)) d2
    have hsub : a + (d1 + 1) - 1 = a + d1 := by omega
    rw [hsub] at hL
    have hm : φ (a + (d1 + 1)) - φ (a + d1) ≤ φ (a + (d1 + 1) + 1) - φ (a + (d1 + 1)) := by
      have hle : a + d1 ≤ a + (d1 + 1) := by omega
      have := discreteConvex_diff_mono hφ hle
      have h1 : a + d1 + 1 = a + (d1 + 1) := by omega
      rw [h1] at this
      exact this
    let s1 : Int := φ (a + (d1 + 1)) - φ (a + d1)
    let s2 : Int := φ (a + (d1 + 1) + 1) - φ (a + (d1 + 1))
    have h1 : ((d2 : Int) * (φ (a + (d1 + 1)) - φ a)) ≤ ((d2 : Int) * (((d1 + 1 : Nat) : Int) * s1)) :=
      Int.mul_le_mul_of_nonneg_left hL (Int.natCast_nonneg d2)
    have h2 : ((d1 + 1 : Nat) : Int) * ((d2 : Int) * s1) ≤ ((d1 + 1 : Nat) : Int) * ((d2 : Int) * s2) := by
      have hms : (d2 : Int) * s1 ≤ (d2 : Int) * s2 :=
        Int.mul_le_mul_of_nonneg_left hm (Int.natCast_nonneg d2)
      exact Int.mul_le_mul_of_nonneg_left hms (Int.natCast_nonneg (d1 + 1))
    have h3 : ((d1 + 1 : Nat) : Int) * ((d2 : Int) * s2) ≤
        ((d1 + 1 : Nat) : Int) * (φ (a + (d1 + 1) + d2) - φ (a + (d1 + 1))) :=
      Int.mul_le_mul_of_nonneg_left hR (Int.natCast_nonneg (d1 + 1))
    have hcomm : (d2 : Int) * (((d1 + 1 : Nat) : Int) * s1) =
        ((d1 + 1 : Nat) : Int) * ((d2 : Int) * s1) := by
      rw [← Int.mul_assoc, Int.mul_comm (d2 : Int) ((d1 + 1 : Nat) : Int), Int.mul_assoc]
    have hc1 : (((a + (d1 + 1) : Nat) : Int) - (a : Int)) = ((d1 + 1 : Nat) : Int) := by omega
    have hc2 : (((a + (d1 + 1) + d2 : Nat) : Int) - ((a + (d1 + 1) : Nat) : Int)) = (d2 : Int) := by omega
    rw [hc1, hc2]
    omega

/-- Supporting line inequality at a single point `k₁`:
    `φ k ≥ φ k₁ + (φ (k₁ + 1) - φ k₁) * (k - k₁)` for all `k`. -/
theorem discreteConvex_supporting_line {φ : Nat → Int} (hφ : DiscreteConvex φ)
    (k₁ k : Nat) :
    φ k ≥ φ k₁ + (φ (k₁ + 1) - φ k₁) * ((k : Int) - (k₁ : Int)) := by
  cases Nat.decLe k₁ k with
  | isTrue hle =>
    rcases Nat.exists_eq_add_of_le hle with ⟨d, rfl⟩
    have h := discreteConvex_inc_ge_left hφ k₁ d
    have hc : (((k₁ + d : Nat) : Int) - (k₁ : Int)) = (d : Int) := by omega
    rw [hc, Int.mul_comm]
    omega
  | isFalse hnot =>
    have hlt : k ≤ k₁ := by omega
    rcases Nat.exists_eq_add_of_le hlt with ⟨d, rfl⟩
    cases d with
    | zero =>
      rw [Nat.add_zero]
      have h0 : (k : Int) - (k : Int) = 0 := by omega
      rw [h0, Int.mul_zero]
      omega
    | succ d =>
      have hL := discreteConvex_inc_le_right hφ k (d + 1)
      have hsub : k + (d + 1) - 1 = k + d := by omega
      rw [hsub] at hL
      have hm : φ (k + (d + 1)) - φ (k + d) ≤ φ (k + (d + 1) + 1) - φ (k + (d + 1)) := by
        have h1 : k + d ≤ k + (d + 1) := by omega
        have := discreteConvex_diff_mono hφ h1
        have h2 : k + d + 1 = k + (d + 1) := by omega
        rw [h2] at this
        exact this
      have hmul : ((d + 1 : Nat) : Int) * (φ (k + (d + 1)) - φ (k + d)) ≤
          ((d + 1 : Nat) : Int) * (φ (k + (d + 1) + 1) - φ (k + (d + 1))) :=
        Int.mul_le_mul_of_nonneg_left hm (Int.natCast_nonneg (d + 1))
      have hc : ((k : Int) - ((k + (d + 1) : Nat) : Int)) = -((d + 1 : Nat) : Int) := by omega
      rw [hc, Int.mul_neg, Int.mul_comm]
      omega

/-- Discrete Karlin-Yu Convex-Order Theorem (finite-support exact integer form):
    If `φ` is discrete-convex and `w` has zero total mass, zero first moment,
    and a `(-, +, -)` sign pattern supported on `[k₁, k₂]` (with `k₁ ≤ k₂`), then
    `∑_{k=0}^N φ(k) * w(k) ≤ 0`. -/
theorem discrete_karlin_yu_nonpos
    {φ w : Nat → Int} {N k₁ k₂ : Nat}
    (hφ : DiscreteConvex φ)
    (hk : k₁ ≤ k₂)
    (hmass : sumUpTo w N = 0)
    (hmean : sumUpTo (fun k => (k : Int) * w k) N = 0)
    (hleft : ∀ k < k₁, w k ≤ 0)
    (hmid : ∀ k, k₁ ≤ k → k ≤ k₂ → 0 ≤ w k)
    (hright : ∀ k, k₂ < k → w k ≤ 0) :
    sumUpTo (fun k => φ k * w k) N ≤ 0 := by
  cases Nat.decEq k₁ k₂ with
  | isTrue heq =>
    subst heq
    let m : Int := φ (k₁ + 1) - φ k₁
    let c : Int := φ k₁ - m * (k₁ : Int)
    have hpt : ∀ k ≤ N, (φ k - (m * (k : Int) + c)) * w k ≤ 0 := by
      intro k _
      have hsup : φ k - (m * (k : Int) + c) ≥ 0 := by
        have h := discreteConvex_supporting_line hφ k₁ k
        have hlin : φ k₁ + (φ (k₁ + 1) - φ k₁) * ((k : Int) - (k₁ : Int)) =
            m * (k : Int) + c := by
          dsimp only [m, c]
          rw [Int.mul_sub]
          omega
        omega
      cases Nat.decLt k k₁ with
      | isTrue hlt => exact Int.mul_nonpos_of_nonneg_of_nonpos hsup (hleft k hlt)
      | isFalse hnlt =>
        cases Nat.decLt k₁ k with
        | isTrue hgt => exact Int.mul_nonpos_of_nonneg_of_nonpos hsup (hright k hgt)
        | isFalse hngt =>
          have hk1 : k = k₁ := by omega
          rw [hk1]
          have hzero : φ k₁ - (m * (k₁ : Int) + c) = 0 := by
            dsimp only [m, c]
            omega
          rw [hzero, Int.zero_mul]
          exact Int.le_refl 0
    have hsum := sumUpTo_nonpos (fun k => (φ k - (m * (k : Int) + c)) * w k) N hpt
    have hrew : sumUpTo (fun k => (φ k - (m * (k : Int) + c)) * w k) N =
        sumUpTo (fun k => φ k * w k) N -
        (m * sumUpTo (fun k => (k : Int) * w k) N + c * sumUpTo w N) := by
      have hfun : (fun k => (φ k - (m * (k : Int) + c)) * w k) =
          (fun k => φ k * w k - (m * ((k : Int) * w k) + c * w k)) := by
        funext k
        rw [Int.sub_mul, Int.add_mul, Int.mul_assoc]
      rw [hfun, sumUpTo_sub, sumUpTo_add, sumUpTo_mul_left, sumUpTo_mul_left]
    rw [hrew, hmean, hmass, Int.mul_zero, Int.mul_zero] at hsum
    omega
  | isFalse heq =>
    have hlt12 : k₁ < k₂ := Nat.lt_of_le_of_ne hk heq
    let d : Int := (k₂ : Int) - (k₁ : Int)
    have hd_pos : 0 < d := by omega
    let Δ : Int := φ k₂ - φ k₁
    let c : Int := d * φ k₁ - Δ * (k₁ : Int)
    have hpt : ∀ k ≤ N, (d * φ k - (Δ * (k : Int) + c)) * w k ≤ 0 := by
      intro k _
      cases Nat.decLt k k₁ with
      | isTrue hL =>
        have hsec := discreteConvex_secant_mono hφ (Nat.le_of_lt hL) hk
        have hge : d * φ k - (Δ * (k : Int) + c) ≥ 0 := by
          have hid : d * φ k - (Δ * (k : Int) + c) =
              ((k₁ : Int) - (k : Int)) * (φ k₂ - φ k₁) -
              ((k₂ : Int) - (k₁ : Int)) * (φ k₁ - φ k) := by
            dsimp only [d, Δ, c]
            simp only [Int.mul_sub, Int.sub_mul]
            have h1 : (k : Int) * φ k₂ = φ k₂ * (k : Int) := Int.mul_comm _ _
            have h2 : (k : Int) * φ k₁ = φ k₁ * (k : Int) := Int.mul_comm _ _
            have h3 : (k₁ : Int) * φ k₂ = φ k₂ * (k₁ : Int) := Int.mul_comm _ _
            have h4 : (k₁ : Int) * φ k₁ = φ k₁ * (k₁ : Int) := Int.mul_comm _ _
            omega
          omega
        exact Int.mul_nonpos_of_nonneg_of_nonpos hge (hleft k hL)
      | isFalse hnL =>
        cases Nat.decLt k₂ k with
        | isTrue hR =>
          have hsec := discreteConvex_secant_mono hφ hk (Nat.le_of_lt hR)
          have hge : d * φ k - (Δ * (k : Int) + c) ≥ 0 := by
            have hid : d * φ k - (Δ * (k : Int) + c) =
                ((k₂ : Int) - (k₁ : Int)) * (φ k - φ k₂) -
                ((k : Int) - (k₂ : Int)) * (φ k₂ - φ k₁) := by
              dsimp only [d, Δ, c]
              simp only [Int.mul_sub, Int.sub_mul]
              have h1 : (k : Int) * φ k₂ = φ k₂ * (k : Int) := Int.mul_comm _ _
              have h2 : (k : Int) * φ k₁ = φ k₁ * (k : Int) := Int.mul_comm _ _
              have h3 : (k₁ : Int) * φ k₂ = φ k₂ * (k₁ : Int) := Int.mul_comm _ _
              have h4 : (k₁ : Int) * φ k₁ = φ k₁ * (k₁ : Int) := Int.mul_comm _ _
              have h5 : (k₂ : Int) * φ k₂ = φ k₂ * (k₂ : Int) := Int.mul_comm _ _
              have h6 : (k₂ : Int) * φ k₁ = φ k₁ * (k₂ : Int) := Int.mul_comm _ _
              omega
            omega
          exact Int.mul_nonpos_of_nonneg_of_nonpos hge (hright k hR)
        | isFalse hnR =>
          have hk1 : k₁ ≤ k := by omega
          have hk2 : k ≤ k₂ := by omega
          have hsec := discreteConvex_secant_mono hφ hk1 hk2
          have hle : d * φ k - (Δ * (k : Int) + c) ≤ 0 := by
            have hid : d * φ k - (Δ * (k : Int) + c) =
                ((k₂ : Int) - (k : Int)) * (φ k - φ k₁) -
                ((k : Int) - (k₁ : Int)) * (φ k₂ - φ k) := by
              dsimp only [d, Δ, c]
              simp only [Int.mul_sub, Int.sub_mul]
              have h1 : (k : Int) * φ k₂ = φ k₂ * (k : Int) := Int.mul_comm _ _
              have h2 : (k : Int) * φ k₁ = φ k₁ * (k : Int) := Int.mul_comm _ _
              have h3 : (k₁ : Int) * φ k₂ = φ k₂ * (k₁ : Int) := Int.mul_comm _ _
              have h4 : (k₁ : Int) * φ k₁ = φ k₁ * (k₁ : Int) := Int.mul_comm _ _
              have h5 : (k₂ : Int) * φ k₁ = φ k₁ * (k₂ : Int) := Int.mul_comm _ _
              omega
            omega
          exact Int.mul_nonpos_of_nonpos_of_nonneg hle (hmid k hk1 hk2)
    have hsum := sumUpTo_nonpos (fun k => (d * φ k - (Δ * (k : Int) + c)) * w k) N hpt
    have hrew : sumUpTo (fun k => (d * φ k - (Δ * (k : Int) + c)) * w k) N =
        d * sumUpTo (fun k => φ k * w k) N -
        (Δ * sumUpTo (fun k => (k : Int) * w k) N + c * sumUpTo w N) := by
      have hfun : (fun k => (d * φ k - (Δ * (k : Int) + c)) * w k) =
          (fun k => d * (φ k * w k) - (Δ * ((k : Int) * w k) + c * w k)) := by
        funext k
        rw [Int.sub_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc]
      rw [hfun, sumUpTo_sub, sumUpTo_add, sumUpTo_mul_left, sumUpTo_mul_left, sumUpTo_mul_left]
    rw [hrew, hmean, hmass, Int.mul_zero, Int.mul_zero] at hsum
    have hdmul : d * sumUpTo (fun k => φ k * w k) N ≤ 0 := by omega
    cases Int.decLt 0 (sumUpTo (fun k => φ k * w k) N) with
    | isTrue hpos =>
      have hprod : 0 < d * sumUpTo (fun k => φ k * w k) N := Int.mul_pos hd_pos hpos
      omega
    | isFalse hnpos => omega

/-- Signed-index sequence extension (0 for negative indices). -/
def extSeq (q : Nat → Int) (i : Int) : Int :=
  if 0 ≤ i then q i.toNat else 0

/-- Second backward difference `Δ² q(k) = q(k) - 2*q(k-1) + q(k-2)`. -/
def secondBackDiff (q : Nat → Int) (k : Nat) : Int :=
  extSeq q (k : Int) - 2 * extSeq q ((k : Int) - 1) + extSeq q ((k : Int) - 2)

/-- Interval sum of `f` over `{a, a + 1, ..., b}` inclusive (0 if `b < a`). -/
def sumRange (f : Nat → Int) (a b : Nat) : Int :=
  if a ≤ b then sumUpTo (fun j => f (a + j)) (b - a) else 0

/-- Exact Discrete Heat Telescoping Identity:
    `∑_{k=a}^b (q_k - 2 q_{k-1} + q_{k-2}) = (q_b - q_{b-1}) - (q_{a-1} - q_{a-2})`. -/
theorem discrete_heat_telescoping (q : Nat → Int) (a b : Nat) (hab : a ≤ b) :
    sumRange (secondBackDiff q) a b =
      (extSeq q (b : Int) - extSeq q ((b : Int) - 1)) -
      (extSeq q ((a : Int) - 1) - extSeq q ((a : Int) - 2)) := by
  rcases Nat.exists_eq_add_of_le hab with ⟨d, rfl⟩
  have hle : a ≤ a + d := Nat.le_add_right a d
  simp only [sumRange, hle, ↓reduceIte, Nat.add_sub_cancel_left]
  clear hab hle
  induction d with
  | zero =>
    simp [sumUpTo, secondBackDiff]
    omega
  | succ d ih =>
    rw [sumUpTo, ih]
    unfold secondBackDiff
    have h1 : ((a + (d + 1) : Nat) : Int) - 1 = ((a + d : Nat) : Int) := by omega
    have h2 : ((a + (d + 1) : Nat) : Int) - 2 = ((a + d : Nat) : Int) - 1 := by omega
    rw [h1, h2]
    omega

/-- Exact Poisson Discrete Heat Generator Identity:
    Under the Poisson recurrences `λ q_{k-1} = k q_k` and `λ² q_{k-2} = k(k-1) q_k`,
    `q_k (2 λ k - k(k-1) - λ²) = -λ² (q_k - 2 q_{k-1} + q_{k-2})`. -/
theorem discrete_heat_generator_identity (lam k qk qk1 qk2 : Int)
    (h1 : lam * qk1 = k * qk)
    (h2 : lam * lam * qk2 = k * (k - 1) * qk) :
    qk * (2 * lam * k - k * (k - 1) - lam * lam) =
      -(lam * lam) * (qk - 2 * qk1 + qk2) := by
  have e1 : -(lam * lam) * (qk - 2 * qk1 + qk2) =
      -(lam * lam * qk) + 2 * lam * (lam * qk1) - lam * lam * qk2 := by
    rw [Int.mul_add, Int.mul_sub, Int.neg_mul, Int.neg_mul, Int.neg_mul]
    have haux1 : lam * lam * (2 * qk1) = 2 * lam * (lam * qk1) := by
      rw [Int.mul_left_comm (lam * lam) 2 qk1, Int.mul_assoc lam lam qk1, Int.mul_assoc 2 lam (lam * qk1)]
    omega
  rw [e1, h1, h2]
  have e2 : qk * (2 * lam * k - k * (k - 1) - lam * lam) =
      2 * lam * (k * qk) - k * (k - 1) * qk - lam * lam * qk := by
    rw [Int.mul_sub, Int.mul_sub]
    have haux2 : qk * (2 * lam * k) = 2 * lam * (k * qk) := by
      rw [Int.mul_comm qk (2 * lam * k), Int.mul_assoc]
    have haux3 : qk * (k * (k - 1)) = k * (k - 1) * qk := Int.mul_comm _ _
    have haux4 : qk * (lam * lam) = lam * lam * qk := Int.mul_comm _ _
    omega
  omega

end PoissonRenyi

/-
  PoissonRenyi.Certificates
  Pure Lean 4.36.0 (`Init`-only, zero `Classical.choice`) formalization of the
  exact algebraic identities and rational positivity certificates underlying
  Theorems 1, 2, and 3:
    1. Padé rational logarithm derivative numerator identities (L1, L2, L3);
    2. Lower-mode dominance polynomial positivity (Theorem 2);
    3. Case 3a, Case 3b, and Case 4 elementary rational ratio inequalities (Theorem 2);
    4. Exact Abel strict-separation polynomial identities and strict positivity
       of P_3, P_2, P_1, P_0 and the fourth denominator factor on (0, 1/2) (Theorem 3);
    5. Exact ULC(3/2) and ULC(6/13) counterexample verifications (Theorem 1).
-/

namespace PoissonRenyi

private theorem sq_expand_sub (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega

private theorem sq_expand_add (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  omega

private theorem mul_scale_right (a b c : Int) : a * (c * b) = c * (a * b) :=
  Int.mul_left_comm a c b

private theorem mul_scale_both (c d a b : Int) : (c * a) * (d * b) = (c * d) * (a * b) := by
  rw [Int.mul_assoc c a (d * b), Int.mul_left_comm a d b, ← Int.mul_assoc c d (a * b)]

/-- (L1) Exact numerator identity for `d/du [ln(1+u) - u(6+3u)/(6+6u+u^2)]`:
    `(6 + 6u + u^2)^2 - (1 + u) * (36 + 36u + 12u^2) = u^4`. -/
theorem pade_L1_num_identity (u : Int) :
    (6 + 6 * u + u * u) * (6 + 6 * u + u * u) -
      (1 + u) * (36 + 36 * u + 12 * (u * u)) =
      u * u * u * u := by
  have h1 : (6 + 6 * u + u * u) * (6 + 6 * u + u * u) =
      36 + 72 * u + 48 * (u * u) + 12 * (u * (u * u)) + (u * u) * (u * u) := by
    rw [sq_expand_add (6 + 6 * u) (u * u), sq_expand_add 6 (6 * u)]
    have a1 : 6 * (6 * u) = 36 * u := by omega
    have a2 : (6 * u) * (6 * u) = 36 * (u * u) := by
      rw [mul_scale_both 6 6 u u]; omega
    have a3 : (6 + 6 * u) * (u * u) = 6 * (u * u) + 6 * (u * (u * u)) := by
      rw [Int.add_mul, Int.mul_assoc]
    rw [a1, a2, a3]
    omega
  have h2 : (1 + u) * (36 + 36 * u + 12 * (u * u)) =
      36 + 72 * u + 48 * (u * u) + 12 * (u * (u * u)) := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_add]
    have b1 : u * 36 = 36 * u := Int.mul_comm u 36
    have b2 : u * (36 * u) = 36 * (u * u) := mul_scale_right u u 36
    have b3 : u * (12 * (u * u)) = 12 * (u * (u * u)) := mul_scale_right u (u * u) 12
    rw [b1, b2, b3]
    omega
  have h4 : (u * u) * (u * u) = u * u * u * u := by
    rw [← Int.mul_assoc (u * u) u u]
  omega

/-- (L2) Exact numerator identity for `d/du [-u(6-3u)/(6-6u+u^2) - ln(1-u)]`:
    `(6 - 6u + u^2)^2 - (1 - u) * (36 - 36u + 12u^2) = u^4`. -/
theorem pade_L2_num_identity (u : Int) :
    (6 - 6 * u + u * u) * (6 - 6 * u + u * u) -
      (1 - u) * (36 - 36 * u + 12 * (u * u)) =
      u * u * u * u := by
  have h := pade_L1_num_identity (-u)
  have e1 : 6 * (-u) = -(6 * u) := Int.mul_neg 6 u
  have e2 : (-u) * (-u) = u * u := Int.neg_mul_neg u u
  have e3 : 36 * (-u) = -(36 * u) := Int.mul_neg 36 u
  rw [e1, e2, e3] at h
  have s1 : 6 + -(6 * u) = 6 - 6 * u := by omega
  have s2 : 1 + -u = 1 - u := by omega
  have s3 : 36 + -(36 * u) = 36 - 36 * u := by omega
  rw [s1, s2, s3] at h
  have e5 : u * u * (-u) * (-u) = u * u * u * u := by
    rw [Int.mul_assoc (u * u) (-u) (-u), Int.neg_mul_neg u u, ← Int.mul_assoc (u * u) u u]
  rw [e5] at h
  exact h

/-- (L3) Exact numerator identity for `d/dv [2v + 2v^3/(3(1-v^2)) - 2 artanh(v)]`:
    `6(1-v^2)^2 + 6v^2(1-v^2) + 4v^4 - 6(1-v^2) = 4v^4`. -/
theorem pade_L3_num_identity (v : Int) :
    6 * (1 - v * v) * (1 - v * v) + 6 * (v * v) * (1 - v * v) +
      4 * (v * v * v * v) - 6 * (1 - v * v) =
      4 * (v * v * v * v) := by
  let x : Int := v * v
  have h1 : 6 * (1 - x) * (1 - x) = 6 * ((1 - x) * (1 - x)) := Int.mul_assoc 6 (1 - x) (1 - x)
  have h2 : (1 - x) * (1 - x) = 1 - 2 * x + x * x := by
    rw [sq_expand_sub 1 x, Int.one_mul, Int.one_mul]
  have h3 : 6 * x * (1 - x) = 6 * x - 6 * (x * x) := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_assoc]
  change 6 * (1 - x) * (1 - x) + 6 * x * (1 - x) + 4 * (v * v * v * v) - 6 * (1 - x) =
    4 * (v * v * v * v)
  rw [h1, h2, h3]
  omega

/-- Theorem 2 (Lower-Mode Dominance, Certificate C2):
    For every `m : Nat`, the degree-6 Padé numerator polynomial is strictly positive. -/
theorem lower_mode_poly_pos (m : Nat) :
    0 < 2 * m ^ 6 + 36 * m ^ 5 + 262 * m ^ 4 + 980 * m ^ 3 +
        1966 * m ^ 2 + 1972 * m + 752 := by
  omega

/-- Theorem 2 (Case 3a, n >= 4): `((5/4)^4 - 1)^2 > 2`, i.e. `369^2 > 2 * 256^2`. -/
theorem case3a_four_bound : (625 - 256) * (625 - 256) > 2 * (256 * 256) := by
  decide

/-- Theorem 2 (Case 3b neighbor ratio):
    For all `a >= 1` and `m >= 2`, `a^2 * (m^2 - 1) < (a + 1) * (a + 2) * m^2`. -/
theorem case3b_neighbor_ratio (a m : Nat) (ha : 1 ≤ a) (hm : 2 ≤ m) :
    a * a * (m * m - 1) < (a + 1) * (a + 2) * (m * m) := by
  have h1 : a * a < (a + 1) * (a + 2) := by
    have : (a + 1) * (a + 2) = a * a + 3 * a + 2 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      have : a * 2 = 2 * a := Nat.mul_comm a 2
      omega
    omega
  have h2 : m * m - 1 < m * m := by
    have : 4 ≤ m * m := Nat.mul_le_mul hm hm
    omega
  have hm_pos : 0 < m * m := by
    have : 4 ≤ m * m := Nat.mul_le_mul hm hm
    omega
  have h3 : a * a * (m * m - 1) ≤ a * a * (m * m) := Nat.mul_le_mul_left (a * a) (Nat.le_of_lt h2)
  have h4 : a * a * (m * m) < (a + 1) * (a + 2) * (m * m) := Nat.mul_lt_mul_of_pos_right h1 hm_pos
  exact Nat.lt_of_le_of_lt h3 h4

/-- Theorem 2 (Case 4 neighbor ratio): for all `b >= 2`, `(b - 1) * (b + 1) < b^2`. -/
theorem case4_neighbor_ratio (b : Nat) (hb : 2 ≤ b) :
    (b - 1) * (b + 1) < b * b := by
  cases b with
  | zero => omega
  | succ k =>
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    have : k * (k + 1 + 1) + 1 = (k + 1) * (k + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega

/-- Theorem 2 (Case 4, b = 1): for all `n >= 2`, `2 * n * (n + 1) > 2 * n^2`. -/
theorem case4_b1_ratio (n : Nat) (hn : 2 ≤ n) :
    2 * n * (n + 1) > 2 * (n * n) := by
  have : 2 * n * (n + 1) = 2 * (n * n) + 2 * n := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  omega

/-- Theorem 3 (Abel Strict Separation on `(1, sqrt(2))`):
    Exact cleared-denominator positivity of `P_3(p/q)` for `0 < p`. -/
theorem abel_P3_pos (p : Int) (hp : 0 < p) :
    0 < 6 * (p * p) := by
  have hpp : 0 < p * p := Int.mul_pos hp hp
  omega

/-- Theorem 3: Exact decomposition and positivity of `q^3 * P_2(p/q)` for `0 < p`, `2p < q`. -/
theorem abel_P2_pos (p q : Int) (hp : 0 < p) (h2p : 2 * p < q) :
    0 < q * q * q - 3 * p * q * q + 25 * p * p * q - 7 * p * p * p := by
  have hid : q * q * q - 3 * p * q * q + 25 * p * p * q - 7 * p * p * p =
      q * ((q - 2 * p) * (q - 2 * p)) + p * (q * q) + 7 * (p * p) * (3 * q - p) := by
    have e1 : q * ((q - 2 * p) * (q - 2 * p)) =
        q * q * q - 4 * (p * (q * q)) + 4 * (p * p * q) := by
      rw [sq_expand_sub q (2 * p), Int.mul_add, Int.mul_sub]
      have a1 : q * (q * q) = q * q * q := (Int.mul_assoc q q q).symm
      have a2 : q * (2 * (q * (2 * p))) = 4 * (p * (q * q)) := by
        rw [mul_scale_right q (q * (2 * p)) 2, mul_scale_right q p 2,
            mul_scale_right q (q * p) 2,
            Int.mul_comm q p, ← Int.mul_assoc q p q, Int.mul_comm q p, Int.mul_assoc p q q]
        omega
      have a3 : q * ((2 * p) * (2 * p)) = 4 * (p * p * q) := by
        have h22 : (2 * p) * (2 * p) = 4 * (p * p) := by rw [mul_scale_both 2 2 p p]; omega
        rw [h22, mul_scale_right q (p * p) 4, Int.mul_comm q (p * p)]
      rw [a1, a2, a3]
    have e2 : 7 * (p * p) * (3 * q - p) = 21 * (p * p * q) - 7 * (p * p * p) := by
      rw [Int.mul_sub, mul_scale_both 7 3 (p * p) q, Int.mul_assoc 7 (p * p) p]
      omega
    have s1 : 3 * p * q * q = 3 * (p * (q * q)) := by
      rw [Int.mul_assoc 3 p q, Int.mul_assoc 3 (p * q) q, Int.mul_assoc p q q]
    have s2 : 25 * p * p * q = 25 * (p * p * q) := by
      rw [Int.mul_assoc 25 p p, Int.mul_assoc 25 (p * p) q]
    have s3 : 7 * p * p * p = 7 * (p * p * p) := by
      rw [Int.mul_assoc 7 p p, Int.mul_assoc 7 (p * p) p]
    rw [e1, e2, s1, s2, s3]
    omega
  rw [hid]
  have hq : 0 < q := by omega
  have hq2p : 0 < q - 2 * p := by omega
  have h3qp : 0 < 3 * q - p := by omega
  have t1 : 0 < q * ((q - 2 * p) * (q - 2 * p)) := Int.mul_pos hq (Int.mul_pos hq2p hq2p)
  have t2 : 0 < p * (q * q) := Int.mul_pos hp (Int.mul_pos hq hq)
  have t3 : 0 < 7 * (p * p) * (3 * q - p) :=
    Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 7) (Int.mul_pos hp hp)) h3qp
  omega

/-- Theorem 3: Exact decomposition and positivity of `q^4 * P_1(p/q)` for `0 < p`, `2p < q`. -/
theorem abel_P1_pos (p q : Int) (hp : 0 < p) (h2p : 2 * p < q) :
    0 < 3 * (q * q) * (q * q) - 11 * (p * (q * (q * q))) +
        35 * ((p * p) * (q * q)) - 21 * ((p * (p * p)) * q) + 2 * ((p * p) * (p * p)) := by
  have hid :
      3 * (q * q) * (q * q) - 11 * (p * (q * (q * q))) +
      35 * ((p * p) * (q * q)) - 21 * ((p * (p * p)) * q) + 2 * ((p * p) * (p * p)) =
      3 * (q * q) * ((q - 2 * p) * (q - 2 * p)) + p * (q * (q * q)) +
      2 * ((p * p) * (q * q)) + 21 * (p * p) * q * (q - p) + 2 * ((p * p) * (p * p)) := by
    have e1 : 3 * (q * q) * ((q - 2 * p) * (q - 2 * p)) =
        3 * (q * q) * (q * q) - 12 * (p * (q * (q * q))) + 12 * ((p * p) * (q * q)) := by
      rw [sq_expand_sub q (2 * p), Int.mul_add, Int.mul_sub]
      have a2 : 3 * (q * q) * (2 * (q * (2 * p))) = 12 * (p * (q * (q * q))) := by
        rw [mul_scale_both 3 2 (q * q) (q * (2 * p)),
            mul_scale_right q p 2, mul_scale_right (q * q) (q * p) 2,
            ← Int.mul_assoc (3 * 2) 2,
            Int.mul_comm q p, Int.mul_left_comm (q * q) p q,
            Int.mul_comm (q * q) q]
        rfl
      have a3 : 3 * (q * q) * ((2 * p) * (2 * p)) = 12 * ((p * p) * (q * q)) := by
        have h22 : (2 * p) * (2 * p) = 4 * (p * p) := by rw [mul_scale_both 2 2 p p]; omega
        rw [h22, mul_scale_both 3 4 (q * q) (p * p), Int.mul_comm (q * q) (p * p)]
        omega
      rw [a2, a3]
    have e2 : 21 * (p * p) * q * (q - p) =
        21 * ((p * p) * (q * q)) - 21 * ((p * (p * p)) * q) := by
      rw [Int.mul_sub]
      have b1 : 21 * (p * p) * q * q = 21 * ((p * p) * (q * q)) := by
        rw [Int.mul_assoc 21 (p * p) q, Int.mul_assoc 21 ((p * p) * q) q, Int.mul_assoc (p * p) q q]
      have b2 : 21 * (p * p) * q * p = 21 * ((p * (p * p)) * q) := by
        rw [Int.mul_assoc 21 (p * p) q, Int.mul_assoc 21 ((p * p) * q) p,
            Int.mul_assoc (p * p) q p, Int.mul_comm q p, ← Int.mul_assoc (p * p) p q,
            Int.mul_comm (p * p) p]
      rw [b1, b2]
    rw [e1, e2]
    omega
  rw [hid]
  have hq : 0 < q := by omega
  have hq2p : 0 < q - 2 * p := by omega
  have hqp : 0 < q - p := by omega
  have hqq : 0 < q * q := Int.mul_pos hq hq
  have hpp : 0 < p * p := Int.mul_pos hp hp
  have t1 : 0 < 3 * (q * q) * ((q - 2 * p) * (q - 2 * p)) :=
    Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 3) hqq) (Int.mul_pos hq2p hq2p)
  have t2 : 0 < p * (q * (q * q)) := Int.mul_pos hp (Int.mul_pos hq hqq)
  have t3 : 0 < 2 * ((p * p) * (q * q)) :=
    Int.mul_pos (by decide : (0 : Int) < 2) (Int.mul_pos hpp hqq)
  have t4 : 0 < 21 * (p * p) * q * (q - p) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 21) hpp) hq) hqp
  have t5 : 0 < 2 * ((p * p) * (p * p)) :=
    Int.mul_pos (by decide : (0 : Int) < 2) (Int.mul_pos hpp hpp)
  omega

/-- Theorem 3: Exact factorization and positivity of `q^4 * P_0(p/q)` for `0 < p`, `2p < q`. -/
theorem abel_P0_pos (p q : Int) (hp : 0 < p) (h2p : 2 * p < q) :
    0 < 2 * ((q * q) * (q * q)) - 10 * (p * (q * (q * q))) +
        18 * ((p * p) * (q * q)) - 14 * ((p * (p * p)) * q) + 4 * ((p * p) * (p * p)) := by
  have hid :
      2 * ((q * q) * (q * q)) - 10 * (p * (q * (q * q))) +
      18 * ((p * p) * (q * q)) - 14 * ((p * (p * p)) * q) + 4 * ((p * p) * (p * p)) =
      2 * ((q - 2 * p) * ((q - p) * ((q - p) * (q - p)))) := by
    have hcube : (q - p) * ((q - p) * (q - p)) =
        q * (q * q) - 3 * (p * (q * q)) + 3 * ((p * p) * q) - p * (p * p) := by
      rw [sq_expand_sub q p, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
      have a1 : q * (2 * (q * p)) = 2 * (p * (q * q)) := by
        rw [mul_scale_right q (q * p) 2, Int.mul_comm q p,
            Int.mul_left_comm q p q]
      have a2 : q * (p * p) = (p * p) * q := Int.mul_comm q (p * p)
      have a3 : p * (2 * (q * p)) = 2 * ((p * p) * q) := by
        rw [mul_scale_right p (q * p) 2, Int.mul_comm q p, ← Int.mul_assoc p p q]
      rw [a1, a2, a3]
      omega
    have h4 : (q - 2 * p) * ((q - p) * ((q - p) * (q - p))) =
        (q * q) * (q * q) - 5 * (p * (q * (q * q))) +
        9 * ((p * p) * (q * q)) - 7 * ((p * (p * p)) * q) + 2 * ((p * p) * (p * p)) := by
      rw [hcube, Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_sub,
          Int.mul_sub, Int.mul_add, Int.mul_sub]
      have c1 : q * (q * (q * q)) = (q * q) * (q * q) := (Int.mul_assoc q q (q * q)).symm
      have c2 : q * (3 * (p * (q * q))) = 3 * (p * (q * (q * q))) := by
        rw [mul_scale_right q (p * (q * q)) 3, Int.mul_left_comm q p (q * q)]
      have c3 : q * (3 * ((p * p) * q)) = 3 * ((p * p) * (q * q)) := by
        rw [mul_scale_right q ((p * p) * q) 3, Int.mul_comm q ((p * p) * q), Int.mul_assoc (p * p) q q]
      have c4 : q * (p * (p * p)) = (p * (p * p)) * q := Int.mul_comm q (p * (p * p))
      have d1 : (2 * p) * (q * (q * q)) = 2 * (p * (q * (q * q))) := Int.mul_assoc 2 p (q * (q * q))
      have d2 : (2 * p) * (3 * (p * (q * q))) = 6 * ((p * p) * (q * q)) := by
        rw [mul_scale_both 2 3 p (p * (q * q)), ← Int.mul_assoc p p (q * q)]; omega
      have d3 : (2 * p) * (3 * ((p * p) * q)) = 6 * ((p * (p * p)) * q) := by
        rw [mul_scale_both 2 3 p ((p * p) * q), ← Int.mul_assoc p (p * p) q]; omega
      have d4 : (2 * p) * (p * (p * p)) = 2 * ((p * p) * (p * p)) := by
        rw [Int.mul_assoc 2 p (p * (p * p)), ← Int.mul_assoc p p (p * p)]
      rw [c1, c2, c3, c4, d1, d2, d3, d4]
      omega
    rw [h4]
    omega
  rw [hid]
  have hq2p : 0 < q - 2 * p := by omega
  have hqp : 0 < q - p := by omega
  exact Int.mul_pos (by decide : (0 : Int) < 2)
    (Int.mul_pos hq2p (Int.mul_pos hqp (Int.mul_pos hqp hqp)))

/-- Theorem 3: Positivity of `1 - t - t^2` (cleared: `q^2 - p*q - p^2 > 0`) for `0 < p`, `2p < q`. -/
theorem abel_den_factor_pos (p q : Int) (hp : 0 < p) (h2p : 2 * p < q) :
    0 < q * q - p * q - p * p := by
  have hid : 4 * (q * q - p * q - p * p) = (2 * q - p) * (2 * q - p) - 5 * (p * p) := by
    rw [sq_expand_sub (2 * q) p]
    have a1 : (2 * q) * (2 * q) = 4 * (q * q) := by rw [mul_scale_both 2 2 q q]; omega
    have a2 : 2 * ((2 * q) * p) = 4 * (p * q) := by
      rw [Int.mul_assoc 2 q p, mul_scale_right 2 (q * p) 2, Int.mul_comm q p]
      omega
    rw [a1, a2]
    omega
  have hgt : 3 * p < 2 * q - p := by omega
  have hsq : 9 * (p * p) < (2 * q - p) * (2 * q - p) := by
    have h1 : 0 < 3 * p := by omega
    have h2 : (3 * p) * (3 * p) < (2 * q - p) * (2 * q - p) := by
      have ha : (3 * p) * (3 * p) < (3 * p) * (2 * q - p) :=
        Int.mul_lt_mul_of_pos_left hgt h1
      have hb : (3 * p) * (2 * q - p) < (2 * q - p) * (2 * q - p) :=
        Int.mul_lt_mul_of_pos_right hgt (by omega)
      exact Int.lt_trans ha hb
    have h3 : (3 * p) * (3 * p) = 9 * (p * p) := by rw [mul_scale_both 3 3 p p]; omega
    omega
  have hpp : 0 < p * p := Int.mul_pos hp hp
  omega

/-- Theorem 1 (`alpha = infinity`, `lambda = 3/2`):
    Exact verification that `p = (1/6, 1/3, 1/3, 1/6)` (weights `(1, 2, 2, 1)` over `6`)
    has unit mass, mean `3/2`, and satisfies every ULC inequality `k * p_k^2 >= (k+1) * p_{k-1} * p_{k+1}`. -/
theorem ulc_3_2_counterexample :
    (1 + 2 + 2 + 1 = 6) ∧
    (0 * 1 + 1 * 2 + 2 * 2 + 3 * 1 = 9) ∧
    (1 * (2 * 2) ≥ 2 * (1 * 2)) ∧
    (2 * (2 * 2) ≥ 3 * (2 * 1)) := by
  decide

/-- Theorem 1 (`alpha = 2`, `lambda = 6/13`):
    Exact verification that `p = (8/13, 4/13, 1/13)` has unit mass, mean `6/13`,
    satisfies ULC at `k = 1`, and has `sum p_k^2 = 81 / 169`. -/
theorem ulc_6_13_counterexample :
    (8 + 4 + 1 = 13) ∧
    (0 * 8 + 1 * 4 + 2 * 1 = 6) ∧
    (1 * (4 * 4) ≥ 2 * (8 * 1)) ∧
    (8 * 8 + 4 * 4 + 1 * 1 = 81) := by
  decide

end PoissonRenyi

import OMAStatements.S_mo_510784

/-!
# Sharp coordinate amplification for scaled Moore–Penrose solutions

Source: https://mathoverflow.net/questions/510784
Credit: @willtucker42 using Codex

For the minimum-norm solution x and comparison solution y, the reflection 2x − y
has the Euclidean norm of y. A one-row matrix with positive scaling attains the
resulting coordinate bound. The two solutions also give a weighted orthogonality
identity. This allows one coordinate to be dropped from the error estimates.

The upper bound on x is also an instance of S. S. Dragomir's projection inequality
(https://doi.org/10.1017/S0004972715001525).
-/

namespace ScaledInverse

open OMA.S_mo_510784

/-- The Moore–Penrose solution of a consistent system is orthogonal to its difference
from any other solution. -/
theorem orthogonal_of_penrose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin m) ℝ) (hG : IsPenrose A G) (b : Fin m → ℝ)
    (y : Fin n → ℝ) (hy : A.mulVec y = b) :
    ∑ j, (G.mulVec b) j * (y j - (G.mulVec b) j) = 0 := by
  let P := G * A
  let x := G.mulVec b
  have hP : P.transpose = P := hG.2.2.2
  have hPy : P.mulVec y = x := by
    dsimp [P, x]
    rw [← Matrix.mulVec_mulVec, hy]
  have hPx : P.mulVec x = x := by
    dsimp [P, x]
    rw [Matrix.mulVec_mulVec, hG.2.1]
  have hPerp : P.mulVec (y - x) = 0 := by
    rw [Matrix.mulVec_sub, hPy, hPx, sub_self]
  change dotProduct x (y - x) = 0
  calc
    dotProduct x (y - x) = dotProduct (y - x) x := dotProduct_comm _ _
    _ = dotProduct (y - x) (P.transpose.mulVec y) := by rw [hP, hPy]
    _ = dotProduct y (P.mulVec (y - x)) := Matrix.dotProduct_transpose_mulVec P (y - x) y
    _ = 0 := by rw [hPerp, dotProduct_zero]

variable {n : ℕ}

/-- Reflecting `y` across its orthogonal component `x` preserves squared norm. -/
theorem reflection_sum_squares (x y : Fin n → ℝ)
    (h : ∑ j, x j * (y j - x j) = 0) :
    ∑ j, (2 * x j - y j) ^ 2 = ∑ j, y j ^ 2 := by
  calc
    ∑ j, (2 * x j - y j) ^ 2 = ∑ j, (y j ^ 2 - 4 * (x j * (y j - x j))) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j, y j ^ 2 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h]; ring

/-- The two orthogonal components of `y` satisfy the Pythagorean identity. -/
theorem pythagorean_sum_squares (x y : Fin n → ℝ)
    (h : ∑ j, x j * (y j - x j) = 0) :
    ∑ j, y j ^ 2 = (∑ j, x j ^ 2) + ∑ j, (y j - x j) ^ 2 := by
  calc
    ∑ j, y j ^ 2 = ∑ j, (x j ^ 2 + (y j - x j) ^ 2 + 2 * (x j * (y j - x j))) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h]; ring

/-- A bound on every entry of `y` bounds each entry of its reflection. -/
theorem reflected_coordinate_bound (x y : Fin n → ℝ) (M : ℝ)
    (h : ∑ j, x j * (y j - x j) = 0) (hM : ∀ j, |y j| ≤ M) (hM0 : 0 ≤ M)
    (i : Fin n) : |2 * x i - y i| ≤ Real.sqrt (n : ℝ) * M := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hM0)
  calc
    (2 * x i - y i) ^ 2 ≤ ∑ j, (2 * x j - y j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (2 * x j - y j)) (Finset.mem_univ i)
    _ = ∑ j, y j ^ 2 := reflection_sum_squares x y h
    _ ≤ ∑ _j : Fin n, M ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (y j)) hM0).mpr (hM j)
    _ = (Real.sqrt (n : ℝ) * M) ^ 2 := by
      simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Coordinate bound for the orthogonal component of a vector in the cube `[-M,M]ⁿ`. -/
theorem coordinate_bound (x y : Fin n → ℝ) (M : ℝ)
    (h : ∑ j, x j * (y j - x j) = 0) (hM : ∀ j, |y j| ≤ M) (hM0 : 0 ≤ M)
    (i : Fin n) : |x i| ≤ (1 + Real.sqrt (n : ℝ)) / 2 * M := by
  have twice : 2 * |x i| ≤ Real.sqrt (n : ℝ) * M + M := calc
    2 * |x i| = |2 * x i| := by rw [abs_mul]; norm_num
    _ = |(2 * x i - y i) + y i| := by rw [sub_add_cancel]
    _ ≤ |2 * x i - y i| + |y i| := abs_add_le _ _
    _ ≤ _ := add_le_add (reflected_coordinate_bound x y M h hM hM0 i) (hM i)
  linarith only [twice]

/-- Positive diagonal weights and a vanishing weighted sum force a nonpositive summand. -/
private theorem exists_nonpos_coordinate (x y d : Fin n → ℝ) (hd : ∀ j, 0 < d j)
    (hw : ∑ j, d j ^ 2 * y j * (y j - x j) = 0) (i : Fin n) :
    ∃ k, y k * (y k - x k) ≤ 0 := by
  by_contra! h
  have hsum : 0 < ∑ j, d j ^ 2 * y j * (y j - x j) := by
    apply Finset.sum_pos _ ⟨i, Finset.mem_univ _⟩
    intro j _
    rw [mul_assoc]
    exact mul_pos (sq_pos_of_pos (hd j)) (h j)
  linarith

private theorem split_coordinate_squares (f : Fin n → ℝ) (k : Fin n) :
    (∑ j, f j ^ 2) = (∑ j ∈ Finset.univ.erase k, f j ^ 2) + f k ^ 2 :=
  (Finset.sum_erase_add _ _ (Finset.mem_univ k)).symm

private theorem square_sum_without_coordinate (y : Fin n → ℝ) (M : ℝ)
    (hM : ∀ j, |y j| ≤ M) (k : Fin n) :
    ∑ j ∈ Finset.univ.erase k, y j ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * M ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg (y k)).trans (hM k)
  calc
    ∑ j ∈ Finset.univ.erase k, y j ^ 2 ≤ ∑ _j ∈ Finset.univ.erase k, M ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (y j)) hM0).mpr (hM j)
    _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ k)]

private theorem abs_le_sqrt_mul_of_square {t M : ℝ} (m : ℕ) (hM0 : 0 ≤ M)
    (ht : t ^ 2 ≤ (m : ℝ) * M ^ 2) : |t| ≤ Real.sqrt (m : ℝ) * M := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hM0)
  simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] using ht

/-- Positive diagonal weights improve the Euclidean discrepancy estimate by one coordinate. -/
theorem weighted_discrepancy_sq_bound (x y d : Fin n → ℝ) (M : ℝ)
    (ho : ∑ j, x j * (y j - x j) = 0) (hd : ∀ j, 0 < d j)
    (hw : ∑ j, d j ^ 2 * y j * (y j - x j) = 0) (hM : ∀ j, |y j| ≤ M) :
    ∑ j, (y j - x j) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * M ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨k, hk⟩ := exists_nonpos_coordinate x y d hd hw 0
    have hk' : y k ^ 2 ≤ x k ^ 2 := by nlinarith [sq_nonneg (y k - x k)]
    have hx : 0 ≤ ∑ j ∈ Finset.univ.erase k, x j ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hpy := pythagorean_sum_squares x y ho
    rw [split_coordinate_squares y k, split_coordinate_squares x k] at hpy
    linarith only [hpy, hk', hx, square_sum_without_coordinate y M hM k]

/-- Entrywise discrepancy bound under both ordinary and positively weighted orthogonality. -/
theorem weighted_discrepancy_coordinate_bound (x y d : Fin n → ℝ) (M : ℝ)
    (ho : ∑ j, x j * (y j - x j) = 0) (hd : ∀ j, 0 < d j)
    (hw : ∑ j, d j ^ 2 * y j * (y j - x j) = 0) (hM : ∀ j, |y j| ≤ M)
    (i : Fin n) : |y i - x i| ≤ (1 + Real.sqrt ((n - 1 : ℕ) : ℝ)) / 2 * M := by
  obtain ⟨k, hk⟩ := exists_nonpos_coordinate x y d hd hw i
  have hM0 : 0 ≤ M := (abs_nonneg (y i)).trans (hM i)
  let z : Fin n → ℝ := fun j => 2 * x j - y j
  have hnorm : ∑ j, z j ^ 2 = ∑ j, y j ^ 2 := reflection_sum_squares x y ho
  rw [split_coordinate_squares z k, split_coordinate_squares y k] at hnorm
  have htail := square_sum_without_coordinate y M hM k
  by_cases hik : i = k
  · subst i
    have hz : 0 ≤ ∑ j ∈ Finset.univ.erase k, z j ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hloc : (2 * (y k - x k)) ^ 2 ≤ z k ^ 2 - y k ^ 2 := by
      dsimp [z]
      nlinarith only [hk]
    have hs : (2 * (y k - x k)) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * M ^ 2 := by
      linarith only [hloc, hnorm, hz, htail]
    have h := abs_le_sqrt_mul_of_square (n - 1) hM0 hs
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    linarith only [h, hM0]
  · have hk' : y k ^ 2 ≤ z k ^ 2 := by
      dsimp [z]
      nlinarith only [hk, sq_nonneg (y k - x k)]
    have hi : z i ^ 2 ≤ ∑ j ∈ Finset.univ.erase k, z j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (z j))
        (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
    have hs : z i ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * M ^ 2 := by
      linarith only [hi, hnorm, hk', htail]
    have habs := abs_le_sqrt_mul_of_square (n - 1) hM0 hs
    have h : 2 * |y i - x i| ≤ M + Real.sqrt ((n - 1 : ℕ) : ℝ) * M := calc
      2 * |y i - x i| = |2 * (y i - x i)| := by rw [abs_mul]; norm_num
      _ = |y i + (-z i)| := by congr 1; dsimp [z]; ring
      _ ≤ |y i| + |-z i| := abs_add_le _ _
      _ ≤ _ := by rw [abs_neg]; exact add_le_add (hM i) habs
    linarith only [h]

/-- A positive one-row example attains the sharp entrywise factor in every dimension at least two. -/
theorem exists_positive_diagonal_attaining {n : ℕ} (hn : 2 ≤ n) :
    ∃ (d : Fin n → ℝ) (i : Fin n), (∀ j, 0 < d j) ∧
      (∑ j, (d j) ^ 2) * (d i) ^ 2 / (∑ j, (d j) ^ 4) =
        (1 + Real.sqrt (n : ℝ)) / 2 := by
  cases n with
  | zero => omega
  | succ m =>
    let r := Real.sqrt ((m + 1 : ℕ) : ℝ)
    let d : Fin (m + 1) → ℝ := fun j ↦ if j = 0 then Real.sqrt (1 + r) else 1
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hrsq : r ^ 2 = (m : ℝ) + 1 := by
      dsimp only [r]
      rw [Real.sq_sqrt (by positivity)]
      norm_cast
    have hd : ∀ j, 0 < d j := by
      intro j
      by_cases hj : j = 0
      · simp only [d, hj, if_true]
        exact Real.sqrt_pos.mpr (by linarith)
      · simp [d, hj]
    have h2 : (d 0) ^ 2 = 1 + r := by
      simp [d, Real.sq_sqrt (by linarith : 0 ≤ 1 + r)]
    have h4 : (d 0) ^ 4 = (1 + r) ^ 2 := by
      rw [show (d 0) ^ 4 = ((d 0) ^ 2) ^ 2 by ring, h2]
    have hs2 : (∑ j, (d j) ^ 2) = 1 + r + (m : ℝ) := by
      rw [Fin.sum_univ_succ, h2]
      simp [d]
    have hs4 : (∑ j, (d j) ^ 4) = (1 + r) ^ 2 + (m : ℝ) := by
      rw [Fin.sum_univ_succ, h4]
      simp [d]
    have hden : (1 + r) ^ 2 + (m : ℝ) = 2 * (1 + r + (m : ℝ)) := by
      nlinarith only [hrsq]
    refine ⟨d, 0, hd, ?_⟩
    change (∑ j, (d j) ^ 2) * (d 0) ^ 2 / (∑ j, (d j) ^ 4) = (1 + r) / 2
    rw [hs2, h2, hs4, hden]
    apply (div_eq_iff (by positivity : (2 : ℝ) * (1 + r + (m : ℝ)) ≠ 0)).2
    ring

private def singleRow {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin 1) (Fin n) ℝ :=
  Matrix.of fun _ j => v j

private noncomputable def singleRowInverse {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun i _ => v i / ∑ j, (v j) ^ 2

private theorem row_right_inverse {n : ℕ} (v : Fin n → ℝ) (hs : (∑ j, (v j) ^ 2) ≠ 0) :
    singleRow v * singleRowInverse v = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [Matrix.mul_apply, singleRow, singleRowInverse, Matrix.of_apply,
    Matrix.one_apply_eq]
  simp_rw [← mul_div_assoc, ← sq]
  rw [← Finset.sum_div, div_self hs]

private theorem row_penrose {n : ℕ} (v : Fin n → ℝ) (hs : (∑ j, (v j) ^ 2) ≠ 0) :
    IsPenrose (singleRow v) (singleRowInverse v) := by
  have hr := row_right_inverse v hs
  refine ⟨by rw [hr, Matrix.one_mul], by rw [Matrix.mul_assoc, hr, Matrix.mul_one],
    by rw [hr, Matrix.transpose_one], ?_⟩
  ext i j
  simp only [Matrix.transpose_apply, Matrix.mul_apply, singleRow, singleRowInverse,
    Matrix.of_apply, Fin.sum_univ_one]
  ring

private theorem scaled_row {n : ℕ} (d : Fin n → ℝ) :
    singleRow d * Matrix.diagonal d = singleRow (fun j => (d j) ^ 2) := by
  ext i j
  simp [Matrix.mul_diagonal, singleRow, sq]

private theorem row_inverse_apply {n : ℕ} (v : Fin n → ℝ) (b : ℝ) (i : Fin n) :
    (singleRowInverse v).mulVec (fun _ => b) i = b * v i / ∑ j, (v j) ^ 2 := by
  simp only [Matrix.mulVec, dotProduct, singleRowInverse, Matrix.of_apply, Fin.sum_univ_one]
  ring

private theorem square_sum_pos {n : ℕ} {d : Fin n → ℝ} (hd : ∀ j, 0 < d j) (i : Fin n) :
    0 < ∑ j, (d j) ^ 2 := by
  exact (sq_pos_of_pos (hd i)).trans_le
    (Finset.single_le_sum (f := fun j => (d j) ^ 2) (fun j _ => sq_nonneg (d j))
      (Finset.mem_univ i))

private theorem comparison_feasible {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin n → ℝ) (hd : ∀ j, 0 < d j) (H : Matrix (Fin n) (Fin m) ℝ)
    (hr : B * H = 1) (b : Fin m → ℝ) :
    (B * Matrix.diagonal d).mulVec (fun j => H.mulVec b j / d j) = b := by
  have hdiag : (Matrix.diagonal d).mulVec (fun j => H.mulVec b j / d j) = H.mulVec b := by
    funext j
    rw [Matrix.mulVec_diagonal]
    field_simp [(hd j).ne']
  rw [← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_mulVec, hr, Matrix.one_mulVec]

/-- The solution obtained from `B` by undoing the diagonal scaling is perpendicular
to its difference from `(B * diagonal d)⁺ b` for the inner product weighted by `d²`. -/
theorem weighted_orthogonal_of_penrose {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin n → ℝ) (hd : ∀ j, 0 < d j) (G H : Matrix (Fin n) (Fin m) ℝ)
    (hG : IsPenrose (B * Matrix.diagonal d) G) (hH : IsPenrose B H)
    (hr : B * H = 1) (b : Fin m → ℝ) :
    let x := G.mulVec b
    let y := fun j => (H.mulVec b) j / d j
    ∑ j, d j ^ 2 * y j * (y j - x j) = 0 := by
  let D := Matrix.diagonal d
  let A := B * D
  let x := G.mulVec b
  let y := fun j => (H.mulVec b) j / d j
  change ∑ j, d j ^ 2 * y j * (y j - x j) = 0
  have hDy : D.mulVec y = H.mulVec b := by
    ext j
    rw [show (D.mulVec y) j = d j * y j from Matrix.mulVec_diagonal d y j]
    change d j * ((H.mulVec b) j / d j) = (H.mulVec b) j
    field_simp [(hd j).ne']
  have hAy : A.mulVec y = b := by
    change (B * D).mulVec y = b
    rw [← Matrix.mulVec_mulVec, hDy, Matrix.mulVec_mulVec, hr, Matrix.one_mulVec]
  have hAx : A.mulVec x = b := calc
    A.mulVec x = (A * G).mulVec b := Matrix.mulVec_mulVec b A G
    _ = (A * G).mulVec (A.mulVec y) := by rw [hAy]
    _ = (A * G * A).mulVec y := Matrix.mulVec_mulVec y (A * G) A
    _ = b := by rw [show A * G * A = A from hG.1, hAy]
  have hBDx : B.mulVec (D.mulVec x) = b := (Matrix.mulVec_mulVec x B D).trans hAx
  have horth := orthogonal_of_penrose B H hH b (D.mulVec x) hBDx
  have hval (j : Fin n) : (H.mulVec b) j = d j * y j :=
    (congrFun hDy j).symm.trans (Matrix.mulVec_diagonal d y j)
  calc
    _ = -(∑ j, (H.mulVec b) j * ((D.mulVec x) j - (H.mulVec b) j)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hval j, show (D.mulVec x) j = d j * x j from Matrix.mulVec_diagonal d x j]
      ring
    _ = 0 := by rw [horth, neg_zero]

private theorem upper_estimate (n : ℕ) :
    Estimates n ((1 + Real.sqrt (n : ℝ)) / 2) := by
  intro m _ _ B d hd G H hG hH hr b M hMpos x y hM
  have h : ∑ j, x j * (y j - x j) = 0 :=
    orthogonal_of_penrose (B * Matrix.diagonal d) G hG b y (comparison_feasible B d hd H hr b)
  have hw := weighted_orthogonal_of_penrose B d hd G H hG hH hr b
  have hsq := weighted_discrepancy_sq_bound x y d M h hd hw hM
  simp_rw [sub_sq_comm (y _) (x _)] at hsq
  have hp := pythagorean_sum_squares x y h
  simp_rw [sub_sq_comm (y _) (x _)] at hp
  refine ⟨by linarith, hsq, ?_⟩
  intro i
  exact ⟨coordinate_bound x y M h hM hMpos i,
    (abs_sub_comm (x i) (y i)).le.trans (weighted_discrepancy_coordinate_bound x y d M h hd hw hM i)⟩

private theorem lower_estimate {n : ℕ} (hn : 2 ≤ n) {K : ℝ} (hK : Estimates n K) :
    (1 + Real.sqrt (n : ℝ)) / 2 ≤ K := by
  obtain ⟨d, i, hd, hattain⟩ := exists_positive_diagonal_attaining hn
  let w := fun j => (d j) ^ 2
  let t := ∑ j, (d j) ^ 2
  have hpos : 0 < t := square_sum_pos hd i
  have hw : 0 < ∑ j, (w j) ^ 2 := square_sum_pos (fun j => sq_pos_of_pos (hd j)) i
  have hpg : IsPenrose (singleRow d * Matrix.diagonal d) (singleRowInverse w) := by
    rw [scaled_row]
    exact row_penrose w hw.ne'
  have hy (j : Fin n) : (singleRowInverse d).mulVec (fun _ => t) j / d j = 1 := by
    rw [row_inverse_apply]
    change t * d j / t / d j = 1
    field_simp [hpos.ne', (hd j).ne']
  have hbound := hK 1 (by decide) (by omega) (singleRow d) d hd
    (singleRowInverse w) (singleRowInverse d) hpg (row_penrose d hpos.ne')
    (row_right_inverse d hpos.ne') (fun _ => t) 1 (by norm_num) (by
      intro j
      change |(singleRowInverse d).mulVec (fun _ => t) j / d j| ≤ 1
      rw [hy]
      norm_num)
  have hcoord := (hbound.2.2 i).1
  change |(singleRowInverse w).mulVec (fun _ => t) i| ≤ K * 1 at hcoord
  rw [row_inverse_apply, mul_one] at hcoord
  have hsum : (∑ j, (w j) ^ 2) = ∑ j, (d j) ^ 4 := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [w]
    ring
  rw [hsum] at hcoord
  change |(∑ j, (d j) ^ 2) * (d i) ^ 2 / ∑ j, (d j) ^ 4| ≤ K at hcoord
  rw [hattain] at hcoord
  exact (le_abs_self _).trans hcoord

end ScaledInverse

theorem OMA.solution : type_of% @OMA.S_mo_510784.main := by
  intro n hn
  exact ⟨ScaledInverse.upper_estimate n, fun _ h => ScaledInverse.lower_estimate hn h⟩

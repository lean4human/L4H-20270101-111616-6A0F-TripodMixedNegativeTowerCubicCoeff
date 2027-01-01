import Target
import Mathlib.RingTheory.PowerSeries.Basic


private lemma geom_coeff (s : ℤ) (e t : ℕ) :
    PowerSeries.coeff t (tripodGeometric s e) = if e ∣ t then s ^ (t / e) else 0 := by
  simp [tripodGeometric]

private lemma vanish_high (k d : ℕ) (f : PowerSeries ℤ) (h : d < k) :
    PowerSeries.coeff d ((PowerSeries.X : PowerSeries ℤ) ^ k * f) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

private lemma coeff_zero_mul (f g : PowerSeries ℤ) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul]
  simp

private lemma geom_zero (s : ℤ) (e : ℕ) : PowerSeries.coeff 0 (tripodGeometric s e) = 1 := by
  simp [tripodGeometric]

private lemma prod_zero {ι : Type*} (f : ι → PowerSeries ℤ) (t : Finset ι)
    (h : ∀ j ∈ t, PowerSeries.coeff 0 (f j) = 1) :
    PowerSeries.coeff 0 (∏ j ∈ t, f j) = 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, coeff_zero_mul, h x (Finset.mem_insert_self x t),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj)), one_mul]

private lemma expand_mul (d : ℕ) (f g : PowerSeries ℤ) :
    PowerSeries.coeff d (f * g) =
      ∑ i ∈ Finset.range (d + 1), PowerSeries.coeff i f * PowerSeries.coeff (d - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem wishpool_solution : wishpool_target_prop := by
  intro b hb
  unfold tripodCoeff tripodTrunc
  simp only [map_add, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have v02 : PowerSeries.coeff 3
      ((PowerSeries.X : PowerSeries ℤ) ^ (1 * 0 + 2 * 2) *
        (∏ j ∈ Finset.range 0, tripodGeometric (-1) (2 * (j + 1))) *
        (∏ j ∈ Finset.range 2, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (3 + 1), tripodGeometric (-1) (2 * (2 + j) + 1))) = 0 := by
    simp only [mul_assoc]; exact vanish_high _ _ _ (by norm_num)
  have v03 : PowerSeries.coeff 3
      ((PowerSeries.X : PowerSeries ℤ) ^ (1 * 0 + 2 * 3) *
        (∏ j ∈ Finset.range 0, tripodGeometric (-1) (2 * (j + 1))) *
        (∏ j ∈ Finset.range 3, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (3 + 1), tripodGeometric (-1) (2 * (3 + j) + 1))) = 0 := by
    simp only [mul_assoc]; exact vanish_high _ _ _ (by norm_num)
  have v12 : PowerSeries.coeff 3
      ((PowerSeries.X : PowerSeries ℤ) ^ (1 * 1 + 2 * 2) *
        (∏ j ∈ Finset.range 1, tripodGeometric (-1) (2 * (j + 1))) *
        (∏ j ∈ Finset.range 2, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (3 + 1), tripodGeometric (-1) (2 * (1 + 2 + j) + 1))) = 0 := by
    simp only [mul_assoc]; exact vanish_high _ _ _ (by norm_num)
  have v13 : PowerSeries.coeff 3
      ((PowerSeries.X : PowerSeries ℤ) ^ (1 * 1 + 2 * 3) *
        (∏ j ∈ Finset.range 1, tripodGeometric (-1) (2 * (j + 1))) *
        (∏ j ∈ Finset.range 3, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (3 + 1), tripodGeometric (-1) (2 * (1 + 3 + j) + 1))) = 0 := by
    simp only [mul_assoc]; exact vanish_high _ _ _ (by norm_num)
  have v21 : PowerSeries.coeff 3
      ((PowerSeries.X : PowerSeries ℤ) ^ (1 * 2 + 2 * 1) *
        (∏ j ∈ Finset.range 2, tripodGeometric (-1) (2 * (j + 1))) *
        (∏ j ∈ Finset.range 1, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (3 + 1), tripodGeometric (-1) (2 * (2 + 1 + j) + 1))) = 0 := by
    simp only [mul_assoc]; exact vanish_high _ _ _ (by norm_num)
  have v22 : PowerSeries.coeff 3
      ((PowerSeries.X : PowerSeries ℤ) ^ (1 * 2 + 2 * 2) *
        (∏ j ∈ Finset.range 2, tripodGeometric (-1) (2 * (j + 1))) *
        (∏ j ∈ Finset.range 2, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (3 + 1), tripodGeometric (-1) (2 * (2 + 2 + j) + 1))) = 0 := by
    simp only [mul_assoc]; exact vanish_high _ _ _ (by norm_num)
  have v23 : PowerSeries.coeff 3
      ((PowerSeries.X : PowerSeries ℤ) ^ (1 * 2 + 2 * 3) *
        (∏ j ∈ Finset.range 2, tripodGeometric (-1) (2 * (j + 1))) *
        (∏ j ∈ Finset.range 3, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (3 + 1), tripodGeometric (-1) (2 * (2 + 3 + j) + 1))) = 0 := by
    simp only [mul_assoc]; exact vanish_high _ _ _ (by norm_num)
  have v31 : PowerSeries.coeff 3
      ((PowerSeries.X : PowerSeries ℤ) ^ (1 * 3 + 2 * 1) *
        (∏ j ∈ Finset.range 3, tripodGeometric (-1) (2 * (j + 1))) *
        (∏ j ∈ Finset.range 1, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (3 + 1), tripodGeometric (-1) (2 * (3 + 1 + j) + 1))) = 0 := by
    simp only [mul_assoc]; exact vanish_high _ _ _ (by norm_num)
  have v32 : PowerSeries.coeff 3
      ((PowerSeries.X : PowerSeries ℤ) ^ (1 * 3 + 2 * 2) *
        (∏ j ∈ Finset.range 3, tripodGeometric (-1) (2 * (j + 1))) *
        (∏ j ∈ Finset.range 2, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (3 + 1), tripodGeometric (-1) (2 * (3 + 2 + j) + 1))) = 0 := by
    simp only [mul_assoc]; exact vanish_high _ _ _ (by norm_num)
  have v33 : PowerSeries.coeff 3
      ((PowerSeries.X : PowerSeries ℤ) ^ (1 * 3 + 2 * 3) *
        (∏ j ∈ Finset.range 3, tripodGeometric (-1) (2 * (j + 1))) *
        (∏ j ∈ Finset.range 3, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (3 + 1), tripodGeometric (-1) (2 * (3 + 3 + j) + 1))) = 0 := by
    simp only [mul_assoc]; exact vanish_high _ _ _ (by norm_num)
  rw [v02, v03, v12, v13, v21, v22, v23, v31, v32, v33]
  -- (0,0)
  have t00 : PowerSeries.coeff 3
      ((PowerSeries.X : PowerSeries ℤ) ^ (1 * 0 + 2 * 0) *
        (∏ j ∈ Finset.range 0, tripodGeometric (-1) (2 * (j + 1))) *
        (∏ j ∈ Finset.range 0, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (3 + 1), tripodGeometric (-1) (2 * j + 1))) = -2 := by
    simp only [Finset.prod_range_zero, mul_one, Finset.prod_range_succ, one_mul, mul_assoc]
    rw [expand_mul]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, expand_mul, geom_coeff]
    norm_num
  -- (0,1)
  have t01 : PowerSeries.coeff 3
      ((PowerSeries.X : PowerSeries ℤ) ^ (1 * 0 + 2 * 1) *
        (∏ j ∈ Finset.range 0, tripodGeometric (-1) (2 * (j + 1))) *
        (∏ j ∈ Finset.range 1, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (3 + 1), tripodGeometric (-1) (2 * (1 + j) + 1))) = 0 := by
    simp only [Finset.prod_range_zero, mul_one, one_mul, Finset.prod_range_succ, mul_assoc]
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by norm_num)]
    rw [expand_mul]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, expand_mul, geom_coeff]
    norm_num
  -- (1,0)
  have t10 : PowerSeries.coeff 3
      ((PowerSeries.X : PowerSeries ℤ) ^ (1 * 1 + 2 * 0) *
        (∏ j ∈ Finset.range 1, tripodGeometric (-1) (2 * (j + 1))) *
        (∏ j ∈ Finset.range 0, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (3 + 1), tripodGeometric (-1) (2 * (1 + 0 + j) + 1))) = -1 := by
    simp only [Finset.prod_range_zero, mul_one, Finset.prod_range_succ, one_mul, mul_assoc]
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by norm_num)]
    rw [expand_mul]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, expand_mul, geom_coeff]
    norm_num
  -- (1,1)
  have t11 : PowerSeries.coeff 3
      ((PowerSeries.X : PowerSeries ℤ) ^ (1 * 1 + 2 * 1) *
        (∏ j ∈ Finset.range 1, tripodGeometric (-1) (2 * (j + 1))) *
        (∏ j ∈ Finset.range 1, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (3 + 1), tripodGeometric (-1) (2 * (1 + 1 + j) + 1))) = 1 := by
    simp only [mul_assoc]
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by norm_num)]
    simp only [Nat.sub_self]
    rw [coeff_zero_mul, coeff_zero_mul]
    rw [prod_zero, prod_zero, prod_zero]
    · ring
    · intro j _; exact geom_zero _ _
    · intro j _; exact geom_zero _ _
    · intro j _; exact geom_zero _ _
  -- (2,0)
  have t20 : PowerSeries.coeff 3
      ((PowerSeries.X : PowerSeries ℤ) ^ (1 * 2 + 2 * 0) *
        (∏ j ∈ Finset.range 2, tripodGeometric (-1) (2 * (j + 1))) *
        (∏ j ∈ Finset.range 0, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (3 + 1), tripodGeometric (-1) (2 * (2 + 0 + j) + 1))) = 0 := by
    simp only [Finset.prod_range_zero, mul_one, Finset.prod_range_succ, one_mul, mul_assoc]
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by norm_num)]
    rw [expand_mul]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, expand_mul, geom_coeff]
    norm_num
  -- (3,0)
  have t30 : PowerSeries.coeff 3
      ((PowerSeries.X : PowerSeries ℤ) ^ (1 * 3 + 2 * 0) *
        (∏ j ∈ Finset.range 3, tripodGeometric (-1) (2 * (j + 1))) *
        (∏ j ∈ Finset.range 0, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (3 + 1), tripodGeometric (-1) (2 * (3 + 0 + j) + 1))) = 1 := by
    simp only [mul_assoc]
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by norm_num)]
    simp only [Nat.sub_self]
    rw [coeff_zero_mul, coeff_zero_mul]
    rw [prod_zero, prod_zero, prod_zero]
    · ring
    · intro j _; exact geom_zero _ _
    · intro j _; exact geom_zero _ _
    · intro j _; exact geom_zero _ _
  rw [t00, t01, t10, t11, t20, t30]
  ring

/-
  Section 6: the steps of the proofs of Theorems 6.2 and 6.3 (Appendix A) that do not involve the
  Poisson process. They are statements about real numbers, with the heights `y ≥ 0` and horizontal
  offsets of the infinite limit model: at temperature `0`, points `(x, y)` and `(x', y')` are joined
  if `|x - x'| ≤ exp ((y + y') / 2)`, so the points joined to `(x, y)` at height `h` form the
  interval of half-width `exp ((y + h) / 2)` around `x`; at temperature `T > 0`, they are joined with
  probability `(1 + s ^ (1 / T))⁻¹`, `s = |x - x'| * exp (-(y + y') / 2)`.

  Not formalized: the distribution of the typical edge (Mecke equation), the dominance
  probability given the endpoints (independence of Poisson thinnings), the expectations of
  exponential variables and the integral `C_T`, and the limits under dominated convergence.
-/
module

public import Mathlib

@[expose] public section

open MeasureTheory

namespace OllivierBF

/-- `[-a, a] ⊆ [Δ - b, Δ + b]` if and only if `|Δ| + a ≤ b`. -/
lemma Icc_subset_Icc_iff_abs {a b Δ : ℝ} (ha : 0 ≤ a) :
    Set.Icc (-a) a ⊆ Set.Icc (Δ - b) (Δ + b) ↔ |Δ| + a ≤ b := by
  rw [Set.Icc_subset_Icc_iff (show -a ≤ a by linarith)]
  have key : |Δ| + a ≤ b ↔ |Δ| ≤ b - a := by constructor <;> intro h <;> linarith
  rw [key, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- `exp ((a + b) / 2) = exp (a / 2) * exp (b / 2)`. -/
lemma exp_half_add (a b : ℝ) : Real.exp ((a + b) / 2) = Real.exp (a / 2) * Real.exp (b / 2) := by
  rw [← Real.exp_add]; congr 1; ring

/-- Theorem 6.2 (i), the condition: with the lower endpoint at `(0, y)` and the upper one at
`(Δ, y')`, `y ≤ y'`, the points joined to the first are joined to the second at every height
`h ≥ 0` if and only if `|Δ| ≤ exp (y' / 2) - exp (y / 2)`. -/
theorem threshold_dominance_paper {y y' Δ : ℝ} (hyy : y ≤ y') :
    (∀ h : ℝ, 0 ≤ h → Set.Icc (-Real.exp ((y + h) / 2)) (Real.exp ((y + h) / 2)) ⊆
        Set.Icc (Δ - Real.exp ((y' + h) / 2)) (Δ + Real.exp ((y' + h) / 2))) ↔
      |Δ| ≤ Real.exp (y' / 2) - Real.exp (y / 2) := by
  constructor
  · intro H
    have h0 := (Icc_subset_Icc_iff_abs (Real.exp_pos _).le).mp (H 0 le_rfl)
    simp only [add_zero] at h0
    linarith
  · intro hΔ h hh
    rw [Icc_subset_Icc_iff_abs (Real.exp_pos _).le, exp_half_add y h, exp_half_add y' h]
    have hh1 : 1 ≤ Real.exp (h / 2) := Real.one_le_exp (by linarith)
    have hmono : Real.exp (y / 2) ≤ Real.exp (y' / 2) := Real.exp_le_exp.mpr (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hmono) (sub_nonneg.mpr hh1)]

/-- Theorem 6.2 (i), its probability given the heights `0 ≤ y` and `y'`: the offsets that satisfy
the condition form an interval inside the interval of the offsets of joined points, and the ratio of
their lengths is `exp (-(y / 2)) - exp (-(y' / 2))`. -/
theorem dominance_share_paper {y y' : ℝ} (hy : 0 ≤ y) :
    Real.exp (y' / 2) - Real.exp (y / 2) ≤ Real.exp ((y + y') / 2) ∧
      (Real.exp (y' / 2) - Real.exp (y / 2)) / Real.exp ((y + y') / 2) =
        Real.exp (-(y / 2)) - Real.exp (-(y' / 2)) := by
  have h1 : 1 ≤ Real.exp (y / 2) := Real.one_le_exp (by linarith)
  have hA := Real.exp_pos (y / 2)
  have hB := Real.exp_pos (y' / 2)
  rw [exp_half_add y y']
  refine ⟨?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right h1 hB.le]
  · rw [Real.exp_neg, Real.exp_neg]
    field_simp

/-- Theorem 6.2 (i), the value of `c(α)`: with `β = α - 1/2`, the combination
`2 · 4β/(4β + 1) - 4β/(2β + 1)` of the expectations `𝔼 e^{-min/2} = 4β/(4β + 1)` and
`𝔼 e^{-Y/2} = 2β/(2β + 1)` of exponential variables equals `(2α - 1)/(α(4α - 1))`; this is `1/3` at
`α = 3/4` and at `α = 1`. -/
theorem c_closed_form_paper {α : ℝ} (hα : 1 / 2 < α) :
    2 * (4 * (α - 1 / 2) / (4 * (α - 1 / 2) + 1)) - 4 * (α - 1 / 2) / (2 * (α - 1 / 2) + 1) =
      (2 * α - 1) / (α * (4 * α - 1)) ∧
    (2 * (3 / 4 : ℝ) - 1) / (3 / 4 * (4 * (3 / 4) - 1)) = 1 / 3 ∧
    (2 * (1 : ℝ) - 1) / (1 * (4 * 1 - 1)) = 1 / 3 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have h1 : 4 * (α - 1 / 2) + 1 = 4 * α - 1 := by ring
  have h2 : 2 * (α - 1 / 2) + 1 = 2 * α := by ring
  have ha : α ≠ 0 := (show (0 : ℝ) < α by linarith).ne'
  have hb : 4 * α - 1 ≠ 0 := (show (0 : ℝ) < 4 * α - 1 by linarith).ne'
  rw [h1, h2]
  field_simp
  ring

/-- Theorem 6.2 (i), the maximum of `c(α)`: `(2α - 1)/(α(4α - 1)) ≤ 6 - 4√2` for `α > 1/2`, with
equality at `α = (2 + √2)/4`. -/
theorem c_max_paper :
    (∀ α : ℝ, 1 / 2 < α → (2 * α - 1) / (α * (4 * α - 1)) ≤ 6 - 4 * Real.sqrt 2) ∧
    1 / 2 < (2 + Real.sqrt 2) / 4 ∧
    (2 * ((2 + Real.sqrt 2) / 4) - 1) /
        ((2 + Real.sqrt 2) / 4 * (4 * ((2 + Real.sqrt 2) / 4) - 1)) = 6 - 4 * Real.sqrt 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨fun α hα => ?_, by linarith, ?_⟩
  · have hden : 0 < α * (4 * α - 1) := mul_pos (by linarith) (by linarith)
    have key : (6 - 4 * Real.sqrt 2) * (α * (4 * α - 1)) - (2 * α - 1) =
        (24 - 16 * Real.sqrt 2) * (α - (2 + Real.sqrt 2) / 4) ^ 2 := by
      linear_combination (-8 * α + 5 / 2 + Real.sqrt 2) * hs2
    have hc : 0 ≤ 24 - 16 * Real.sqrt 2 := by
      nlinarith [sq_nonneg (Real.sqrt 2 - 3 / 2)]
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg hc (sq_nonneg (α - (2 + Real.sqrt 2) / 4))]
  · have hden : 0 < (2 + Real.sqrt 2) / 4 * (4 * ((2 + Real.sqrt 2) / 4) - 1) := by
      have e : 4 * ((2 + Real.sqrt 2) / 4) - 1 = 1 + Real.sqrt 2 := by ring
      rw [e]; positivity
    rw [div_eq_iff hden.ne']
    linear_combination (Real.sqrt 2 + 3 / 2) * hs2

/-- Theorem 6.2 (iv), the region `Q`: with one endpoint at `(0, y)` and the other at `(Δ, y')`
joined to it, `w = (x_w, y_w)` joined to the first and `z = (x_z, y_z)` joined to the second, every
point `(t, h)` with `|t| ≤ 1` and `h ≥ y + y' + 2 log 3` is joined to the first endpoint, to `w`,
and to `z` (temperature `0`, heights at least `0`). No order of `y` and `y'` is assumed, so this is
the region around either endpoint of the typical edge. -/
theorem region_joined_paper {y y' Δ xw yw xz yz t h : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y')
    (hyw : 0 ≤ yw) (hyz : 0 ≤ yz) (hΔ : |Δ| ≤ Real.exp ((y + y') / 2))
    (hw : |xw| ≤ Real.exp ((y + yw) / 2)) (hz : |xz - Δ| ≤ Real.exp ((y' + yz) / 2))
    (ht : |t| ≤ 1) (hh : y + y' + 2 * Real.log 3 ≤ h) :
    |t| ≤ Real.exp ((y + h) / 2) ∧ |t - xw| ≤ Real.exp ((yw + h) / 2) ∧
      |t - xz| ≤ Real.exp ((yz + h) / 2) := by
  have hH : 3 * (Real.exp (y / 2) * Real.exp (y' / 2)) ≤ Real.exp (h / 2) := by
    have h3 : Real.exp ((y + y') / 2 + Real.log 3) =
        3 * (Real.exp (y / 2) * Real.exp (y' / 2)) := by
      rw [Real.exp_add, Real.exp_log (show (0 : ℝ) < 3 by norm_num), exp_half_add y y']; ring
    rw [← h3]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [exp_half_add y y'] at hΔ
  rw [exp_half_add y yw] at hw
  rw [exp_half_add y' yz] at hz
  rw [exp_half_add y h, exp_half_add yw h, exp_half_add yz h]
  have hA : 1 ≤ Real.exp (y / 2) := Real.one_le_exp (by linarith)
  have hB : 1 ≤ Real.exp (y' / 2) := Real.one_le_exp (by linarith)
  have hW : 1 ≤ Real.exp (yw / 2) := Real.one_le_exp (by linarith)
  have hZ : 1 ≤ Real.exp (yz / 2) := Real.one_le_exp (by linarith)
  set A := Real.exp (y / 2)
  set B := Real.exp (y' / 2)
  set W := Real.exp (yw / 2)
  set Z := Real.exp (yz / 2)
  set H := Real.exp (h / 2)
  obtain ⟨ht1, ht2⟩ := abs_le.mp ht
  obtain ⟨hw1, hw2⟩ := abs_le.mp hw
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  obtain ⟨hΔ1, hΔ2⟩ := abs_le.mp hΔ
  have hAB : 1 ≤ A * B := one_le_mul_of_one_le_of_one_le hA hB
  have hAW : 1 ≤ A * W := one_le_mul_of_one_le_of_one_le hA hW
  have hABZ : 1 ≤ A * B * Z := one_le_mul_of_one_le_of_one_le hAB hZ
  have hH1 : 1 ≤ H := by linarith
  have p1 : 3 * (A * B) * W ≤ H * W := mul_le_mul_of_nonneg_right hH (by linarith)
  have p2 : 3 * (A * B) * Z ≤ H * Z := mul_le_mul_of_nonneg_right hH (by linarith)
  have p3 : A * W * 1 ≤ A * W * B := mul_le_mul_of_nonneg_left hB (by linarith)
  have p4 : A * B * 1 ≤ A * B * Z := mul_le_mul_of_nonneg_left hZ (by linarith)
  have p5 : B * Z * 1 ≤ B * Z * A := mul_le_mul_of_nonneg_left hA (by nlinarith)
  have p6 : 1 ≤ A * H := one_le_mul_of_one_le_of_one_le hA hH1
  refine ⟨le_trans ht p6, ?_, ?_⟩
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> nlinarith

/-- Theorem 6.3 (iii), the three estimates of the proof: for `s ≥ 1`, the connection probability
`1 / (1 + s ^ (1 / T))` is at least `s ^ (-(1 / T)) / 2`; for `M > 0` and `0 < T < 1`,
`∫_M^∞ u ^ (-(1 / T)) du = M ^ (1 - 1 / T) / (1 / T - 1)`; and for `M ≥ 1` and `1/2 ≤ T < 1`,
`M ^ (1 - 1 / T) ≥ M⁻¹`, so the integral is at least `M⁻¹ / (1 / T - 1)`. -/
theorem soft_bound_paper :
    (∀ s T : ℝ, 1 ≤ s → 0 < T → s ^ (-(1 / T)) / 2 ≤ 1 / (1 + s ^ (1 / T))) ∧
    (∀ M T : ℝ, 0 < M → 0 < T → T < 1 →
      ∫ u in Set.Ioi M, u ^ (-(1 / T)) = M ^ (1 - 1 / T) / (1 / T - 1)) ∧
    (∀ M T : ℝ, 1 ≤ M → 1 / 2 ≤ T → T < 1 → M⁻¹ ≤ M ^ (1 - 1 / T)) := by
  refine ⟨fun s T hs hT => ?_, fun M T hM hT hT1 => ?_, fun M T hM hT hT1 => ?_⟩
  · have hone : 1 ≤ s ^ (1 / T) := Real.one_le_rpow hs (le_of_lt (div_pos one_pos hT))
    rw [Real.rpow_neg (show (0 : ℝ) ≤ s by linarith), inv_eq_one_div, div_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · have h1 : 1 < 1 / T := by rw [lt_div_iff₀ hT]; linarith
    have ha : -(1 / T) < -1 := by linarith
    rw [integral_Ioi_rpow_of_lt ha hM]
    have e : -(1 / T) + 1 = 1 - 1 / T := by ring
    rw [e, neg_div, ← div_neg, neg_sub]
  · have hT0 : 0 < T := by linarith
    have h2 : 1 / T ≤ 2 := by rw [div_le_iff₀ hT0]; linarith
    have hexp : (-1 : ℝ) ≤ 1 - 1 / T := by linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le hM hexp
    rwa [Real.rpow_neg_one] at hpow

end OllivierBF

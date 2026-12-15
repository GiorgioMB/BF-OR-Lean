/-
  Theorem 6.3, with the proof of Appendices A.5 and A.8, at temperature `0 < T < 1`, from the same
  two hypotheses as Theorem 6.2 (`hrg_soft_prob`). `Lam α T yv yu d` is the expected number, per
  unit `ν`, of the points joined to an endpoint at height `yv` and not to an endpoint at height `yu`
  at horizontal distance `d`; it depends on the offset only through `d = |Δ|`. At every position of
  the endpoints `0 < Λ < ∞` (`Lam_ge`, `Lam_lt_top`), and the lower bound of `Lam_ge` depends only
  on the heights and tends to `∞` as `T ↑ 1`. The conclusions hold for every law of the offset, and
  (iii) uses only the law of the heights.
-/
module

public import OllivierBF.LimitModel
public import OllivierBF.HyperbolicLimit

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace OllivierBF.LimitModel

/-! ### The connection probability -/

/-- The connection probability at scaled distance `s ≥ 0`: `1 / (1 + s^{1/T})`. -/
noncomputable def q (T s : ℝ) : ℝ := 1 / (1 + s ^ (1 / T))

lemma q_pos {T s : ℝ} (hs : 0 ≤ s) : 0 < q T s :=
  div_pos one_pos (by have := Real.rpow_nonneg hs (1 / T); linarith)

lemma q_le_one {T s : ℝ} (hs : 0 ≤ s) : q T s ≤ 1 := by
  have := Real.rpow_nonneg hs (1 / T)
  unfold q
  rw [div_le_one (by linarith)]; linarith

lemma q_le_half {T s : ℝ} (hT : 0 < T) (hs : 1 ≤ s) : q T s ≤ 1 / 2 := by
  have := Real.one_le_rpow hs (le_of_lt (div_pos one_pos hT))
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- `q T s ≤ 2^{1/T} (1 + s)^{-1/T}`, an integrable bound: `(1 + s)^{1/T} ≤ 2^{1/T} (1 + s^{1/T})`. -/
lemma q_le_bracket {T s : ℝ} (hT : 0 < T) (hs : 0 ≤ s) :
    q T s ≤ 2 ^ (1 / T) * (1 + s) ^ (-(1 / T)) := by
  have hr : 0 < 1 / T := div_pos one_pos hT
  have h1s : 0 < 1 + s := by linarith
  have hsr : 0 ≤ s ^ (1 / T) := Real.rpow_nonneg hs _
  have key : (1 + s) ^ (1 / T) ≤ 2 ^ (1 / T) * (1 + s ^ (1 / T)) := by
    have e : (1 + s) ^ (1 / T) = 2 ^ (1 / T) * ((1 + s) / 2) ^ (1 / T) := by
      rw [← Real.mul_rpow (show (0 : ℝ) ≤ 2 by norm_num) (show 0 ≤ (1 + s) / 2 by linarith)]
      congr 1; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
    rcases le_total s 1 with hs1 | hs1
    · have : ((1 + s) / 2) ^ (1 / T) ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hr.le
      linarith
    · have : ((1 + s) / 2) ^ (1 / T) ≤ s ^ (1 / T) :=
        Real.rpow_le_rpow (by linarith) (by linarith) hr.le
      linarith
  have hpos : 0 < (1 + s) ^ (1 / T) := Real.rpow_pos_of_pos h1s _
  unfold q
  rw [Real.rpow_neg h1s.le, ← div_eq_mul_inv, le_div_iff₀ hpos, one_div_mul_eq_div,
    div_le_iff₀ (show (0 : ℝ) < 1 + s ^ (1 / T) by linarith)]
  exact key

/-! ### The expected numbers `Λ` and `Λ'` -/

/-- `Λ(y_v, y_u, d)`, per unit `ν`: the expected number of the points joined to an endpoint at height
`yv` and offset `0`, and not to an endpoint at height `yu` and offset `-d`. -/
noncomputable def Lam (α T yv yu d : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioi 0, ∫⁻ x, ENNReal.ofReal (α / Real.pi * Real.exp (-α * h) *
    q T (|x| * Real.exp (-((yv + h) / 2))) * (1 - q T (|x + d| * Real.exp (-((yu + h) / 2)))))

lemma measurable_Lam (α T : ℝ) : Measurable fun p : ℝ × ℝ × ℝ => Lam α T p.1 p.2.1 p.2.2 := by
  have hk : Measurable fun z : ((ℝ × ℝ × ℝ) × ℝ) × ℝ => ENNReal.ofReal (α / Real.pi *
      Real.exp (-α * z.1.2) * q T (|z.2| * Real.exp (-((z.1.1.1 + z.1.2) / 2))) *
      (1 - q T (|z.2 + z.1.1.2.2| * Real.exp (-((z.1.1.2.1 + z.1.2) / 2))))) :=
    ENNReal.measurable_ofReal.comp (by unfold q; fun_prop)
  exact (hk.lintegral_prod_right' (ν := volume)).lintegral_prod_right'
    (ν := volume.restrict (Ioi 0))

/-- The lower bound of the proof of Theorem 6.3 (iii): the points of height at most `1` beyond
horizontal distance `M = e^{(y_v + y_u + 1)/2}`, on the side away from the other endpoint, are joined
to the first with probability at least `x^{-1/T}/2` and to the second with probability at most `1/2`. -/
lemma Lam_ge {α T yv yu d : ℝ} (hα : 0 < α) (hT0 : 0 < T) (hT1 : T < 1) (hyv : 0 ≤ yv)
    (hyu : 0 ≤ yu) (hd : 0 ≤ d) :
    ENNReal.ofReal (α / (4 * Real.pi) * Real.exp (-α) *
      (Real.exp ((yv + yu + 1) / 2) ^ (1 - 1 / T) / (1 / T - 1))) ≤ Lam α T yv yu d := by
  have hr : 1 < 1 / T := one_lt_one_div hT0 hT1
  obtain ⟨M, hM⟩ : ∃ M, M = Real.exp ((yv + yu + 1) / 2) := ⟨_, rfl⟩
  rw [← hM]
  have hM1 : 1 ≤ M := by rw [hM]; exact Real.one_le_exp (by linarith)
  have hM0 : 0 < M := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = α / (4 * Real.pi) * Real.exp (-α) := ⟨_, rfl⟩
  rw [← hc]
  have hc0 : 0 ≤ c := by
    rw [hc]; exact (mul_pos (div_pos hα (by positivity)) (Real.exp_pos _)).le
  have htail : ∫⁻ x in Ioi M, ENNReal.ofReal (c * x ^ (-(1 / T))) =
      ENNReal.ofReal (c * (M ^ (1 - 1 / T) / (1 / T - 1))) := by
    have hint : IntegrableOn (fun x : ℝ => c * x ^ (-(1 / T))) (Ioi M) :=
      Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by linarith) hM0) c
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi M)] fun x : ℝ => c * x ^ (-(1 / T)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg hc0 (Real.rpow_nonneg (hM0.trans (Set.mem_Ioi.mp hx)).le _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
      soft_bound_paper.2.1 M T hM0 hT0 hT1]
  have hk : ∀ h ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Ioi M, c * x ^ (-(1 / T)) ≤
      α / Real.pi * Real.exp (-α * h) * q T (|x| * Real.exp (-((yv + h) / 2))) *
        (1 - q T (|x + d| * Real.exp (-((yu + h) / 2)))) := by
    intro h hh x hx
    have hxM : M < x := Set.mem_Ioi.mp hx
    have hx0 : 0 < x := hM0.trans hxM
    have ev : Real.exp ((yv + h) / 2) ≤ M := by
      rw [hM]; exact Real.exp_le_exp.mpr (by linarith [hh.2])
    have eu : Real.exp ((yu + h) / 2) ≤ M := by
      rw [hM]; exact Real.exp_le_exp.mpr (by linarith [hh.2])
    have sv1 : 1 ≤ |x| * Real.exp (-((yv + h) / 2)) := by
      rw [abs_of_pos hx0, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul]
      linarith
    have svx : |x| * Real.exp (-((yv + h) / 2)) ≤ x := by
      rw [abs_of_pos hx0]
      have : Real.exp (-((yv + h) / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hh.1])
      nlinarith
    have su1 : 1 ≤ |x + d| * Real.exp (-((yu + h) / 2)) := by
      rw [abs_of_pos (show 0 < x + d by linarith), Real.exp_neg, ← div_eq_mul_inv,
        le_div_iff₀ (Real.exp_pos _), one_mul]
      linarith
    have hsv0 : 0 < |x| * Real.exp (-((yv + h) / 2)) := by linarith
    have hqv : x ^ (-(1 / T)) / 2 ≤ q T (|x| * Real.exp (-((yv + h) / 2))) := by
      have h1 := soft_bound_paper.1 _ T sv1 hT0
      have h2 : x ^ (-(1 / T)) ≤ (|x| * Real.exp (-((yv + h) / 2))) ^ (-(1 / T)) := by
        rw [Real.rpow_neg hx0.le, Real.rpow_neg hsv0.le, inv_eq_one_div, inv_eq_one_div]
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hsv0 _)
          (Real.rpow_le_rpow hsv0.le svx (div_pos one_pos hT0).le)
      unfold q; linarith
    have hqu : q T (|x + d| * Real.exp (-((yu + h) / 2))) ≤ 1 / 2 := q_le_half hT0 su1
    have hexp : Real.exp (-α) ≤ Real.exp (-α * h) := Real.exp_le_exp.mpr (by nlinarith [hh.2])
    have hp : 0 < α / Real.pi := div_pos hα Real.pi_pos
    have hA : α / Real.pi * Real.exp (-α) ≤ α / Real.pi * Real.exp (-α * h) :=
      mul_le_mul_of_nonneg_left hexp hp.le
    have hB0 : 0 ≤ x ^ (-(1 / T)) / 2 := by
      have := Real.rpow_nonneg hx0.le (-(1 / T)); linarith
    have hQ0 : 0 ≤ q T (|x| * Real.exp (-((yv + h) / 2))) := (q_pos hsv0.le).le
    have hb0 : 0 ≤ α / Real.pi * Real.exp (-α * h) := (mul_pos hp (Real.exp_pos _)).le
    have h3 := mul_le_mul hA hqv hB0 hb0
    calc c * x ^ (-(1 / T)) = α / Real.pi * Real.exp (-α) * (x ^ (-(1 / T)) / 2) * (1 / 2) := by
          rw [hc]; ring
      _ ≤ α / Real.pi * Real.exp (-α * h) * q T (|x| * Real.exp (-((yv + h) / 2))) *
          (1 - q T (|x + d| * Real.exp (-((yu + h) / 2)))) :=
          mul_le_mul h3 (by linarith) (by norm_num) (mul_nonneg hb0 hQ0)
  have hmeas : Measurable fun h : ℝ => ∫⁻ x, ENNReal.ofReal (α / Real.pi * Real.exp (-α * h) *
      q T (|x| * Real.exp (-((yv + h) / 2))) * (1 - q T (|x + d| * Real.exp (-((yu + h) / 2))))) := by
    have hf : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (α / Real.pi * Real.exp (-α * z.1) *
        q T (|z.2| * Real.exp (-((yv + z.1) / 2))) *
        (1 - q T (|z.2 + d| * Real.exp (-((yu + z.1) / 2))))) :=
      ENNReal.measurable_ofReal.comp (by unfold q; fun_prop)
    exact hf.lintegral_prod_right'
  have hinner : ∀ h ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal (c * (M ^ (1 - 1 / T) / (1 / T - 1))) ≤
      ∫⁻ x, ENNReal.ofReal (α / Real.pi * Real.exp (-α * h) *
        q T (|x| * Real.exp (-((yv + h) / 2))) * (1 - q T (|x + d| * Real.exp (-((yu + h) / 2))))) := by
    intro h hh
    have hgm : Measurable fun x : ℝ => ENNReal.ofReal (α / Real.pi * Real.exp (-α * h) *
        q T (|x| * Real.exp (-((yv + h) / 2))) * (1 - q T (|x + d| * Real.exp (-((yu + h) / 2))))) :=
      ENNReal.measurable_ofReal.comp (by unfold q; fun_prop)
    rw [← htail]
    exact (setLIntegral_mono hgm fun x hx => ENNReal.ofReal_le_ofReal (hk h hh x hx)).trans
      (setLIntegral_le_lintegral _ _)
  calc ENNReal.ofReal (c * (M ^ (1 - 1 / T) / (1 / T - 1)))
      = ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (c * (M ^ (1 - 1 / T) / (1 / T - 1))) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    _ ≤ ∫⁻ h in Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (α / Real.pi * Real.exp (-α * h) *
          q T (|x| * Real.exp (-((yv + h) / 2))) * (1 - q T (|x + d| * Real.exp (-((yu + h) / 2))))) :=
        setLIntegral_mono hmeas hinner
    _ ≤ Lam α T yv yu d := lintegral_mono_set Ioc_subset_Ioi_self

/-- `Λ` is finite: `q` is integrable in the offset (`q_le_bracket`), with integral proportional to
`e^{(y_v + h)/2}`, and for `α > 1/2` the law of the heights outweighs it. -/
lemma Lam_lt_top {α T yv yu d : ℝ} (hα : 1 / 2 < α) (hT0 : 0 < T) (hT1 : T < 1) :
    Lam α T yv yu d < ⊤ := by
  have hα0 : 0 < α := by linarith
  have hr : 1 < 1 / T := one_lt_one_div hT0 hT1
  have hfk : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(1 / T))) :=
    integrable_one_add_norm (by rw [Module.finrank_self, Nat.cast_one]; exact hr)
  obtain ⟨K, hK⟩ : ∃ K, K = ∫ t : ℝ, (1 + ‖t‖) ^ (-(1 / T)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]; exact integral_nonneg fun t => Real.rpow_nonneg (by positivity) _
  have hp2 : 0 ≤ (2 : ℝ) ^ (1 / T) := Real.rpow_nonneg (by norm_num) _
  have hinner : ∀ h : ℝ, ∫⁻ x, ENNReal.ofReal (α / Real.pi * Real.exp (-α * h) *
      q T (|x| * Real.exp (-((yv + h) / 2))) * (1 - q T (|x + d| * Real.exp (-((yu + h) / 2))))) ≤
      ENNReal.ofReal (α / Real.pi * 2 ^ (1 / T) * Real.exp (yv / 2) * K *
        Real.exp (-(α - 1 / 2) * h)) := by
    intro h
    obtain ⟨a, ha⟩ : ∃ a, a = Real.exp ((yv + h) / 2) := ⟨_, rfl⟩
    have ha0 : 0 < a := by rw [ha]; exact Real.exp_pos _
    have hp : 0 ≤ α / Real.pi * Real.exp (-α * h) :=
      (mul_pos (div_pos hα0 Real.pi_pos) (Real.exp_pos _)).le
    have hg : Integrable (fun x : ℝ => α / Real.pi * Real.exp (-α * h) * 2 ^ (1 / T) *
        (1 + ‖x / a‖) ^ (-(1 / T))) :=
      (hfk.comp_div ha0.ne').const_mul _
    have hgnn : 0 ≤ᵐ[volume] fun x : ℝ => α / Real.pi * Real.exp (-α * h) * 2 ^ (1 / T) *
        (1 + ‖x / a‖) ^ (-(1 / T)) :=
      Eventually.of_forall fun x =>
        mul_nonneg (mul_nonneg hp hp2) (Real.rpow_nonneg (by positivity) _)
    have hval : ∫ x : ℝ, α / Real.pi * Real.exp (-α * h) * 2 ^ (1 / T) *
        (1 + ‖x / a‖) ^ (-(1 / T)) =
        α / Real.pi * 2 ^ (1 / T) * Real.exp (yv / 2) * K * Real.exp (-(α - 1 / 2) * h) := by
      have e : Real.exp (-α * h) * a = Real.exp (yv / 2) * Real.exp (-(α - 1 / 2) * h) := by
        rw [ha, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [integral_const_mul, Measure.integral_comp_div (fun t : ℝ => (1 + ‖t‖) ^ (-(1 / T))) a,
        ← hK, abs_of_pos ha0, smul_eq_mul]
      calc α / Real.pi * Real.exp (-α * h) * 2 ^ (1 / T) * (a * K)
          = α / Real.pi * 2 ^ (1 / T) * (Real.exp (-α * h) * a) * K := by ring
        _ = α / Real.pi * 2 ^ (1 / T) * Real.exp (yv / 2) * K * Real.exp (-(α - 1 / 2) * h) := by
          rw [e]; ring
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hg hgnn]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    have hs : |x| * Real.exp (-((yv + h) / 2)) = ‖x / a‖ := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ha0, ha, Real.exp_neg]
      exact (div_eq_mul_inv _ _).symm
    have hq1 : q T ‖x / a‖ ≤ 2 ^ (1 / T) * (1 + ‖x / a‖) ^ (-(1 / T)) :=
      q_le_bracket hT0 (norm_nonneg _)
    have hqv0 : 0 ≤ q T ‖x / a‖ := (q_pos (norm_nonneg _)).le
    have hqu1 : 1 - q T (|x + d| * Real.exp (-((yu + h) / 2))) ≤ 1 := by
      have := q_pos (T := T) (by positivity : (0 : ℝ) ≤ |x + d| * Real.exp (-((yu + h) / 2)))
      linarith
    rw [hs]
    calc α / Real.pi * Real.exp (-α * h) * q T ‖x / a‖ *
          (1 - q T (|x + d| * Real.exp (-((yu + h) / 2))))
        ≤ α / Real.pi * Real.exp (-α * h) * q T ‖x / a‖ * 1 :=
          mul_le_mul_of_nonneg_left hqu1 (mul_nonneg hp hqv0)
      _ ≤ α / Real.pi * Real.exp (-α * h) * (2 ^ (1 / T) * (1 + ‖x / a‖) ^ (-(1 / T))) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hq1 hp
      _ = α / Real.pi * Real.exp (-α * h) * 2 ^ (1 / T) * (1 + ‖x / a‖) ^ (-(1 / T)) := by ring
  have hC : 0 ≤ α / Real.pi * 2 ^ (1 / T) * Real.exp (yv / 2) * K :=
    mul_nonneg (mul_nonneg (mul_nonneg (div_pos hα0 Real.pi_pos).le hp2) (Real.exp_pos _).le) hK0
  calc Lam α T yv yu d ≤ ∫⁻ h in Ioi 0, ENNReal.ofReal (α / Real.pi * 2 ^ (1 / T) *
        Real.exp (yv / 2) * K * Real.exp (-(α - 1 / 2) * h)) := lintegral_mono fun h => hinner h
    _ = ENNReal.ofReal (α / Real.pi * 2 ^ (1 / T) * Real.exp (yv / 2) * K / (α - 1 / 2)) :=
        lintegral_exp_Ioi (by linarith) hC
    _ < ⊤ := ENNReal.ofReal_lt_top

/-! ### Theorem 6.3 -/

/-- `Λ` of the typical edge `((L, G), S)`: endpoints at heights `L` and `L + G`, at horizontal distance
`S e^{(2L + G)/2}`. -/
noncomputable def LamE (α T : ℝ) (e : (ℝ × ℝ) × ℝ) : ℝ≥0∞ :=
  Lam α T e.1.1 (e.1.1 + e.1.2) (e.2 * Real.exp ((2 * e.1.1 + e.1.2) / 2))

/-- `Λ'`: the same with the endpoints exchanged. -/
noncomputable def LamE' (α T : ℝ) (e : (ℝ × ℝ) × ℝ) : ℝ≥0∞ :=
  Lam α T (e.1.1 + e.1.2) e.1.1 (e.2 * Real.exp ((2 * e.1.1 + e.1.2) / 2))

lemma measurable_LamE (α T : ℝ) : Measurable (LamE α T) := by
  show Measurable fun e : (ℝ × ℝ) × ℝ =>
    Lam α T e.1.1 (e.1.1 + e.1.2) (e.2 * Real.exp ((2 * e.1.1 + e.1.2) / 2))
  have hk : Measurable fun z : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => ENNReal.ofReal (α / Real.pi *
      Real.exp (-α * z.1.2) * q T (|z.2| * Real.exp (-((z.1.1.1.1 + z.1.2) / 2))) *
      (1 - q T (|z.2 + z.1.1.2 * Real.exp ((2 * z.1.1.1.1 + z.1.1.1.2) / 2)| *
        Real.exp (-((z.1.1.1.1 + z.1.1.1.2 + z.1.2) / 2))))) :=
    ENNReal.measurable_ofReal.comp (by unfold q; fun_prop)
  exact (hk.lintegral_prod_right' (ν := volume)).lintegral_prod_right'
    (ν := volume.restrict (Ioi 0))

lemma measurable_LamE' (α T : ℝ) : Measurable (LamE' α T) := by
  show Measurable fun e : (ℝ × ℝ) × ℝ =>
    Lam α T (e.1.1 + e.1.2) e.1.1 (e.2 * Real.exp ((2 * e.1.1 + e.1.2) / 2))
  have hk : Measurable fun z : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ => ENNReal.ofReal (α / Real.pi *
      Real.exp (-α * z.1.2) * q T (|z.2| * Real.exp (-((z.1.1.1.1 + z.1.1.1.2 + z.1.2) / 2))) *
      (1 - q T (|z.2 + z.1.1.2 * Real.exp ((2 * z.1.1.1.1 + z.1.1.1.2) / 2)| *
        Real.exp (-((z.1.1.1.1 + z.1.2) / 2))))) :=
    ENNReal.measurable_ofReal.comp (by unfold q; fun_prop)
  exact (hk.lintegral_prod_right' (ν := volume)).lintegral_prod_right'
    (ν := volume.restrict (Ioi 0))

/-- `D_T(α, ν)` for a law `μ` of the typical edge: the integral of `dom ν Λ Λ'`. -/
noncomputable def DT (α T ν : ℝ) (μ : Measure ((ℝ × ℝ) × ℝ)) : ℝ :=
  ∫ e, dom ν (LamE α T e).toReal (LamE' α T e).toReal ∂μ

/-- The lower bound of `Lam_ge` for the typical edge, a function of the heights alone. -/
noncomputable def lowerBound (α T : ℝ) (x : ℝ × ℝ) : ℝ :=
  α / (4 * Real.pi) * Real.exp (-α) * (Real.exp ((2 * x.1 + x.2 + 1) / 2) ^ (1 - 1 / T) / (1 / T - 1))

lemma lowerBound_pos {α T : ℝ} (hα : 0 < α) (hT0 : 0 < T) (hT1 : T < 1) (x : ℝ × ℝ) :
    0 < lowerBound α T x := by
  have hr : 1 < 1 / T := one_lt_one_div hT0 hT1
  unfold lowerBound
  exact mul_pos (mul_pos (div_pos hα (by positivity)) (Real.exp_pos _))
    (div_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _) (by linarith))

/-- Theorem 6.3 (i): at every position of the endpoints, both expected numbers are positive and finite. -/
lemma LamE_mem {α T : ℝ} (hα : 1 / 2 < α) (hT0 : 0 < T) (hT1 : T < 1) {e : (ℝ × ℝ) × ℝ}
    (hL : 0 ≤ e.1.1) (hG : 0 ≤ e.1.2) (hS : 0 ≤ e.2) :
    0 < LamE α T e ∧ LamE α T e < ⊤ ∧ 0 < LamE' α T e ∧ LamE' α T e < ⊤ := by
  have hα0 : 0 < α := by linarith
  have hd : 0 ≤ e.2 * Real.exp ((2 * e.1.1 + e.1.2) / 2) := mul_nonneg hS (Real.exp_pos _).le
  have hK : ∀ yv yu : ℝ, 0 < α / (4 * Real.pi) * Real.exp (-α) *
      (Real.exp ((yv + yu + 1) / 2) ^ (1 - 1 / T) / (1 / T - 1)) := by
    intro yv yu
    have hr : 1 < 1 / T := one_lt_one_div hT0 hT1
    exact mul_pos (mul_pos (div_pos hα0 (by positivity)) (Real.exp_pos _))
      (div_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _) (by linarith))
  refine ⟨?_, Lam_lt_top hα hT0 hT1, ?_, Lam_lt_top hα hT0 hT1⟩
  · exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (hK _ _))
      (Lam_ge hα0 hT0 hT1 hL (by linarith) hd)
  · exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (hK _ _))
      (Lam_ge hα0 hT0 hT1 (by linarith) hL hd)

lemma lowerBound_le {α T : ℝ} (hα : 1 / 2 < α) (hT0 : 0 < T) (hT1 : T < 1) {e : (ℝ × ℝ) × ℝ}
    (hL : 0 ≤ e.1.1) (hG : 0 ≤ e.1.2) (hS : 0 ≤ e.2) :
    lowerBound α T e.1 ≤ (LamE α T e).toReal ∧ lowerBound α T e.1 ≤ (LamE' α T e).toReal := by
  have hα0 : 0 < α := by linarith
  have hd : 0 ≤ e.2 * Real.exp ((2 * e.1.1 + e.1.2) / 2) := mul_nonneg hS (Real.exp_pos _).le
  have e1 : Real.exp ((e.1.1 + (e.1.1 + e.1.2) + 1) / 2) = Real.exp ((2 * e.1.1 + e.1.2 + 1) / 2) := by
    congr 1; ring
  have e2 : Real.exp ((e.1.1 + e.1.2 + e.1.1 + 1) / 2) = Real.exp ((2 * e.1.1 + e.1.2 + 1) / 2) := by
    congr 1; ring
  have h1 := Lam_ge hα0 hT0 hT1 hL (show 0 ≤ e.1.1 + e.1.2 by linarith) hd
  have h2 := Lam_ge hα0 hT0 hT1 (show 0 ≤ e.1.1 + e.1.2 by linarith) hL hd
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal (Lam_lt_top hα hT0 hT1).ne).mp h1,
    (ENNReal.ofReal_le_iff_le_toReal (Lam_lt_top hα hT0 hT1).ne).mp h2⟩

/-- The probability that the typical edge is dominated is `D_T(α, ν)`, from the law of the typical
edge (`mecke`) and the dominance probability given its endpoints (`thinning`). -/
theorem hrg_soft_prob {α T : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ((ℝ × ℝ) × ℝ)} {edge : Ω → (ℝ × ℝ) × ℝ} (hedge : Measurable edge)
    {dominated : ℝ → Set Ω} (mecke : P.map edge = μ)
    (thinning : ∀ ν, 0 < ν → (P (dominated ν)).toReal =
      ∫ ω, dom ν (LamE α T (edge ω)).toReal (LamE' α T (edge ω)).toReal ∂P) :
    ∀ ν, 0 < ν → (P (dominated ν)).toReal = DT α T ν μ := by
  intro ν hν
  rw [thinning ν hν, DT, ← mecke, integral_map hedge.aemeasurable
    (measurable_dom ν (measurable_LamE α T).ennreal_toReal
      (measurable_LamE' α T).ennreal_toReal).aestronglyMeasurable]

/-- Theorem 6.3: (i) at every position of the endpoints, both expected numbers are positive and finite;
(ii) for every law of the typical edge with nonnegative heights and offset, `D_T` is non-increasing in
`ν`, tends to `1` as `ν → 0` and to `0` as `ν → ∞`; (iii) for laws whose heights follow
`heights (α - 1/2)`, `D_T → 0` as `T ↑ 1`, for every `ν > 0`. -/
theorem hrg_soft_paper {α : ℝ} (hα : 1 / 2 < α) :
    (∀ T, 0 < T → T < 1 → ∀ e : (ℝ × ℝ) × ℝ, 0 ≤ e.1.1 → 0 ≤ e.1.2 → 0 ≤ e.2 →
      0 < LamE α T e ∧ LamE α T e < ⊤ ∧ 0 < LamE' α T e ∧ LamE' α T e < ⊤) ∧
    (∀ T, 0 < T → T < 1 → ∀ μ : Measure ((ℝ × ℝ) × ℝ), IsProbabilityMeasure μ →
      (∀ᵐ e ∂μ, 0 ≤ e.1.1 ∧ 0 ≤ e.1.2 ∧ 0 ≤ e.2) →
      AntitoneOn (fun ν => DT α T ν μ) (Ioi 0) ∧ Tendsto (fun ν => DT α T ν μ) (𝓝[>] 0) (𝓝 1) ∧
        Tendsto (fun ν => DT α T ν μ) atTop (𝓝 0)) ∧
    (∀ ν, 0 < ν → ∀ μ : ℝ → Measure ((ℝ × ℝ) × ℝ), (∀ T, IsProbabilityMeasure (μ T)) →
      (∀ T, (μ T).map Prod.fst = heights (α - 1 / 2)) → (∀ T, ∀ᵐ e ∂μ T, 0 ≤ e.2) →
      Tendsto (fun T => DT α T ν (μ T)) (𝓝[<] 1) (𝓝 0)) := by
  refine ⟨fun T hT0 hT1 e hL hG hS => LamE_mem hα hT0 hT1 hL hG hS, ?_, ?_⟩
  · intro T hT0 hT1 μ hμ hpos
    have := hμ
    have hmeas : ∀ ν, Measurable fun e : (ℝ × ℝ) × ℝ =>
        dom ν (LamE α T e).toReal (LamE' α T e).toReal := fun ν =>
      measurable_dom ν (measurable_LamE α T).ennreal_toReal (measurable_LamE' α T).ennreal_toReal
    have hbound : ∀ ν, 0 ≤ ν → ∀ e : (ℝ × ℝ) × ℝ,
        |dom ν (LamE α T e).toReal (LamE' α T e).toReal| ≤ 1 := by
      intro ν hν e
      obtain ⟨h0, h1⟩ := dom_mem hν (ENNReal.toReal_nonneg : 0 ≤ (LamE α T e).toReal)
        (ENNReal.toReal_nonneg : 0 ≤ (LamE' α T e).toReal)
      rw [abs_of_nonneg h0]; exact h1
    refine ⟨?_, ?_, ?_⟩
    · intro ν₁ h₁ ν₂ h₂ h12
      have h₁' : 0 ≤ ν₁ := le_of_lt (Set.mem_Ioi.mp h₁)
      have h₂' : 0 ≤ ν₂ := le_of_lt (Set.mem_Ioi.mp h₂)
      exact integral_mono (integrable_of_bounded 1 (hmeas ν₂) (hbound ν₂ h₂'))
        (integrable_of_bounded 1 (hmeas ν₁) (hbound ν₁ h₁')) fun e =>
          dom_antitone ENNReal.toReal_nonneg ENNReal.toReal_nonneg (Set.mem_Ici.mpr h₁')
            (Set.mem_Ici.mpr h₂') h12
    · have h := tendsto_integral_of_bounded (μ := μ) (l := 𝓝[>] (0 : ℝ))
        (F := fun ν e => dom ν (LamE α T e).toReal (LamE' α T e).toReal) (f := fun _ => (1 : ℝ)) 1
        hmeas (eventually_mem_nhdsWithin.mono fun ν hν e =>
          hbound ν (le_of_lt (Set.mem_Ioi.mp hν)) e)
        (Eventually.of_forall fun e => tendsto_dom_zero _ _)
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
      exact h
    · have hlim : ∀ᵐ e ∂μ, Tendsto (fun ν => dom ν (LamE α T e).toReal (LamE' α T e).toReal) atTop
          (𝓝 ((fun _ => (0 : ℝ)) e)) := by
        filter_upwards [hpos] with e he
        obtain ⟨p1, t1, p2, t2⟩ := LamE_mem hα hT0 hT1 he.1 he.2.1 he.2.2
        exact tendsto_dom_atTop (ENNReal.toReal_pos p1.ne' t1.ne) (ENNReal.toReal_pos p2.ne' t2.ne)
      have h := tendsto_integral_of_bounded (μ := μ) (l := atTop)
        (F := fun ν e => dom ν (LamE α T e).toReal (LamE' α T e).toReal) (f := fun _ => (0 : ℝ)) 1
        hmeas ((eventually_ge_atTop 0).mono fun ν hν e => hbound ν hν e) hlim
      simp only [integral_zero] at h
      exact h
  · intro ν hν μ hμ hmarg hS
    have hβ : 0 < α - 1 / 2 := by linarith
    have hα0 : 0 < α := by linarith
    have := isProbabilityMeasure_heights hβ
    -- the lower bound of `Λ` and `Λ'` tends to `∞` as `T ↑ 1`
    have hKlim : ∀ x : ℝ × ℝ, 0 ≤ x.1 → 0 ≤ x.2 →
        Tendsto (fun T => lowerBound α T x) (𝓝[<] 1) atTop := by
      intro x h1 h2
      obtain ⟨M, hM⟩ : ∃ M, M = Real.exp ((2 * x.1 + x.2 + 1) / 2) := ⟨_, rfl⟩
      have hM1 : 1 ≤ M := by rw [hM]; exact Real.one_le_exp (by linarith)
      have hM0 : 0 < M := by linarith
      obtain ⟨c, hc⟩ : ∃ c, c = α / (4 * Real.pi) * Real.exp (-α) := ⟨_, rfl⟩
      have hc0 : 0 < c := by
        rw [hc]; exact mul_pos (div_pos hα0 (by positivity)) (Real.exp_pos _)
      have hsub : Tendsto (fun T : ℝ => 1 - T) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have h : Tendsto (fun T : ℝ => 1 - T) (𝓝 1) (𝓝 (1 - 1)) :=
            tendsto_const_nhds.sub tendsto_id
          rw [sub_self] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with T hT
          exact sub_pos.mpr hT
      have hinv : Tendsto (fun T : ℝ => c * M⁻¹ / 2 * (1 - T)⁻¹) (𝓝[<] 1) atTop :=
        (tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop
          (div_pos (mul_pos hc0 (inv_pos.mpr hM0)) (by norm_num))
      refine tendsto_atTop_mono' _ ?_ hinv
      filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) / 2 < 1 by norm_num)] with T hT
      obtain ⟨hT1, hT2⟩ := hT
      have hT0 : 0 < T := by linarith
      have hpow : M⁻¹ ≤ M ^ (1 - 1 / T) := soft_bound_paper.2.2 M T hM1 hT1.le hT2
      have hden : 0 < 1 / T - 1 := by have := one_lt_one_div hT0 hT2; linarith
      have hden2 : 1 / T - 1 ≤ 2 * (1 - T) := by
        rw [div_sub_one hT0.ne', div_le_iff₀ hT0]
        nlinarith [mul_nonneg (sub_nonneg.mpr hT2.le) (by linarith : (0 : ℝ) ≤ 2 * T - 1)]
      have hinvT : (1 - T)⁻¹ * (1 - T) = 1 := inv_mul_cancel₀ (by linarith)
      have hfac : 0 ≤ M⁻¹ / 2 * (1 - T)⁻¹ :=
        mul_nonneg (div_nonneg (inv_pos.mpr hM0).le (by norm_num)) (inv_pos.mpr (by linarith)).le
      have hM' : M⁻¹ / 2 * (1 - T)⁻¹ * (2 * (1 - T)) = M⁻¹ := by
        rw [show M⁻¹ / 2 * (1 - T)⁻¹ * (2 * (1 - T)) = M⁻¹ * ((1 - T)⁻¹ * (1 - T)) by ring, hinvT,
          mul_one]
      have hin : M⁻¹ / 2 * (1 - T)⁻¹ ≤ M ^ (1 - 1 / T) / (1 / T - 1) := by
        rw [le_div_iff₀ hden]
        linarith [mul_le_mul_of_nonneg_left hden2 hfac]
      show c * M⁻¹ / 2 * (1 - T)⁻¹ ≤ lowerBound α T x
      unfold lowerBound
      rw [← hM, ← hc]
      calc c * M⁻¹ / 2 * (1 - T)⁻¹ = c * (M⁻¹ / 2 * (1 - T)⁻¹) := by ring
        _ ≤ c * (M ^ (1 - 1 / T) / (1 / T - 1)) := mul_le_mul_of_nonneg_left hin hc0.le
    -- `dom ν Λ Λ' ≤ 2 e^{-ν K}` with `K` the lower bound
    have hB : ∀ T, 0 < T → T < 1 → ∀ e : (ℝ × ℝ) × ℝ, 0 ≤ e.1.1 → 0 ≤ e.1.2 → 0 ≤ e.2 →
        dom ν (LamE α T e).toReal (LamE' α T e).toReal ≤
          2 * Real.exp (-(ν * lowerBound α T e.1)) := by
      intro T hT0 hT1 e hL hG hS'
      obtain ⟨b1, b2⟩ := lowerBound_le hα hT0 hT1 hL hG hS'
      have h1 := dom_le_add hν.le (ENNReal.toReal_nonneg : 0 ≤ (LamE α T e).toReal)
        (ENNReal.toReal_nonneg : 0 ≤ (LamE' α T e).toReal)
      have e1 : Real.exp (-(ν * (LamE α T e).toReal)) ≤ Real.exp (-(ν * lowerBound α T e.1)) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left b1 hν.le])
      have e2 : Real.exp (-(ν * (LamE' α T e).toReal)) ≤ Real.exp (-(ν * lowerBound α T e.1)) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left b2 hν.le])
      linarith
    have hmK : ∀ T, Measurable fun x : ℝ × ℝ => 2 * Real.exp (-(ν * lowerBound α T x)) :=
      fun T => by unfold lowerBound; fun_prop
    -- `D_T` is at most the integral of the bound against the law of the heights
    have hupper : ∀ T, 0 < T → T < 1 → DT α T ν (μ T) ≤
        ∫ x, 2 * Real.exp (-(ν * lowerBound α T x)) ∂heights (α - 1 / 2) := by
      intro T hT0 hT1
      have := hμ T
      have hpos : ∀ᵐ e ∂μ T, 0 ≤ e.1.1 ∧ 0 ≤ e.1.2 ∧ 0 ≤ e.2 := by
        have hs : MeasurableSet {x : ℝ × ℝ | 0 < x.1 ∧ 0 < x.2} :=
          (measurableSet_lt measurable_const measurable_fst).inter
            (measurableSet_lt measurable_const measurable_snd)
        have h0 := ae_heights_pos (α - 1 / 2)
        rw [← hmarg T] at h0
        have h1 := (ae_map_iff measurable_fst.aemeasurable hs).mp h0
        filter_upwards [h1, hS T] with e he1 he2 using ⟨he1.1.le, he1.2.le, he2⟩
      have hiD : Integrable (fun e : (ℝ × ℝ) × ℝ =>
          dom ν (LamE α T e).toReal (LamE' α T e).toReal) (μ T) :=
        integrable_of_bounded 1 (measurable_dom ν (measurable_LamE α T).ennreal_toReal
          (measurable_LamE' α T).ennreal_toReal) fun e => by
            obtain ⟨h0, h1⟩ := dom_mem hν.le (ENNReal.toReal_nonneg : 0 ≤ (LamE α T e).toReal)
              (ENNReal.toReal_nonneg : 0 ≤ (LamE' α T e).toReal)
            rw [abs_of_nonneg h0]; exact h1
      have hiK : Integrable (fun e : (ℝ × ℝ) × ℝ =>
          2 * Real.exp (-(ν * lowerBound α T e.1))) (μ T) :=
        integrable_of_bounded 2 ((hmK T).comp measurable_fst) fun e => by
          have hK := lowerBound_pos hα0 hT0 hT1 e.1
          have : Real.exp (-(ν * lowerBound α T e.1)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hν hK])
          show |2 * Real.exp (-(ν * lowerBound α T e.1))| ≤ 2
          rw [abs_of_pos (show (0 : ℝ) < 2 * Real.exp (-(ν * lowerBound α T e.1)) by positivity)]
          linarith
      calc DT α T ν (μ T) = ∫ e, dom ν (LamE α T e).toReal (LamE' α T e).toReal ∂μ T := rfl
        _ ≤ ∫ e, 2 * Real.exp (-(ν * lowerBound α T e.1)) ∂μ T :=
            integral_mono_ae hiD hiK (by
              filter_upwards [hpos] with e he using hB T hT0 hT1 e he.1 he.2.1 he.2.2)
        _ = ∫ x, 2 * Real.exp (-(ν * lowerBound α T x)) ∂heights (α - 1 / 2) := by
            rw [← hmarg T, integral_map measurable_fst.aemeasurable (hmK T).aestronglyMeasurable]
    -- the bound tends to `0` as `T ↑ 1`, by dominated convergence over the heights
    have hlimB : Tendsto (fun T => ∫ x, 2 * Real.exp (-(ν * lowerBound α T x)) ∂heights (α - 1 / 2))
        (𝓝[<] 1) (𝓝 0) := by
      have h := tendsto_integral_of_bounded (μ := heights (α - 1 / 2)) (l := 𝓝[<] (1 : ℝ))
        (F := fun T x => 2 * Real.exp (-(ν * lowerBound α T x))) (f := fun _ => (0 : ℝ)) 2 hmK
        (by
          filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with T hT x
          have hK := lowerBound_pos hα0 hT.1 hT.2 x
          have : Real.exp (-(ν * lowerBound α T x)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hν hK])
          show |2 * Real.exp (-(ν * lowerBound α T x))| ≤ 2
          rw [abs_of_pos (show (0 : ℝ) < 2 * Real.exp (-(ν * lowerBound α T x)) by positivity)]
          linarith)
        (by
          filter_upwards [ae_heights_pos (α - 1 / 2)] with x hx
          have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
            ((hKlim x hx.1.le hx.2.le).const_mul_atTop hν)).const_mul 2
          simpa using h1)
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimB ?_ ?_
    · exact Eventually.of_forall fun T => show (0 : ℝ) ≤ DT α T ν (μ T) by
        have := hμ T
        exact integral_nonneg fun e => (dom_mem hν.le ENNReal.toReal_nonneg ENNReal.toReal_nonneg).1
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with T hT
      exact hupper T hT.1 hT.2

end OllivierBF.LimitModel

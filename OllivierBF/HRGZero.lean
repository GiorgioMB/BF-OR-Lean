/-
  Theorem 6.2, with the proof of Appendices A.5 to A.7, from two hypotheses about the Poisson
  process: `mecke`, that `edge0 (α - 1/2)` is the law of the typical edge, and `thinning`, that the
  probability that the typical edge is dominated is the integral of `dom ν Φ Φ'`. Part (iv) takes
  instead `count`: given the endpoints, the edge is neither dominated nor visibly closed only if the
  region `Q` holds at most two points, which a Poisson number of mean `ν ψ` does with probability
  `atMostTwo (ν ψ)`; `region_joined_paper` and `three_points_paper` are the two steps of that
  implication. `Φ` and `Φ'` integrate over the height the length of one interval outside the other;
  `lens` is the length of their intersection.
-/
module

public import OllivierBF.LimitModel

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace OllivierBF.LimitModel

/-! ### Theorem 6.2 (i): the condition and its probability -/

/-- The condition of Theorem 6.2 (i) for the typical edge `((L, G), V)`: `V ≤ e^{-L/2} (1 - e^{-G/2})`,
that is, `Δ ≤ e^{(L + G)/2} - e^{L/2}` for the offset `Δ = V e^{(2L + G)/2}` (`offset_le_iff`). -/
abbrev Cond (e : (ℝ × ℝ) × ℝ) : Prop :=
  e.2 ≤ Real.exp (-(1 / 2) * e.1.1) * (1 - Real.exp (-(1 / 2) * e.1.2))

lemma measurableSet_cond : MeasurableSet {e : (ℝ × ℝ) × ℝ | Cond e} :=
  measurableSet_le measurable_snd (by fun_prop)

lemma exp_half_le_one {y : ℝ} (hy : 0 ≤ y) : Real.exp (-(1 / 2) * y) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

lemma cond_bound {L G : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G) :
    0 ≤ Real.exp (-(1 / 2) * L) * (1 - Real.exp (-(1 / 2) * G)) ∧
      Real.exp (-(1 / 2) * L) * (1 - Real.exp (-(1 / 2) * G)) ≤ 1 := by
  have a0 := Real.exp_pos (-(1 / 2) * L)
  have a1 := exp_half_le_one hL
  have b0 := Real.exp_pos (-(1 / 2) * G)
  have b1 := exp_half_le_one hG
  exact ⟨mul_nonneg a0.le (by linarith), by nlinarith [mul_pos a0 b0]⟩

/-- Theorem 6.2 (i): under `edge0 β` the condition has probability `4β / ((4β + 1)(2β + 1))`. Given the
heights, it is the length `e^{-L/2} (1 - e^{-G/2})` of an interval of `[0, 1]`; its expectation is a
product of two Laplace transforms of exponential laws. -/
theorem edge0_cond {β : ℝ} (hβ : 0 < β) :
    edge0 β {e | Cond e} = ENNReal.ofReal (4 * β / ((4 * β + 1) * (2 * β + 1))) := by
  have := isProbabilityMeasure_expLaw (show (0 : ℝ) < 2 * β by linarith)
  have := isProbabilityMeasure_expLaw hβ
  have := isProbabilityMeasure_heights hβ
  have slice : ∀ x : ℝ × ℝ, 0 < x.1 → 0 < x.2 → unifLaw (Prod.mk x ⁻¹' {e | Cond e}) =
      ENNReal.ofReal (Real.exp (-(1 / 2) * x.1) * (1 - Real.exp (-(1 / 2) * x.2))) := by
    intro x h1 h2
    obtain ⟨t0, t1⟩ := cond_bound h1.le h2.le
    have hs : Prod.mk x ⁻¹' {e | Cond e} =
        Iic (Real.exp (-(1 / 2) * x.1) * (1 - Real.exp (-(1 / 2) * x.2))) := by
      ext v; simp [Cond]
    have hI : Iic (Real.exp (-(1 / 2) * x.1) * (1 - Real.exp (-(1 / 2) * x.2))) ∩ Icc 0 1 =
        Icc 0 (Real.exp (-(1 / 2) * x.1) * (1 - Real.exp (-(1 / 2) * x.2))) := by
      ext v
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨h, h0, -⟩; exact ⟨h0, h⟩
      · rintro ⟨h0, h⟩; exact ⟨h, h0, h.trans t1⟩
    rw [hs, unifLaw, Measure.restrict_apply measurableSet_Iic, hI, Real.volume_Icc, sub_zero]
  have hae : (fun x => unifLaw (Prod.mk x ⁻¹' {e | Cond e})) =ᵐ[heights β]
      fun x => ENNReal.ofReal (Real.exp (-(1 / 2) * x.1) * (1 - Real.exp (-(1 / 2) * x.2))) := by
    filter_upwards [ae_heights_pos β] with x hx using slice x hx.1 hx.2
  have hint : Integrable (fun x : ℝ × ℝ => Real.exp (-(1 / 2) * x.1) * (1 - Real.exp (-(1 / 2) * x.2)))
      (heights β) := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_heights_pos β] with x hx
    obtain ⟨t0, t1⟩ := cond_bound hx.1.le hx.2.le
    rw [Real.norm_eq_abs, abs_of_nonneg t0]; exact t1
  have hexp : Integrable (fun y : ℝ => Real.exp (-(1 / 2) * y)) (expLaw β) := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_expLaw_pos β] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact exp_half_le_one hy.le
  have hnn : 0 ≤ᵐ[heights β] fun x : ℝ × ℝ =>
      Real.exp (-(1 / 2) * x.1) * (1 - Real.exp (-(1 / 2) * x.2)) := by
    filter_upwards [ae_heights_pos β] with x hx using (cond_bound hx.1.le hx.2.le).1
  rw [edge0, Measure.prod_apply measurableSet_cond, lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [heights, integral_prod_mul (fun L => Real.exp (-(1 / 2) * L)) (fun G => 1 - Real.exp (-(1 / 2) * G)),
    integral_exp_expLaw (r := 2 * β) (s := 1 / 2) (by linarith) (by norm_num),
    integral_sub (integrable_const (1 : ℝ)) hexp, integral_const,
    integral_exp_expLaw (r := β) (s := 1 / 2) hβ (by norm_num)]
  simp only [probReal_univ, smul_eq_mul, mul_one]
  have h1 : 2 * β + 1 / 2 ≠ 0 := (show (0 : ℝ) < 2 * β + 1 / 2 by linarith).ne'
  have h2 : β + 1 / 2 ≠ 0 := (show (0 : ℝ) < β + 1 / 2 by linarith).ne'
  have h3 : 4 * β + 1 ≠ 0 := (show (0 : ℝ) < 4 * β + 1 by linarith).ne'
  have h4 : 2 * β + 1 ≠ 0 := (show (0 : ℝ) < 2 * β + 1 by linarith).ne'
  field_simp
  ring

/-- `4β / ((4β + 1)(2β + 1))` at `β = α - 1/2` is `c(α) = (2α - 1)/(α(4α - 1))`. -/
lemma c_alpha_eq {α : ℝ} (hα : 1 / 2 < α) :
    4 * (α - 1 / 2) / ((4 * (α - 1 / 2) + 1) * (2 * (α - 1 / 2) + 1)) =
      (2 * α - 1) / (α * (4 * α - 1)) := by
  have ha : α ≠ 0 := (show (0 : ℝ) < α by linarith).ne'
  have hb : 4 * α - 1 ≠ 0 := (show (0 : ℝ) < 4 * α - 1 by linarith).ne'
  have h1 : 4 * (α - 1 / 2) + 1 = 4 * α - 1 := by ring
  have h2 : 2 * (α - 1 / 2) + 1 = 2 * α := by ring
  rw [h1, h2]
  field_simp
  ring

/-! ### The expected numbers `Φ` and `Φ'` -/

/-- At height `h`, the points joined to the lower endpoint form `[-a, a]`, `a = e^{(L + h)/2}`, and those
joined to the upper one `[Δ - b, Δ + b]`, `b = e^{(L + G + h)/2}`, `Δ = V e^{(2L + G)/2}`; this is the
length of their intersection. -/
noncomputable def lens (L G V h : ℝ) : ℝ :=
  max 0 (min (Real.exp ((L + h) / 2)) (V * Real.exp ((2 * L + G) / 2) + Real.exp ((L + G + h) / 2)) -
    max (-Real.exp ((L + h) / 2)) (V * Real.exp ((2 * L + G) / 2) - Real.exp ((L + G + h) / 2)))

lemma lens_bounds (L G V h : ℝ) : 0 ≤ lens L G V h ∧ lens L G V h ≤ 2 * Real.exp ((L + h) / 2) := by
  have ha := Real.exp_pos ((L + h) / 2)
  have h1 := min_le_left (Real.exp ((L + h) / 2))
    (V * Real.exp ((2 * L + G) / 2) + Real.exp ((L + G + h) / 2))
  have h2 := le_max_left (-Real.exp ((L + h) / 2))
    (V * Real.exp ((2 * L + G) / 2) - Real.exp ((L + G + h) / 2))
  unfold lens
  exact ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩

/-- The intersection is at most the gap between the right end of `[-a, a]` and the left end of
`[Δ - b, Δ + b]`. -/
lemma lens_le (L G V h : ℝ) :
    lens L G V h ≤ max 0 (Real.exp ((L + h) / 2) -
      (V * Real.exp ((2 * L + G) / 2) - Real.exp ((L + G + h) / 2))) := by
  have h1 := min_le_left (Real.exp ((L + h) / 2))
    (V * Real.exp ((2 * L + G) / 2) + Real.exp ((L + G + h) / 2))
  have h2 := le_max_right (-Real.exp ((L + h) / 2))
    (V * Real.exp ((2 * L + G) / 2) - Real.exp ((L + G + h) / 2))
  unfold lens
  exact max_le_max le_rfl (by linarith)

/-- `Φ` of the typical edge `((L, G), V)`, per unit `ν`: the expected number of the points joined to the
lower endpoint and not to the upper one. -/
noncomputable def phi (α L G V : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioi 0, ENNReal.ofReal (α / Real.pi * Real.exp (-α * h) *
    (2 * Real.exp ((L + h) / 2) - lens L G V h))

/-- `Φ'`: the expected number, per unit `ν`, of the points joined to the upper endpoint and not to the
lower one. -/
noncomputable def phi' (α L G V : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioi 0, ENNReal.ofReal (α / Real.pi * Real.exp (-α * h) *
    (2 * Real.exp ((L + G + h) / 2) - lens L G V h))

/-- `Φ` of a typical edge `e`. -/
noncomputable def Phi (α : ℝ) (e : (ℝ × ℝ) × ℝ) : ℝ≥0∞ := phi α e.1.1 e.1.2 e.2

/-- `Φ'` of a typical edge `e`. -/
noncomputable def Phi' (α : ℝ) (e : (ℝ × ℝ) × ℝ) : ℝ≥0∞ := phi' α e.1.1 e.1.2 e.2

lemma measurable_Phi (α : ℝ) : Measurable (Phi α) := by
  have hf : Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ => ENNReal.ofReal (α / Real.pi *
      Real.exp (-α * p.2) * (2 * Real.exp ((p.1.1.1 + p.2) / 2) - lens p.1.1.1 p.1.1.2 p.1.2 p.2)) :=
    ENNReal.measurable_ofReal.comp (by unfold lens; fun_prop)
  exact hf.lintegral_prod_right'

lemma measurable_Phi' (α : ℝ) : Measurable (Phi' α) := by
  have hf : Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ => ENNReal.ofReal (α / Real.pi *
      Real.exp (-α * p.2) *
      (2 * Real.exp ((p.1.1.1 + p.1.1.2 + p.2) / 2) - lens p.1.1.1 p.1.1.2 p.1.2 p.2)) :=
    ENNReal.measurable_ofReal.comp (by unfold lens; fun_prop)
  exact hf.lintegral_prod_right'

/-- The condition in terms of the offset `Δ = V e^{(2L + G)/2}`. -/
lemma offset_le_iff {L G V : ℝ} :
    V * Real.exp ((2 * L + G) / 2) ≤ Real.exp ((L + G) / 2) - Real.exp (L / 2) ↔
      V ≤ Real.exp (-(1 / 2) * L) * (1 - Real.exp (-(1 / 2) * G)) := by
  have hE := Real.exp_pos ((2 * L + G) / 2)
  have h1 : Real.exp (-(1 / 2) * L) * Real.exp ((2 * L + G) / 2) = Real.exp ((L + G) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(1 / 2) * L) * Real.exp (-(1 / 2) * G) * Real.exp ((2 * L + G) / 2) =
      Real.exp (L / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hD : Real.exp ((L + G) / 2) - Real.exp (L / 2) =
      Real.exp (-(1 / 2) * L) * (1 - Real.exp (-(1 / 2) * G)) * Real.exp ((2 * L + G) / 2) := by
    rw [← h1, ← h2]; ring
  rw [hD]
  exact ⟨fun h => le_of_mul_le_mul_right h hE, fun h => mul_le_mul_of_nonneg_right h hE.le⟩

/-- Under the condition, the interval of the lower endpoint lies in that of the upper one at every
height (`threshold_dominance_paper`), so `Φ = 0`. -/
lemma phi_eq_zero {α L G V : ℝ} (hG : 0 ≤ G) (hV : 0 ≤ V)
    (hc : V ≤ Real.exp (-(1 / 2) * L) * (1 - Real.exp (-(1 / 2) * G))) : phi α L G V = 0 := by
  have hΔ := offset_le_iff.mpr hc
  have key : ∀ h, 0 < h → lens L G V h = 2 * Real.exp ((L + h) / 2) := by
    intro h hh
    have ea : Real.exp ((L + h) / 2) = Real.exp (h / 2) * Real.exp (L / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have eb : Real.exp ((L + G + h) / 2) = Real.exp (h / 2) * Real.exp ((L + G) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : 1 ≤ Real.exp (h / 2) := Real.one_le_exp (by linarith)
    have hmono : Real.exp (L / 2) ≤ Real.exp ((L + G) / 2) := Real.exp_le_exp.mpr (by linarith)
    have hV0 : 0 ≤ V * Real.exp ((2 * L + G) / 2) := mul_nonneg hV (Real.exp_pos _).le
    have hgap : V * Real.exp ((2 * L + G) / 2) ≤
        Real.exp ((L + G + h) / 2) - Real.exp ((L + h) / 2) := by
      rw [ea, eb]; nlinarith [mul_nonneg (sub_nonneg.mpr hmono) (sub_nonneg.mpr h1)]
    have hab : Real.exp ((L + h) / 2) ≤ Real.exp ((L + G + h) / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have ha := Real.exp_pos ((L + h) / 2)
    unfold lens
    rw [min_eq_left (show Real.exp ((L + h) / 2) ≤
          V * Real.exp ((2 * L + G) / 2) + Real.exp ((L + G + h) / 2) by linarith),
      max_eq_left (show V * Real.exp ((2 * L + G) / 2) - Real.exp ((L + G + h) / 2) ≤
          -Real.exp ((L + h) / 2) by linarith),
      max_eq_right (show (0 : ℝ) ≤ Real.exp ((L + h) / 2) - -Real.exp ((L + h) / 2) by linarith)]
    ring
  have hae : (fun h => ENNReal.ofReal (α / Real.pi * Real.exp (-α * h) *
      (2 * Real.exp ((L + h) / 2) - lens L G V h))) =ᵐ[volume.restrict (Ioi 0)] fun _ => 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
    rw [key h hh, sub_self, mul_zero, ENNReal.ofReal_zero]
  rw [phi, lintegral_congr_ae hae, lintegral_zero]

/-- Without the condition, the interval of the lower endpoint sticks out of that of the upper one at
every height up to some `h₀ > 0`, by at least `min 2 (δ/2)`, so `Φ > 0`. -/
lemma phi_pos {α L G V : ℝ} (hα : 0 < α) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hc : ¬V ≤ Real.exp (-(1 / 2) * L) * (1 - Real.exp (-(1 / 2) * G))) : 0 < phi α L G V := by
  obtain ⟨D, hD⟩ : ∃ D, D = Real.exp ((L + G) / 2) - Real.exp (L / 2) := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = V * Real.exp ((2 * L + G) / 2) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  have hgt : D < Δ := by rw [hD, hΔ]; exact not_le.mp fun h => hc (offset_le_iff.mp h)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Δ - D := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by linarith
  obtain ⟨f, hf⟩ : ∃ f, f = δ / (2 * (D + 1)) := ⟨_, rfl⟩
  have hf0 : 0 < f := by rw [hf]; exact div_pos hδ0 (by linarith)
  have hDf : D * f ≤ δ / 2 := by
    rw [hf, mul_div_assoc', div_le_iff₀ (show (0 : ℝ) < 2 * (D + 1) by linarith)]
    nlinarith
  obtain ⟨h₀, hh₀⟩ : ∃ h₀, h₀ = 2 * Real.log (1 + f) := ⟨_, rfl⟩
  have hh₀0 : 0 < h₀ := by
    rw [hh₀]; have := Real.log_pos (show 1 < 1 + f by linarith); linarith
  have hexp₀ : Real.exp (h₀ / 2) = 1 + f := by
    rw [hh₀, show 2 * Real.log (1 + f) / 2 = Real.log (1 + f) by ring, Real.exp_log (by linarith)]
  have hp : 0 < α / Real.pi := div_pos hα Real.pi_pos
  have hpoint : ∀ h ∈ Ioc (0 : ℝ) h₀, α / Real.pi * Real.exp (-α * h₀) * min 2 (δ / 2) ≤
      α / Real.pi * Real.exp (-α * h) * (2 * Real.exp ((L + h) / 2) - lens L G V h) := by
    intro h hh
    have ea : Real.exp ((L + h) / 2) = Real.exp (h / 2) * Real.exp (L / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have eb : Real.exp ((L + G + h) / 2) = Real.exp (h / 2) * Real.exp ((L + G) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hu : Real.exp (h / 2) ≤ 1 + f := by
      rw [← hexp₀]; exact Real.exp_le_exp.mpr (by linarith [hh.2])
    have huD : Real.exp (h / 2) * D ≤ (1 + f) * D := mul_le_mul_of_nonneg_right hu hD0
    have hba : Real.exp ((L + G + h) / 2) - Real.exp ((L + h) / 2) = Real.exp (h / 2) * D := by
      rw [ea, eb, hD]; ring
    have ha1 : 1 ≤ Real.exp ((L + h) / 2) := Real.one_le_exp (by linarith [hh.1])
    have hgap : δ / 2 ≤ Real.exp ((L + h) / 2) + V * Real.exp ((2 * L + G) / 2) -
        Real.exp ((L + G + h) / 2) := by
      linarith [hba, huD, hDf, hδ, hΔ]
    have hl := lens_le L G V h
    have hlow : min 2 (δ / 2) ≤ 2 * Real.exp ((L + h) / 2) - lens L G V h := by
      rcases le_total (Real.exp ((L + h) / 2) - (V * Real.exp ((2 * L + G) / 2) -
          Real.exp ((L + G + h) / 2))) 0 with hneg | hpos
      · rw [max_eq_left hneg] at hl
        have := min_le_left 2 (δ / 2); linarith
      · rw [max_eq_right hpos] at hl
        have := min_le_right 2 (δ / 2); linarith
    have hmono : α / Real.pi * Real.exp (-α * h₀) ≤ α / Real.pi * Real.exp (-α * h) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hh.2])) hp.le
    have hmin : 0 ≤ min 2 (δ / 2) := le_min (by norm_num) (by linarith)
    calc α / Real.pi * Real.exp (-α * h₀) * min 2 (δ / 2)
        ≤ α / Real.pi * Real.exp (-α * h) * min 2 (δ / 2) := mul_le_mul_of_nonneg_right hmono hmin
      _ ≤ α / Real.pi * Real.exp (-α * h) * (2 * Real.exp ((L + h) / 2) - lens L G V h) :=
          mul_le_mul_of_nonneg_left hlow (mul_pos hp (Real.exp_pos _)).le
  have hF : Measurable fun h : ℝ => ENNReal.ofReal (α / Real.pi * Real.exp (-α * h) *
      (2 * Real.exp ((L + h) / 2) - lens L G V h)) :=
    ENNReal.measurable_ofReal.comp (by unfold lens; fun_prop)
  have hc₀ : 0 < α / Real.pi * Real.exp (-α * h₀) * min 2 (δ / 2) :=
    mul_pos (mul_pos hp (Real.exp_pos _)) (lt_min (by norm_num) (by linarith))
  calc (0 : ℝ≥0∞)
      < ENNReal.ofReal (α / Real.pi * Real.exp (-α * h₀) * min 2 (δ / 2) * h₀) :=
        ENNReal.ofReal_pos.mpr (mul_pos hc₀ hh₀0)
    _ = ∫⁻ _ in Ioc (0 : ℝ) h₀, ENNReal.ofReal (α / Real.pi * Real.exp (-α * h₀) * min 2 (δ / 2)) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul hc₀.le]
    _ ≤ ∫⁻ h in Ioc (0 : ℝ) h₀, ENNReal.ofReal (α / Real.pi * Real.exp (-α * h) *
          (2 * Real.exp ((L + h) / 2) - lens L G V h)) :=
        setLIntegral_mono hF fun h hh => ENNReal.ofReal_le_ofReal (hpoint h hh)
    _ ≤ phi α L G V := lintegral_mono_set Ioc_subset_Ioi_self

/-- The interval of the upper endpoint is longer at every height, so `Φ' > 0` when `G > 0`. -/
lemma phi'_pos {α L G V : ℝ} (hα : 0 < α) (hL : 0 ≤ L) (hG : 0 < G) : 0 < phi' α L G V := by
  have hg : 0 < Real.exp (G / 2) - 1 := by
    have := Real.add_one_le_exp (G / 2); linarith
  have hp : 0 < α / Real.pi := div_pos hα Real.pi_pos
  have hpoint : ∀ h ∈ Ioc (0 : ℝ) 1, α / Real.pi * Real.exp (-α) * (2 * (Real.exp (G / 2) - 1)) ≤
      α / Real.pi * Real.exp (-α * h) * (2 * Real.exp ((L + G + h) / 2) - lens L G V h) := by
    intro h hh
    have hl := (lens_bounds L G V h).2
    have eb : Real.exp ((L + G + h) / 2) = Real.exp ((L + h) / 2) * Real.exp (G / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have ha1 : 1 ≤ Real.exp ((L + h) / 2) := Real.one_le_exp (by linarith [hh.1])
    have hgap : 2 * (Real.exp (G / 2) - 1) ≤ 2 * Real.exp ((L + G + h) / 2) - lens L G V h := by
      rw [eb]; nlinarith [mul_le_mul_of_nonneg_right ha1 hg.le]
    have hmono : α / Real.pi * Real.exp (-α) ≤ α / Real.pi * Real.exp (-α * h) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hh.2])) hp.le
    calc α / Real.pi * Real.exp (-α) * (2 * (Real.exp (G / 2) - 1))
        ≤ α / Real.pi * Real.exp (-α * h) * (2 * (Real.exp (G / 2) - 1)) :=
          mul_le_mul_of_nonneg_right hmono (by linarith)
      _ ≤ α / Real.pi * Real.exp (-α * h) * (2 * Real.exp ((L + G + h) / 2) - lens L G V h) :=
          mul_le_mul_of_nonneg_left hgap (mul_pos hp (Real.exp_pos _)).le
  have hF : Measurable fun h : ℝ => ENNReal.ofReal (α / Real.pi * Real.exp (-α * h) *
      (2 * Real.exp ((L + G + h) / 2) - lens L G V h)) :=
    ENNReal.measurable_ofReal.comp (by unfold lens; fun_prop)
  have hc₁ : 0 < α / Real.pi * Real.exp (-α) * (2 * (Real.exp (G / 2) - 1)) :=
    mul_pos (mul_pos hp (Real.exp_pos _)) (by linarith)
  calc (0 : ℝ≥0∞)
      < ENNReal.ofReal (α / Real.pi * Real.exp (-α) * (2 * (Real.exp (G / 2) - 1)) * 1) := by
        rw [mul_one]; exact ENNReal.ofReal_pos.mpr hc₁
    _ = ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (α / Real.pi * Real.exp (-α) *
          (2 * (Real.exp (G / 2) - 1))) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul hc₁.le]
    _ ≤ ∫⁻ h in Ioc (0 : ℝ) 1, ENNReal.ofReal (α / Real.pi * Real.exp (-α * h) *
          (2 * Real.exp ((L + G + h) / 2) - lens L G V h)) :=
        setLIntegral_mono hF fun h hh => ENNReal.ofReal_le_ofReal (hpoint h hh)
    _ ≤ phi' α L G V := lintegral_mono_set Ioc_subset_Ioi_self

/-- `Φ` is finite: the interval of the lower endpoint has length `2 e^{(L + h)/2}`. -/
lemma phi_lt_top {α L G V : ℝ} (hα : 1 / 2 < α) : phi α L G V < ⊤ := by
  have hα0 : 0 < α := by linarith
  have hC : 0 ≤ 2 * α / Real.pi * Real.exp (L / 2) :=
    mul_nonneg (div_nonneg (by linarith) Real.pi_pos.le) (Real.exp_pos _).le
  refine lt_of_le_of_lt (lintegral_mono (g := fun h => ENNReal.ofReal (2 * α / Real.pi *
    Real.exp (L / 2) * Real.exp (-(α - 1 / 2) * h))) fun h => ENNReal.ofReal_le_ofReal ?_) ?_
  · have e1 : Real.exp (-α * h) * Real.exp ((L + h) / 2) =
        Real.exp (L / 2) * Real.exp (-(α - 1 / 2) * h) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hl := (lens_bounds L G V h).1
    have hp : 0 ≤ α / Real.pi * Real.exp (-α * h) :=
      (mul_pos (div_pos hα0 Real.pi_pos) (Real.exp_pos _)).le
    calc α / Real.pi * Real.exp (-α * h) * (2 * Real.exp ((L + h) / 2) - lens L G V h)
        ≤ α / Real.pi * Real.exp (-α * h) * (2 * Real.exp ((L + h) / 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hp
      _ = 2 * α / Real.pi * (Real.exp (-α * h) * Real.exp ((L + h) / 2)) := by ring
      _ = 2 * α / Real.pi * Real.exp (L / 2) * Real.exp (-(α - 1 / 2) * h) := by rw [e1]; ring
  · rw [lintegral_exp_Ioi (C := 2 * α / Real.pi * Real.exp (L / 2)) (k := α - 1 / 2) (by linarith) hC]
    exact ENNReal.ofReal_lt_top

/-- `Φ'` is finite: the interval of the upper endpoint has length `2 e^{(L + G + h)/2}`. -/
lemma phi'_lt_top {α L G V : ℝ} (hα : 1 / 2 < α) : phi' α L G V < ⊤ := by
  have hα0 : 0 < α := by linarith
  have hC : 0 ≤ 2 * α / Real.pi * Real.exp ((L + G) / 2) :=
    mul_nonneg (div_nonneg (by linarith) Real.pi_pos.le) (Real.exp_pos _).le
  refine lt_of_le_of_lt (lintegral_mono (g := fun h => ENNReal.ofReal (2 * α / Real.pi *
    Real.exp ((L + G) / 2) * Real.exp (-(α - 1 / 2) * h))) fun h => ENNReal.ofReal_le_ofReal ?_) ?_
  · have e1 : Real.exp (-α * h) * Real.exp ((L + G + h) / 2) =
        Real.exp ((L + G) / 2) * Real.exp (-(α - 1 / 2) * h) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hl := (lens_bounds L G V h).1
    have hp : 0 ≤ α / Real.pi * Real.exp (-α * h) :=
      (mul_pos (div_pos hα0 Real.pi_pos) (Real.exp_pos _)).le
    calc α / Real.pi * Real.exp (-α * h) * (2 * Real.exp ((L + G + h) / 2) - lens L G V h)
        ≤ α / Real.pi * Real.exp (-α * h) * (2 * Real.exp ((L + G + h) / 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hp
      _ = 2 * α / Real.pi * (Real.exp (-α * h) * Real.exp ((L + G + h) / 2)) := by ring
      _ = 2 * α / Real.pi * Real.exp ((L + G) / 2) * Real.exp (-(α - 1 / 2) * h) := by
          rw [e1]; ring
  · rw [lintegral_exp_Ioi (C := 2 * α / Real.pi * Real.exp ((L + G) / 2)) (k := α - 1 / 2)
      (by linarith) hC]
    exact ENNReal.ofReal_lt_top

/-! ### Theorem 6.2 (ii) and (iii) -/

/-- `D₀(α, ν)` of Theorem 6.2 (ii): the integral of `dom ν Φ Φ'` against the law of the typical edge. -/
noncomputable def D0 (α ν : ℝ) : ℝ :=
  ∫ e, dom ν (Phi α e).toReal (Phi' α e).toReal ∂edge0 (α - 1 / 2)

lemma measurable_domPhi (α ν : ℝ) :
    Measurable fun e : (ℝ × ℝ) × ℝ => dom ν (Phi α e).toReal (Phi' α e).toReal :=
  measurable_dom ν (measurable_Phi α).ennreal_toReal (measurable_Phi' α).ennreal_toReal

lemma domPhi_bound {α ν : ℝ} (hν : 0 ≤ ν) (e : (ℝ × ℝ) × ℝ) :
    |dom ν (Phi α e).toReal (Phi' α e).toReal| ≤ 1 := by
  obtain ⟨h0, h1⟩ := dom_mem hν (ENNReal.toReal_nonneg : 0 ≤ (Phi α e).toReal)
    (ENNReal.toReal_nonneg : 0 ≤ (Phi' α e).toReal)
  rw [abs_of_nonneg h0]; exact h1

/-- Theorem 6.2 (i)–(iii) at temperature `0`, from the law of the typical edge (`mecke`) and the
dominance probability given its endpoints (`thinning`): the condition of (i) has probability `c(α)`,
the probability that the typical edge is dominated is `D₀(α, ν)`, and `D₀` is at least `c(α)`,
non-increasing in `ν`, tends to `1` as `ν → 0` and to `c(α)` as `ν → ∞`. -/
theorem hrg_zero_paper {α : ℝ} (hα : 1 / 2 < α) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {edge : Ω → (ℝ × ℝ) × ℝ} (hedge : Measurable edge)
    {dominated : ℝ → Set Ω} (mecke : P.map edge = edge0 (α - 1 / 2))
    (thinning : ∀ ν, 0 < ν →
      (P (dominated ν)).toReal = ∫ ω, dom ν (Phi α (edge ω)).toReal (Phi' α (edge ω)).toReal ∂P) :
    (P (edge ⁻¹' {e | Cond e})).toReal = (2 * α - 1) / (α * (4 * α - 1)) ∧
    (∀ ν, 0 < ν → (P (dominated ν)).toReal = D0 α ν) ∧
    (∀ ν, 0 < ν → (2 * α - 1) / (α * (4 * α - 1)) ≤ D0 α ν) ∧
    AntitoneOn (D0 α) (Ioi 0) ∧ Tendsto (D0 α) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (D0 α) atTop (𝓝 ((2 * α - 1) / (α * (4 * α - 1)))) := by
  have hβ : 0 < α - 1 / 2 := by linarith
  have := isProbabilityMeasure_edge0 hβ
  have hnn : 0 ≤ 4 * (α - 1 / 2) / ((4 * (α - 1 / 2) + 1) * (2 * (α - 1 / 2) + 1)) :=
    div_nonneg (by linarith) (mul_pos (by linarith) (by linarith)).le
  have hc : (edge0 (α - 1 / 2) {e | Cond e}).toReal = (2 * α - 1) / (α * (4 * α - 1)) := by
    rw [edge0_cond hβ, ENNReal.toReal_ofReal hnn, c_alpha_eq hα]
  have hind : ∫ e, {e : (ℝ × ℝ) × ℝ | Cond e}.indicator 1 e ∂edge0 (α - 1 / 2) =
      (2 * α - 1) / (α * (4 * α - 1)) := by
    rw [integral_indicator_one measurableSet_cond, ← hc]; rfl
  have hint : ∀ ν, 0 ≤ ν → Integrable (fun e : (ℝ × ℝ) × ℝ =>
      dom ν (Phi α e).toReal (Phi' α e).toReal) (edge0 (α - 1 / 2)) :=
    fun ν hν => integrable_of_bounded 1 (measurable_domPhi α ν) (domPhi_bound hν)
  have hD : ∀ ν, 0 < ν → (P (dominated ν)).toReal = D0 α ν := by
    intro ν hν
    rw [thinning ν hν, D0, ← mecke,
      integral_map hedge.aemeasurable (measurable_domPhi α ν).aestronglyMeasurable]
  have hge : ∀ ν, 0 < ν → (2 * α - 1) / (α * (4 * α - 1)) ≤ D0 α ν := by
    intro ν hν
    rw [← hind, D0]
    refine integral_mono_ae ((integrable_const (1 : ℝ)).indicator measurableSet_cond)
      (hint ν hν.le) ?_
    filter_upwards [ae_edge0 (α - 1 / 2)] with e he
    by_cases hce : Cond e
    · have h1 : ({e : (ℝ × ℝ) × ℝ | Cond e}.indicator 1 e : ℝ) = 1 :=
        Set.indicator_of_mem (show e ∈ {e : (ℝ × ℝ) × ℝ | Cond e} from hce) _
      have h0 : (Phi α e).toReal = 0 := by
        simp [Phi, phi_eq_zero (α := α) he.2.1.le he.2.2.1 hce]
      simp only [h1, h0, dom_zero_left, le_refl]
    · have h1 : ({e : (ℝ × ℝ) × ℝ | Cond e}.indicator 1 e : ℝ) = 0 :=
        Set.indicator_of_notMem (show e ∉ {e : (ℝ × ℝ) × ℝ | Cond e} from hce) _
      rw [h1]
      exact (dom_mem hν.le ENNReal.toReal_nonneg ENNReal.toReal_nonneg).1
  have hanti : AntitoneOn (D0 α) (Ioi 0) := by
    intro ν₁ h₁ ν₂ h₂ h12
    have h₁' : 0 ≤ ν₁ := le_of_lt (Set.mem_Ioi.mp h₁)
    have h₂' : 0 ≤ ν₂ := le_of_lt (Set.mem_Ioi.mp h₂)
    exact integral_mono (hint ν₂ h₂') (hint ν₁ h₁') fun e =>
      dom_antitone ENNReal.toReal_nonneg ENNReal.toReal_nonneg (Set.mem_Ici.mpr h₁')
        (Set.mem_Ici.mpr h₂') h12
  have hzero : Tendsto (D0 α) (𝓝[>] 0) (𝓝 1) := by
    have h := tendsto_integral_of_bounded (μ := edge0 (α - 1 / 2)) (l := 𝓝[>] (0 : ℝ))
      (F := fun ν e => dom ν (Phi α e).toReal (Phi' α e).toReal) (f := fun _ => (1 : ℝ)) 1
      (fun ν => measurable_domPhi α ν)
      (eventually_mem_nhdsWithin.mono fun ν hν e => domPhi_bound (le_of_lt (Set.mem_Ioi.mp hν)) e)
      (Eventually.of_forall fun e => tendsto_dom_zero _ _)
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
    exact h
  have hlim : ∀ᵐ e ∂edge0 (α - 1 / 2), Tendsto (fun ν => dom ν (Phi α e).toReal (Phi' α e).toReal)
      atTop (𝓝 ({e : (ℝ × ℝ) × ℝ | Cond e}.indicator 1 e)) := by
    filter_upwards [ae_edge0 (α - 1 / 2)] with e he
    by_cases hce : Cond e
    · have h1 : ({e : (ℝ × ℝ) × ℝ | Cond e}.indicator 1 e : ℝ) = 1 :=
        Set.indicator_of_mem (show e ∈ {e : (ℝ × ℝ) × ℝ | Cond e} from hce) _
      have h0 : (Phi α e).toReal = 0 := by
        simp [Phi, phi_eq_zero (α := α) he.2.1.le he.2.2.1 hce]
      rw [h1, h0]
      simp only [dom_zero_left]
      exact tendsto_const_nhds
    · have h1 : ({e : (ℝ × ℝ) × ℝ | Cond e}.indicator 1 e : ℝ) = 0 :=
        Set.indicator_of_notMem (show e ∉ {e : (ℝ × ℝ) × ℝ | Cond e} from hce) _
      rw [h1]
      exact tendsto_dom_atTop
        (ENNReal.toReal_pos (phi_pos (α := α) (by linarith) he.1.le he.2.1.le hce).ne'
          (phi_lt_top hα).ne)
        (ENNReal.toReal_pos (phi'_pos (α := α) (by linarith) he.1.le he.2.1).ne' (phi'_lt_top hα).ne)
  have htop : Tendsto (D0 α) atTop (𝓝 ((2 * α - 1) / (α * (4 * α - 1)))) := by
    have h := tendsto_integral_of_bounded (μ := edge0 (α - 1 / 2)) (l := atTop)
      (F := fun ν e => dom ν (Phi α e).toReal (Phi' α e).toReal)
      (f := {e : (ℝ × ℝ) × ℝ | Cond e}.indicator 1) 1 (fun ν => measurable_domPhi α ν)
      ((eventually_ge_atTop 0).mono fun ν hν e => domPhi_bound hν e) hlim
    rw [hind] at h
    exact h
  refine ⟨?_, hD, hge, hanti, hzero, htop⟩
  rw [← Measure.map_apply hedge measurableSet_cond, mecke]
  exact hc

/-! ### Theorem 6.2 (iv) -/

/-- The measure, per unit `ν`, of the region `Q` of the proof of Theorem 6.2 (iv):
`(2/π) 3^{-2α} e^{-α (2L + G)}`. -/
noncomputable def psi (α : ℝ) (e : (ℝ × ℝ) × ℝ) : ℝ :=
  2 / Real.pi * (3 : ℝ) ^ (-(2 * α)) * Real.exp (-α * (2 * e.1.1 + e.1.2))

/-- `P(N ≤ 2)` for a Poisson number `N` of mean `m`. -/
noncomputable def atMostTwo (m : ℝ) : ℝ := Real.exp (-m) * (1 + m + m ^ 2 / 2)

lemma psi_pos (α : ℝ) (e : (ℝ × ℝ) × ℝ) : 0 < psi α e := by
  unfold psi; positivity

lemma atMostTwo_bound {m : ℝ} (hm : 0 ≤ m) : |atMostTwo m| ≤ 3 := by
  have hE := Real.exp_pos m
  have h1 : m + 1 ≤ Real.exp m := Real.add_one_le_exp m
  have h2 : m / 2 + 1 ≤ Real.exp (m / 2) := Real.add_one_le_exp (m / 2)
  have h3 : Real.exp m = Real.exp (m / 2) * Real.exp (m / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : m ^ 2 / 2 ≤ 2 * Real.exp m := by
    rw [h3]; nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ m / 2 + 1) h2]
  have h0 : 0 ≤ atMostTwo m := by
    unfold atMostTwo; exact mul_nonneg (Real.exp_pos _).le (by nlinarith [sq_nonneg (m + 1)])
  rw [abs_of_nonneg h0]
  unfold atMostTwo
  rw [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ hE]
  linarith

lemma tendsto_atMostTwo : Tendsto atMostTwo atTop (𝓝 0) := by
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h := (h0.add h1).add (h2.const_mul (1 / 2))
  simp only [mul_zero, add_zero] at h
  refine h.congr fun m => ?_
  unfold atMostTwo; ring

/-- Theorem 6.2 (iv) at temperature `0`: the typical edge is dominated or visibly closed, seen from
its endpoint of lower degree, with probability tending to `1` as `ν → ∞`, from the law of the
typical edge (`mecke`) and `count`: given the endpoints, the edge is neither only if `Q` or its
translate centered at the upper endpoint holds at most two points (`region_joined_paper`,
`three_points_paper`), and each number is Poisson of mean `ν ψ`, so the probability is at most
`2 * atMostTwo (ν * ψ)`. -/
theorem hrg_zero_dense_paper {α : ℝ} (hα : 1 / 2 < α) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {edge : Ω → (ℝ × ℝ) × ℝ} (hedge : Measurable edge)
    {closed : ℝ → Set Ω} (hclosed : ∀ ν, MeasurableSet (closed ν))
    (mecke : P.map edge = edge0 (α - 1 / 2))
    (count : ∀ ν, 0 < ν →
      (P (closed ν)ᶜ).toReal ≤ 2 * ∫ ω, atMostTwo (ν * psi α (edge ω)) ∂P) :
    Tendsto (fun ν => (P (closed ν)).toReal) atTop (𝓝 1) := by
  have hβ : 0 < α - 1 / 2 := by linarith
  have := isProbabilityMeasure_edge0 hβ
  have hmeas : ∀ ν, Measurable fun e : (ℝ × ℝ) × ℝ => atMostTwo (ν * psi α e) := fun ν => by
    unfold atMostTwo psi; fun_prop
  have hI : Tendsto (fun ν => ∫ e, atMostTwo (ν * psi α e) ∂edge0 (α - 1 / 2)) atTop (𝓝 0) := by
    have h := tendsto_integral_of_bounded (μ := edge0 (α - 1 / 2)) (l := atTop)
      (F := fun ν e => atMostTwo (ν * psi α e)) (f := fun _ => (0 : ℝ)) 3 hmeas
      ((eventually_ge_atTop 0).mono fun ν hν e => atMostTwo_bound (mul_nonneg hν (psi_pos α e).le))
      (Eventually.of_forall fun e =>
        tendsto_atMostTwo.comp (tendsto_id.atTop_mul_const (psi_pos α e)))
    simpa using h
  have hmap : ∀ ν, ∫ ω, atMostTwo (ν * psi α (edge ω)) ∂P =
      ∫ e, atMostTwo (ν * psi α e) ∂edge0 (α - 1 / 2) := by
    intro ν; rw [← mecke, integral_map hedge.aemeasurable (hmeas ν).aestronglyMeasurable]
  have hsum : ∀ ν, (P (closed ν)).toReal + (P (closed ν)ᶜ).toReal = 1 := by
    intro ν
    rw [← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
      prob_add_prob_compl (hclosed ν), ENNReal.toReal_one]
  have hlow : Tendsto (fun ν => 1 - 2 * ∫ e, atMostTwo (ν * psi α e) ∂edge0 (α - 1 / 2))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using h1.sub (hI.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with ν hν
    have h := count ν hν
    rw [hmap ν] at h
    show 1 - 2 * ∫ e, atMostTwo (ν * psi α e) ∂edge0 (α - 1 / 2) ≤ (P (closed ν)).toReal
    linarith [hsum ν]
  · exact Eventually.of_forall fun ν => show (P (closed ν)).toReal ≤ 1 by
      linarith [hsum ν, (ENNReal.toReal_nonneg : 0 ≤ (P (closed ν)ᶜ).toReal)]

/-- Theorem 6.2 (iv), the counting step: if at least three points of a finite set lie in `Q`, then for
any two points `w` and `z` some point of the set in `Q` is neither. -/
theorem three_points_paper {X : Type*} [DecidableEq X] (S : Finset X) (Q : X → Prop)
    [DecidablePred Q] (h : 3 ≤ (S.filter Q).card) (w z : X) : ∃ q ∈ S, Q q ∧ q ≠ w ∧ q ≠ z := by
  by_contra hne
  push Not at hne
  have hsub : S.filter Q ⊆ {w, z} := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases hw : q = w
    · exact Or.inl hw
    · exact Or.inr (hne q hq.1 hq.2 hw)
  have := (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

end OllivierBF.LimitModel

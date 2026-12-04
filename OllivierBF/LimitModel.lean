/-
  Section 6: the limit model of Theorems 6.2 and 6.3, and the facts about its laws that their proofs
  use (Appendix A). The typical edge is `((L, G), V)`: lower height `L`, gap `G` between the heights,
  and offset `V e^{(2L + G)/2}` between the endpoints. Under the Palm distribution of the edges, `L`
  and `G` are independent, `Exp(2β)` and `Exp(β)` with `β = α - 1/2` (the order statistics of two
  independent `Exp(β)` heights, by the memorylessness of the exponential law), and at temperature `0`
  the offset is uniform given the heights, so that `V` is uniform on `[0, 1]` and independent of them
  (`edge0`). That this is the law of the typical edge is the Mecke equation: Theorems 6.2 and 6.3 take
  it as the hypothesis `mecke`. The dominance probability given the endpoints, which comes from the
  independence of Poisson thinnings, is the hypothesis `thinning`; `dom` is its formula.
-/
module

public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace OllivierBF.LimitModel

/-! ### The laws of the typical edge -/

/-- The exponential law of rate `r`: density `r e^{-r x}` on `(0, ∞)`. -/
noncomputable def expLaw (r : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun x => (Real.toNNReal (r * Real.exp (-r * x)) : ℝ≥0∞)

/-- The uniform law on `[0, 1]`. -/
noncomputable def unifLaw : Measure ℝ := volume.restrict (Icc 0 1)

/-- The law of the heights `(L, G)` of the typical edge: `Exp(2β) ⊗ Exp(β)`. -/
noncomputable def heights (β : ℝ) : Measure (ℝ × ℝ) := (expLaw (2 * β)).prod (expLaw β)

/-- The law of the typical edge `((L, G), V)` at temperature `0`: `Exp(2β) ⊗ Exp(β) ⊗ U[0, 1]`. -/
noncomputable def edge0 (β : ℝ) : Measure ((ℝ × ℝ) × ℝ) := (heights β).prod unifLaw

lemma measurable_expDensity (r : ℝ) :
    Measurable fun x : ℝ => Real.toNNReal (r * Real.exp (-r * x)) :=
  Measurable.real_toNNReal (by fun_prop)

/-- An integral against `expLaw r` is the set integral against its density. -/
lemma integral_expLaw {r : ℝ} (hr : 0 ≤ r) (f : ℝ → ℝ) :
    ∫ x, f x ∂expLaw r = ∫ x in Ioi 0, r * Real.exp (-r * x) * f x := by
  rw [expLaw, integral_withDensity_eq_integral_smul (measurable_expDensity r)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [NNReal.smul_def, smul_eq_mul]
  rw [Real.coe_toNNReal _ (mul_nonneg hr (Real.exp_pos _).le)]

/-- `∫_0^∞ C e^{-k x} dx = C / k`. -/
lemma integral_exp_Ioi {C k : ℝ} (hk : 0 < k) :
    ∫ x in Ioi (0 : ℝ), C * Real.exp (-k * x) = C / k := by
  rw [integral_const_mul, integral_exp_mul_Ioi (a := -k) (by linarith) 0, mul_zero, Real.exp_zero,
    neg_div_neg_eq, mul_one_div]

lemma integrableOn_exp_Ioi {C k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun x : ℝ => C * Real.exp (-k * x)) (Ioi 0) :=
  Integrable.const_mul (integrableOn_exp_mul_Ioi (a := -k) (by linarith) 0) C

/-- The same as a lower Lebesgue integral. -/
lemma lintegral_exp_Ioi {C k : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (C * Real.exp (-k * x)) = ENNReal.ofReal (C / k) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_Ioi hk)
    (Eventually.of_forall fun x => mul_nonneg hC (Real.exp_pos _).le), integral_exp_Ioi hk]

/-- `𝔼 e^{-s X} = r / (r + s)` for `X` of law `Exp(r)`. -/
lemma integral_exp_expLaw {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∫ x, Real.exp (-s * x) ∂expLaw r = r / (r + s) := by
  rw [integral_expLaw hr.le]
  have e : ∀ x : ℝ, r * Real.exp (-r * x) * Real.exp (-s * x) = r * Real.exp (-(r + s) * x) := by
    intro x; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [e]
  exact integral_exp_Ioi (by linarith)

lemma expLaw_univ {r : ℝ} (hr : 0 < r) : expLaw r univ = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_Ioi (C := r) hr)
    (Eventually.of_forall fun x => mul_nonneg hr.le (Real.exp_pos _).le)
  rw [integral_exp_Ioi hr, div_self hr.ne', ENNReal.ofReal_one] at h
  rw [expLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact h.symm

lemma isProbabilityMeasure_expLaw {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (expLaw r) :=
  ⟨expLaw_univ hr⟩

instance : IsProbabilityMeasure unifLaw := ⟨by simp [unifLaw]⟩

lemma isProbabilityMeasure_heights {β : ℝ} (hβ : 0 < β) : IsProbabilityMeasure (heights β) := by
  haveI := isProbabilityMeasure_expLaw (show (0 : ℝ) < 2 * β by linarith)
  haveI := isProbabilityMeasure_expLaw hβ
  rw [heights]; infer_instance

lemma isProbabilityMeasure_edge0 {β : ℝ} (hβ : 0 < β) : IsProbabilityMeasure (edge0 β) := by
  haveI := isProbabilityMeasure_heights hβ
  rw [edge0]; infer_instance

/-- An exponential variable is positive. -/
lemma ae_expLaw_pos (r : ℝ) : ∀ᵐ x ∂expLaw r, 0 < x := by
  have h : expLaw r ≪ volume.restrict (Ioi 0) := withDensity_absolutelyContinuous _ _
  have h2 : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  first
    | exact (Measure.ae_le_iff_absolutelyContinuous.mpr h) h2
    | exact h.ae_le h2

/-- The heights of the typical edge are positive. -/
lemma ae_heights_pos (β : ℝ) : ∀ᵐ x ∂heights β, 0 < x.1 ∧ 0 < x.2 := by
  have h1 : ∀ᵐ x ∂heights β, 0 < x.1 :=
    (Measure.quasiMeasurePreserving_fst :
      Measure.QuasiMeasurePreserving Prod.fst (heights β) (expLaw (2 * β))).ae (ae_expLaw_pos _)
  have h2 : ∀ᵐ x ∂heights β, 0 < x.2 :=
    (Measure.quasiMeasurePreserving_snd :
      Measure.QuasiMeasurePreserving Prod.snd (heights β) (expLaw β)).ae (ae_expLaw_pos _)
  filter_upwards [h1, h2] with x hx1 hx2 using ⟨hx1, hx2⟩

/-- Under `edge0 β`: positive heights and `V ∈ [0, 1]`. -/
lemma ae_edge0 (β : ℝ) : ∀ᵐ e ∂edge0 β, 0 < e.1.1 ∧ 0 < e.1.2 ∧ 0 ≤ e.2 ∧ e.2 ≤ 1 := by
  have h1 : ∀ᵐ e ∂edge0 β, 0 < e.1.1 ∧ 0 < e.1.2 :=
    (Measure.quasiMeasurePreserving_fst :
      Measure.QuasiMeasurePreserving Prod.fst (edge0 β) (heights β)).ae (ae_heights_pos β)
  have h2 : ∀ᵐ e ∂edge0 β, e.2 ∈ Icc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd :
      Measure.QuasiMeasurePreserving Prod.snd (edge0 β) unifLaw).ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [h1, h2] with e he1 he2 using ⟨he1.1, he1.2, he2.1, he2.2⟩

/-! ### The dominance probability given the endpoints -/

/-- `1 - (1 - e^{-ν a})(1 - e^{-ν b})`: the probability that one of two independent Poisson numbers,
of means `ν a` and `ν b`, is `0`. -/
noncomputable def dom (ν a b : ℝ) : ℝ := 1 - (1 - Real.exp (-(ν * a))) * (1 - Real.exp (-(ν * b)))

lemma exp_neg_mul_mem {ν a : ℝ} (hν : 0 ≤ ν) (ha : 0 ≤ a) :
    0 < Real.exp (-(ν * a)) ∧ Real.exp (-(ν * a)) ≤ 1 :=
  ⟨Real.exp_pos _, by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hν ha])⟩

lemma dom_mem {ν a b : ℝ} (hν : 0 ≤ ν) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ dom ν a b ∧ dom ν a b ≤ 1 := by
  obtain ⟨x0, x1⟩ := exp_neg_mul_mem hν ha
  obtain ⟨y0, y1⟩ := exp_neg_mul_mem hν hb
  unfold dom
  constructor
  · nlinarith [mul_nonneg x0.le (sub_nonneg.mpr y1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr x1) (sub_nonneg.mpr y1)]

lemma dom_le_add {ν a b : ℝ} (hν : 0 ≤ ν) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dom ν a b ≤ Real.exp (-(ν * a)) + Real.exp (-(ν * b)) := by
  obtain ⟨x0, -⟩ := exp_neg_mul_mem hν ha
  obtain ⟨y0, -⟩ := exp_neg_mul_mem hν hb
  unfold dom
  nlinarith [mul_pos x0 y0]

lemma dom_zero_left (ν b : ℝ) : dom ν 0 b = 1 := by
  simp [dom]

lemma dom_antitone {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : AntitoneOn (fun ν => dom ν a b) (Ici 0) := by
  intro ν₁ h₁ ν₂ h₂ h12
  have ex : Real.exp (-(ν₂ * a)) ≤ Real.exp (-(ν₁ * a)) := Real.exp_le_exp.mpr (by nlinarith)
  have ey : Real.exp (-(ν₂ * b)) ≤ Real.exp (-(ν₁ * b)) := Real.exp_le_exp.mpr (by nlinarith)
  obtain ⟨-, y1⟩ := exp_neg_mul_mem h₁ hb
  obtain ⟨-, x2⟩ := exp_neg_mul_mem h₂ ha
  show dom ν₂ a b ≤ dom ν₁ a b
  unfold dom
  nlinarith [mul_le_mul (sub_le_sub_left ex 1) (sub_le_sub_left ey 1) (sub_nonneg.mpr y1)
    (sub_nonneg.mpr x2)]

lemma tendsto_dom_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun ν => dom ν a b) atTop (𝓝 0) := by
  have hx : Tendsto (fun ν : ℝ => Real.exp (-(ν * a))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const ha)
  have hy : Tendsto (fun ν : ℝ => Real.exp (-(ν * b))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hb)
  have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have := h1.sub ((h1.sub hx).mul (h1.sub hy))
  simpa [dom] using this

lemma tendsto_dom_zero (a b : ℝ) : Tendsto (fun ν => dom ν a b) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous fun ν : ℝ => 1 - (1 - Real.exp (-(ν * a))) * (1 - Real.exp (-(ν * b))) := by
    fun_prop
  have := hc.tendsto 0
  simp only [zero_mul, neg_zero, Real.exp_zero, sub_self, mul_zero, sub_zero] at this
  exact tendsto_nhdsWithin_of_tendsto_nhds this

lemma measurable_dom {X : Type*} [MeasurableSpace X] (ν : ℝ) {f g : X → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => dom ν (f x) (g x) := by
  unfold dom; fun_prop

/-! ### Integrals of bounded functions on a probability space -/

lemma integrable_of_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (C : ℝ) (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

/-- Dominated convergence for functions bounded by a constant on a probability space. -/
lemma tendsto_integral_of_bounded {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {l : Filter ι} [l.IsCountablyGenerated] {F : ι → X → ℝ} {f : X → ℝ}
    (C : ℝ) (hF : ∀ i, Measurable (F i)) (hC : ∀ᶠ i in l, ∀ x, |F i x| ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto (fun i => ∫ x, F i x ∂μ) l (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun i => (hF i).aestronglyMeasurable)
    (hC.mono fun i hi => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hi x)
    (integrable_const C) hlim

end OllivierBF.LimitModel

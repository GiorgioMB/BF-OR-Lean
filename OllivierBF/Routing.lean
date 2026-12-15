/-
  Proposition 6.4, with the proof of Appendix A.9: the attainable range is a single point when a coupling
  moves the maximum mass `η` along single edges and nothing along the pairs that the local data leaves at
  distance `3` (the open pairs), and in general its width is at most `τ − η` and at most `ω / (τ − η)`, with
  `ω` the product mass of the open pairs. Both hold for every one-step measure.
-/
module

public import OllivierBF.PaperTQ

@[expose] public section

open Finset

set_option linter.unusedSectionVars false

namespace OllivierBF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `ω`, the product mass `∑ r₊(x) r₋(y)` of the open pairs. Since `chargedDist` takes the values `0, 1, 2, 3`,
the weight `max 0 (chargedDist ∅ − 2)` is the indicator of the pairs at distance `3` for the local data, the
open pairs of `U_i × U_j` (Lemma 4.1 and Theorem 5.2). -/
noncomputable def openMass (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V → V → ℝ) (i j : V) : ℝ :=
  ∑ x, ∑ y, max 0 (chargedDist G i j ∅ x y - 2) * (resP μ i j x * resN μ i j y)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {μ : V → V → ℝ} {i j : V}

/-- `κ̄* ≤ 1 − 2τ + η`: Theorem 5.3 (iii) with `X = Y = ∅`. -/
lemma kappaMax_le_routing (hi : OneStepAt G μ i) (hj : OneStepAt G μ j) :
    kappaMax G i j μ ≤ 1 - 2 * resMass μ i j + maxFlow G (resP μ i j) (resN μ i j) := by
  have hX : IsFarX G i j ∅ := fun x hx => by simp at hx
  have hY : IsFarY G i j ∅ := fun y hy => by simp at hy
  unfold kappaMax
  refine Finset.sup'_le _ _ fun F hF => ?_
  exact (kappaF_le_tq_upper hi hj (mem_admissibleSets.mp hF) (fun ρ hρ => adjMass_le_maxFlow hρ)
    hX hY).trans (sub_le_self _ (le_max_left _ _))

/-- A coupling that moves nothing along the open pairs saves `2` on each unit it moves along an edge and at
least `1` on every other unit. -/
lemma routing_savings {ρ : V → V → ℝ} (hρ : IsCoupling (resP μ i j) (resN μ i j) ρ)
    (hvis : ∀ p q, 0 < ρ p q → chargedDist G i j ∅ p q ≤ 2) :
    resMass μ i j + adjMass G ρ ≤ savings (chargedDist G i j ∅) ρ := by
  have hpt : ∀ p q, (1 + (if G.Adj p q then (1 : ℝ) else 0)) * ρ p q
      ≤ (3 - chargedDist G i j ∅ p q) * ρ p q := by
    intro p q
    rcases (hρ.1 p q).lt_or_eq with hpos | hzero
    · by_cases hadj : G.Adj p q
      · rw [ite_eq_left hadj, chargedDist_of_adj hadj]; norm_num
      · rw [ite_eq_right hadj]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hvis p q hpos)) hpos.le]
    · rw [← hzero]; simp
  have hm : mass ρ = resMass μ i j := hρ.mass_eq
  have hsplit : mass ρ + adjMass G ρ
      = ∑ p, ∑ q, (1 + (if G.Adj p q then (1 : ℝ) else 0)) * ρ p q := by
    unfold mass adjMass
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  rw [← hm, hsplit]
  unfold savings
  exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hpt p q

/-- Proposition 6.4 (i): if a coupling of the residuals moves at least `η` along single edges and nothing along
the open pairs, then `κ̲* = 1 − 2τ + η = κ̄*`: the attainable range is a single point. -/
theorem routing_paper (hi : OneStepAt G μ i) (hj : OneStepAt G μ j)
    {ρ : V → V → ℝ} (hρ : IsCoupling (resP μ i j) (resN μ i j) ρ)
    (hedge : maxFlow G (resP μ i j) (resN μ i j) ≤ adjMass G ρ)
    (hvis : ∀ p q, 0 < ρ p q → chargedDist G i j ∅ p q ≤ 2) :
    kappaF G i j μ ∅ = 1 - 2 * resMass μ i j + maxFlow G (resP μ i j) (resN μ i j) ∧
      kappaMax G i j μ = kappaF G i j μ ∅ := by
  have hsub : IsSubPlan (resP μ i j) (resN μ i j) ρ :=
    ⟨hρ.1, fun x => (hρ.2.1 x).le, fun y => (hρ.2.2 y).le⟩
  have hle := (kappaF_isLUB hi hj (∅ : Finset (Sym2 V))).1 ⟨ρ, hsub, rfl⟩
  have hsav := routing_savings hρ hvis
  have hlow : 1 - 2 * resMass μ i j + maxFlow G (resP μ i j) (resN μ i j) ≤ kappaF G i j μ ∅ := by
    linarith
  have hup := kappaMax_le_routing hi hj
  have hge : kappaF G i j μ ∅ ≤ kappaMax G i j μ := by
    unfold kappaMax
    exact Finset.le_sup' (kappaF G i j μ) (empty_mem_admissibleSets G i j)
  exact ⟨le_antisymm (hge.trans hup) hlow, le_antisymm (hup.trans hlow) hge⟩

/-- An edge flow saves `2` on each unit. -/
lemma edgeFlow_savings {f : V → V → ℝ} (hf : IsEdgeFlow G (resP μ i j) (resN μ i j) f) :
    2 * mass f ≤ savings (chargedDist G i j ∅) f := by
  unfold mass savings
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  by_cases hadj : G.Adj p q
  · rw [chargedDist_of_adj hadj]; norm_num
  · rw [hf.2 p q hadj]; simp

/-- A partial plan `f` completed by the product coupling of the supplies and demands that it leaves, both of
mass `M > 0`, is a partial plan (indeed a coupling). -/
lemma completion_isSubPlan {α β : V → ℝ} {f : V → V → ℝ} (hf : IsSubPlan α β f) {M : ℝ} (hM : 0 < M)
    (ha : ∑ x, (α x - ∑ y, f x y) = M) (hb : ∑ y, (β y - ∑ x, f x y) = M) :
    IsSubPlan α β (fun x y => f x y + (α x - ∑ y', f x y') * (β y - ∑ x', f x' y) / M) := by
  have hM0 : M ≠ 0 := hM.ne'
  refine ⟨fun x y => ?_, fun x => ?_, fun y => ?_⟩
  · exact add_nonneg (hf.1 x y)
      (div_nonneg (mul_nonneg (sub_nonneg.mpr (hf.2.1 x)) (sub_nonneg.mpr (hf.2.2 y))) hM.le)
  · show ∑ y, (f x y + (α x - ∑ y', f x y') * (β y - ∑ x', f x' y) / M) ≤ α x
    rw [Finset.sum_add_distrib]
    have h : ∑ y, (α x - ∑ y', f x y') * (β y - ∑ x', f x' y) / M = α x - ∑ y', f x y' := by
      rw [← Finset.sum_div, ← Finset.mul_sum, hb]; field_simp
    rw [h]; linarith
  · show ∑ x, (f x y + (α x - ∑ y', f x y') * (β y - ∑ x', f x' y) / M) ≤ β y
    rw [Finset.sum_add_distrib]
    have h : ∑ x, (α x - ∑ y', f x y') * (β y - ∑ x', f x' y) / M = β y - ∑ x', f x' y := by
      rw [← Finset.sum_div, ← Finset.sum_mul, ha]; field_simp
    rw [h]; linarith

/-- The product coupling `a ⊗ b / M` of supplies `a ≤ r₊` and demands `b ≤ r₋` of mass `M` saves at least
`M − ω / M`: at least `1` on each unit, except on the open pairs, which carry at most `ω / M`. -/
lemma product_savings {a b : V → ℝ} {M : ℝ} (hM : 0 < M) (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y)
    (hax : ∀ x, a x ≤ resP μ i j x) (hby : ∀ y, b y ≤ resN μ i j y)
    (hsa : ∑ x, a x = M) (hsb : ∑ y, b y = M) :
    M - openMass G μ i j / M ≤ savings (chargedDist G i j ∅) (fun x y => a x * b y / M) := by
  have hM0 : M ≠ 0 := hM.ne'
  have hpt : ∀ x y, a x * b y / M
        - max 0 (chargedDist G i j ∅ x y - 2) * (resP μ i j x * resN μ i j y / M)
      ≤ (3 - chargedDist G i j ∅ x y) * (a x * b y / M) := by
    intro x y
    have hc3 : chargedDist G i j ∅ x y ≤ 3 := chargedDist_le_three ∅ x y
    have hab : a x * b y ≤ resP μ i j x * resN μ i j y :=
      mul_le_mul (hax x) (hby y) (hb y) (resP_nonneg μ i j x)
    have hp : 0 ≤ a x * b y / M := div_nonneg (mul_nonneg (ha x) (hb y)) hM.le
    have hm0 : 0 ≤ max 0 (chargedDist G i j ∅ x y - 2) := le_max_left _ _
    have hq : a x * b y / M ≤ resP μ i j x * resN μ i j y / M := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hab (inv_nonneg.mpr hM.le)
    have key : (1 - max 0 (chargedDist G i j ∅ x y - 2)) * (a x * b y / M)
        ≤ (3 - chargedDist G i j ∅ x y) * (a x * b y / M) := by
      refine mul_le_mul_of_nonneg_right ?_ hp
      by_cases h : chargedDist G i j ∅ x y ≤ 2
      · rw [max_eq_left (by linarith)]; linarith
      · have h' : 2 < chargedDist G i j ∅ x y := not_le.mp h
        rw [max_eq_right (by linarith)]; linarith
    have key2 : max 0 (chargedDist G i j ∅ x y - 2) * (a x * b y / M)
        ≤ max 0 (chargedDist G i j ∅ x y - 2) * (resP μ i j x * resN μ i j y / M) :=
      mul_le_mul_of_nonneg_left hq hm0
    nlinarith [key, key2]
  have hP : ∑ x, ∑ y, a x * b y / M = M := by
    have h1 : ∑ x, ∑ y, a x * b y / M = (∑ x, a x) * (∑ y, b y) / M := by
      rw [Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_div]
    rw [h1, hsa, hsb]
    field_simp
  have hO : ∑ x, ∑ y, max 0 (chargedDist G i j ∅ x y - 2) * (resP μ i j x * resN μ i j y / M)
      = openMass G μ i j / M := by
    unfold openMass
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hlow : ∑ x, ∑ y, (a x * b y / M
        - max 0 (chargedDist G i j ∅ x y - 2) * (resP μ i j x * resN μ i j y / M))
      ≤ savings (chargedDist G i j ∅) (fun x y => a x * b y / M) := by
    unfold savings
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
  have heq : ∑ x, ∑ y, (a x * b y / M
        - max 0 (chargedDist G i j ∅ x y - 2) * (resP μ i j x * resN μ i j y / M))
      = M - openMass G μ i j / M := by
    simp only [Finset.sum_sub_distrib]
    rw [hP, hO]
  linarith

/-- `κ̲* ≥ 1 − 2τ + mass f − ω / M` for every edge flow `f` that leaves `M = τ − mass f > 0`: complete `f` by
the product coupling of the supplies and demands that it leaves. -/
lemma completion_bound (hi : OneStepAt G μ i) (hj : OneStepAt G μ j) {f : V → V → ℝ}
    (hf : IsEdgeFlow G (resP μ i j) (resN μ i j) f) (hM : 0 < resMass μ i j - mass f) :
    1 - 2 * resMass μ i j + mass f - openMass G μ i j / (resMass μ i j - mass f)
      ≤ kappaF G i j μ ∅ := by
  have hsa : ∑ x, (resP μ i j x - ∑ y, f x y) = resMass μ i j - mass f := by
    rw [Finset.sum_sub_distrib]; rfl
  have hsb : ∑ y, (resN μ i j y - ∑ x, f x y) = resMass μ i j - mass f := by
    rw [Finset.sum_sub_distrib, ← resP_sum_eq_resN_sum hi hj, Finset.sum_comm]; rfl
  have hsub := completion_isSubPlan hf.1 hM hsa hsb
  have hle := (kappaF_isLUB hi hj (∅ : Finset (Sym2 V))).1 ⟨_, hsub, rfl⟩
  have hsplit : savings (chargedDist G i j ∅) (fun x y => f x y
        + (resP μ i j x - ∑ y', f x y') * (resN μ i j y - ∑ x', f x' y) / (resMass μ i j - mass f))
      = savings (chargedDist G i j ∅) f + savings (chargedDist G i j ∅) (fun x y =>
        (resP μ i j x - ∑ y', f x y') * (resN μ i j y - ∑ x', f x' y) / (resMass μ i j - mass f)) := by
    unfold savings
    beta_reduce
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hsf := edgeFlow_savings hf
  have hsp : resMass μ i j - mass f - openMass G μ i j / (resMass μ i j - mass f)
      ≤ savings (chargedDist G i j ∅) (fun x y =>
        (resP μ i j x - ∑ y', f x y') * (resN μ i j y - ∑ x', f x' y) / (resMass μ i j - mass f)) :=
    product_savings (G := G) (μ := μ) (i := i) (j := j)
    (a := fun x => resP μ i j x - ∑ y, f x y) (b := fun y => resN μ i j y - ∑ x, f x y) hM
    (fun x => sub_nonneg.mpr (hf.1.2.1 x)) (fun y => sub_nonneg.mpr (hf.1.2.2 y))
    (fun x => sub_le_self _ (Finset.sum_nonneg fun y _ => hf.1.1 x y))
    (fun y => sub_le_self _ (Finset.sum_nonneg fun x _ => hf.1.1 x y)) hsa hsb
  linarith

/-- Proposition 6.4 (ii): with `M = τ − η`, the width `κ̄* − κ̲*` of the attainable range is at most `M`, and at
most `ω / M` when `M > 0`; so it is at most `√ω`. -/
theorem width_paper (hi : OneStepAt G μ i) (hj : OneStepAt G μ j) :
    kappaMax G i j μ - kappaF G i j μ ∅ ≤ resMass μ i j - maxFlow G (resP μ i j) (resN μ i j) ∧
      (0 < resMass μ i j - maxFlow G (resP μ i j) (resN μ i j) →
        kappaMax G i j μ - kappaF G i j μ ∅
          ≤ openMass G μ i j / (resMass μ i j - maxFlow G (resP μ i j) (resN μ i j))) := by
  obtain ⟨f, hf, hfm⟩ := (isGreatest_maxFlow (G := G) (resP_nonneg μ i j) (resN_nonneg μ i j)).1
  have hf' : IsEdgeFlow G (resP μ i j) (resN μ i j) f := hf
  have hup := kappaMax_le_routing hi hj
  have hl1 := (kappaF_isLUB hi hj (∅ : Finset (Sym2 V))).1 ⟨f, hf'.1, rfl⟩
  have hsf := edgeFlow_savings hf'
  refine ⟨by linarith, fun hM => ?_⟩
  have hl2 := completion_bound hi hj hf' (by rw [hfm]; exact hM)
  rw [hfm] at hl2
  linarith

end OllivierBF

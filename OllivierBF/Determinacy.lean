/-
  Lemma 6.1, with the proof of Appendix A.4. A pair `(x, y) ∈ U_i × U_j` is open if it is not a
  cross edge and has no common neighbor in `C ∪ U_i`; these are the only pairs whose distance the
  local data leaves open. If no pair is open (`NoOpenPair`), then `dist_F = dist_∅` for every `F`
  (`chargedDist_eq_empty`), so the two ends of the attainable range of Theorem 5.2 coincide and
  every connected consistent graph has curvature `κ_∅` (`determined_paper`). Dominated edges (`U_i =
  ∅`) and visibly closed edges have no open pair (`noOpenPair_of`).
-/
module

public import OllivierBF.AttainableRange

@[expose] public section

open Finset

set_option linter.unusedSectionVars false

namespace OllivierBF

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V)

/-- No pair of `U_i × U_j` is open: each is a cross edge or has a common neighbor in `C ∪ U_i`. -/
def NoOpenPair : Prop :=
  ∀ x ∈ uniq G i j, ∀ y ∈ uniq G j i,
    G.Adj x y ∨ ∃ w ∈ uniq G i j ∪ common G i j, G.Adj x w ∧ G.Adj w y

/-- The edge is dominated: `U_i = ∅`. -/
def Dominated : Prop := uniq G i j = ∅

/-- The edge is visibly closed: `U_i ≠ ∅` and no pair of `U_i × U_j` is open. -/
def VisiblyClosed : Prop := (uniq G i j).Nonempty ∧ NoOpenPair G i j

variable {G i j}

/-- Dominated and visibly closed edges have no open pair. -/
lemma noOpenPair_of (h : Dominated G i j ∨ VisiblyClosed G i j) : NoOpenPair G i j := by
  rcases h with h | h
  · intro x hx
    have h' : uniq G i j = ∅ := h
    rw [h'] at hx
    simp at hx
  · exact h.2

/-- Without open pairs, `d_F = d_∅` on `U_i × U_j`. -/
lemma crossDist_eq_empty (h : NoOpenPair G i j) {x y : V} (hx : x ∈ uniq G i j)
    (hy : y ∈ uniq G j i) (F : Finset (Sym2 V)) :
    crossDist G i j F x y = crossDist G i j ∅ x y := by
  by_cases hxy : G.Adj x y
  · simp only [crossDist, ite_eq_left hxy]
  · have hv := (h x hx y hy).resolve_left hxy
    simp only [crossDist, ite_eq_right hxy]
    rw [ite_eq_left (Or.inl hv), ite_eq_left (Or.inl hv)]

/-- Without open pairs, `dist_F = dist_∅`. -/
lemma chargedDist_eq_empty (h : NoOpenPair G i j) (F : Finset (Sym2 V)) (p q : V) :
    chargedDist G i j F p q = chargedDist G i j ∅ p q := by
  by_cases hpq : p = q
  · simp only [chargedDist, ite_eq_left hpq]
  · by_cases h2 : p ∈ uniq G i j ∧ q ∈ uniq G j i
    · simp only [chargedDist, ite_eq_right hpq, ite_eq_left h2]
      exact crossDist_eq_empty h h2.1 h2.2 F
    · by_cases h3 : q ∈ uniq G i j ∧ p ∈ uniq G j i
      · simp only [chargedDist, ite_eq_right hpq, ite_eq_right h2, ite_eq_left h3]
        exact crossDist_eq_empty h h3.1 h3.2 F
      · simp only [chargedDist, ite_eq_right hpq, ite_eq_right h2, ite_eq_right h3]

/-- Without open pairs, `κ_F = κ_∅` for every `F`. -/
theorem kappaF_eq_empty (h : NoOpenPair G i j) (μ : V → V → ℝ) (F : Finset (Sym2 V)) :
    kappaF G i j μ F = kappaF G i j μ ∅ := by
  have hd : chargedDist G i j F = chargedDist G i j ∅ :=
    funext fun p => funext fun q => chargedDist_eq_empty h F p q
  unfold kappaF
  rw [hd]

/-- Without open pairs, the upper end `κ̄*` equals the lower end `κ_∅`. -/
theorem kappaMax_eq_empty (h : NoOpenPair G i j) (μ : V → V → ℝ) :
    kappaMax G i j μ = kappaF G i j μ ∅ := by
  obtain ⟨F, -, hF⟩ :=
    Finset.exists_mem_eq_sup' ⟨∅, empty_mem_admissibleSets G i j⟩ (kappaF G i j μ)
  rw [kappaMax, hF, kappaF_eq_empty h μ F]

/-- Lemma 6.1: on a dominated or visibly closed edge, the two ends of the attainable range of
Theorem 5.2 coincide, and every connected graph consistent with the local data, with agreeing
measures, has curvature `κ_∅`, the lower end. -/
theorem determined_paper {μ : V → V → ℝ} (hij : G.Adj i j) (hi : OneStepAt G μ i)
    (hj : OneStepAt G μ j) (h : Dominated G i j ∨ VisiblyClosed G i j) :
    kappaMax G i j μ = kappaF G i j μ ∅ ∧
    ∀ {V' : Type u} [Fintype V'] [DecidableEq V'] (G' : SimpleGraph V') [DecidableRel G'.Adj]
        (e : V → V') (μ' : V' → V' → ℝ), G'.Connected → Consistent G i j G' e →
        Agrees G i j μ μ' e →
        cORm (fun x y => (G'.dist x y : ℝ)) μ' (e i) (e j) = kappaF G i j μ ∅ := by
  have hmax := kappaMax_eq_empty (noOpenPair_of h) μ
  refine ⟨hmax, ?_⟩
  intro V' _ _ G' _ e μ' hconn hc hμ
  obtain ⟨h1, h2⟩ := (attainable_range_paper hij hi hj).2.1 G' e μ' hconn hc hμ
  rw [hmax] at h2
  exact le_antisymm h2 h1

end OllivierBF

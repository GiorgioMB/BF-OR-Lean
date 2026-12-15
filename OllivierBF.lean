/-
  BF-OR-Lean: Proposition 4.2, Theorems 5.2 and 5.3, Lemma 6.1, and Proposition 6.4 of "Local Limits and
  Fast Bounds for Ollivier–Ricci Curvature" (Micaletto and Nigrelli, 2026), and its Theorems 6.2 and 6.3 under
  hypotheses about the Poisson process: the law of the typical edge (the Mecke equation) and the
  dominance probability given its endpoints (Poisson thinning). Appendix C of the paper describes the
  formalization, and `README.md` maps each result to its Lean statement.
-/
module

public import OllivierBF.Transport
public import OllivierBF.Graph
public import OllivierBF.Residual
public import OllivierBF.OneStep
public import OllivierBF.TQ
public import OllivierBF.AttainableRange
public import OllivierBF.PaperTQ
public import OllivierBF.Determinacy
public import OllivierBF.Routing
public import OllivierBF.HyperbolicLimit
public import OllivierBF.LimitModel
public import OllivierBF.HRGZero
public import OllivierBF.HRGSoft

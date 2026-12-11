import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (G : SimpleGraph (Fin n)),
    let sumEntries : Matrix (Fin n) (Fin n) ℝ → ℝ :=
      fun X => Finset.univ.sum fun i => Finset.univ.sum fun j => X i j
    let saturationTraces : Set ℝ :=
      {t | ∃ X : Matrix (Fin n) (Fin n) ℝ,
        X.PosSemidef ∧
        ((1 : Matrix (Fin n) (Fin n) ℝ) - X).PosSemidef ∧
        (∀ i j, G.Adj i j → X i j = 0) ∧
        sumEntries X = (n : ℝ) ∧ Matrix.trace X = t}
    let complementThetaObjectives : Set ℝ :=
      {t | ∃ Y : Matrix (Fin n) (Fin n) ℝ,
        Y.PosSemidef ∧ Matrix.trace Y = 1 ∧
        (∀ i j, (Gᶜ).Adj i j → Y i j = 0) ∧ sumEntries Y = t}
    sInf saturationTraces ≤ sSup complementThetaObjectives

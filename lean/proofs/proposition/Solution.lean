-- Based on Fangqi Lou, A Lovász Theta Bound for a Graph Saturation Parameter.
-- https://zenodo.org/records/23044291

import Target
import LouDual

open scoped Matrix BigOperators
open Set

theorem saturation_constantThetaPoint
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℝ)
    (ht : 0 < t) (M : Matrix V V ℝ) (hDiag : ∀ i, M i i = t)
    (hEdge : ∀ i j, G.Adj i j → M i j = 0)
    (hPSD : (M - Matrix.vecMulVec (fun _ => (1 : ℝ)) (fun _ => 1)).PosSemidef) :
    (fun _ => 1 / t) ∈ saturationThetaBody G := by
  refine ⟨(t⁻¹)^2 • M, ?_, ?_, ?_⟩
  · intro i
    simp only [Matrix.smul_apply, smul_eq_mul, hDiag]
    field_simp
  · intro i j hij
    simp [hEdge i j hij]
  · convert hPSD.smul (sq_nonneg t⁻¹) using 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, mul_one]
    ring

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn G
  dsimp only
  let S : Set ℝ :=
    {t | ∃ X : Matrix (Fin n) (Fin n) ℝ,
      X.PosSemidef ∧ (1 - X).PosSemidef ∧
      (∀ i j, G.Adj i j → X i j = 0) ∧
      saturationSumEntries X = (n : ℝ) ∧ X.trace = t}
  let T : Set ℝ :=
    {t | ∃ Y : Matrix (Fin n) (Fin n) ℝ,
      Y.PosSemidef ∧ Y.trace = 1 ∧
      (∀ i j, Gᶜ.Adj i j → Y i j = 0) ∧ saturationSumEntries Y = t}
  change sInf S ≤ sSup T
  have hBelow : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r ⟨X, hX, _, _, _, rfl⟩
    exact hX.trace_nonneg
  have hAbove : BddAbove T := by
    have hc : IsCompact (saturationSumEntries '' saturationTraceOne (Fin n)) :=
      saturation_traceOne_compact.image (by unfold saturationSumEntries; fun_prop)
    refine hc.bddAbove.mono ?_
    rintro r ⟨Y, hY, htr, _, rfl⟩
    exact ⟨Y, ⟨hY, htr⟩, rfl⟩
  have hnCard : 0 < (Fintype.card (Fin n) : ℝ) := by simpa only [Fintype.card_fin, Nat.cast_pos] using hn
  obtain ⟨x, hx, hxPos, hSupport⟩ := saturation_thetaBody_support_exists G hnCard
  by_contra! h
  let t := (sSup T + sInf S) / 2
  have htAbove : sSup T < t := by dsimp [t]; linarith
  have htBelow : t < sInf S := by dsimp [t]; linarith
  have hBound (Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y ∈ saturationTraceOne (Fin n))
      (hEdge : ∀ i j, Gᶜ.Adj i j → Y i j = 0) : saturationSumEntries Y < t :=
    (le_csSup hAbove ⟨Y, hY.1, hY.2, hEdge, rfl⟩).trans_lt htAbove
  obtain ⟨M, hDiag, hEdge, hPSD⟩ := saturation_approximate_theta_dual G hnCard t hBound
  have ht : 0 < t := by
    let i : Fin n := ⟨0, hn⟩
    have hi : 0 ≤ t - 1 := by
      simpa only [Matrix.sub_apply, Matrix.vecMulVec_apply, hDiag, mul_one] using
        hPSD.diag_nonneg (i := i)
    linarith
  have htBody := saturation_constantThetaPoint G t ht M hDiag hEdge hPSD
  obtain ⟨X, hX, hXc, hXe, hXs, hXt⟩ :=
    saturation_feasible_from_theta_support G x t hnCard ht hxPos hx htBody hSupport
  have hXmem : X.trace ∈ S := ⟨X, hX, hXc, hXe, by simpa only [saturationSumEntries, Fintype.card_fin] using hXs, rfl⟩
  exact (htBelow.not_ge) ((csInf_le hBelow hXmem).trans hXt)

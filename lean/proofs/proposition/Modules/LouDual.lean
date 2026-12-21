-- Based on Fangqi Lou, A Lovász Theta Bound for a Graph Saturation Parameter.
-- https://zenodo.org/records/23044291

import LouSupport

open scoped Matrix BigOperators Matrix.Norms.Elementwise
open Set

def saturationTraceOne (V : Type) [Fintype V] : Set (Matrix V V ℝ) :=
  {Y | Y.PosSemidef ∧ Y.trace = 1}

theorem saturation_traceOne_compact {V : Type} [Fintype V] [DecidableEq V] :
    IsCompact (saturationTraceOne V) := by
  let box : Set (Matrix V V ℝ) :=
    Set.pi Set.univ (fun _ : V => Set.pi Set.univ (fun _ : V => Icc (-1 : ℝ) 1))
  have hb : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  apply hb.of_isClosed_subset
  · exact Matrix.posSemidef_is_closed.inter (isClosed_eq (by
      unfold Matrix.trace
      fun_prop) continuous_const)
  · intro Y hY i _ j _
    obtain ⟨hYp, hYtr⟩ := hY
    have hd (k : V) : Y k k ≤ 1 := by
      rw [← hYtr]
      exact Finset.single_le_sum (f := fun z => Y z z)
        (fun z _ => hYp.diag_nonneg (i := z)) (Finset.mem_univ k)
    obtain ⟨W, hW⟩ := saturation_gram_factor Y hYp
    have hCS : ((Wᵀ * W) i j)^2 ≤ (Wᵀ * W) i i * (Wᵀ * W) j j := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
          (fun k => W k i) (fun k => W k j)
    rw [← hW] at hCS
    have hSq : (Y i j)^2 ≤ 1 := hCS.trans (by
      simpa only [one_mul] using
        mul_le_mul (hd i) (hd j) (hYp.diag_nonneg (i := j)) zero_le_one)
    constructor
    · by_contra! h
      nlinarith [mul_pos (show 0 < -Y i j - 1 by linarith)
        (show 0 < -Y i j + 1 by linarith)]
    · by_contra! h
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < Y i j + 1 by linarith)]

theorem saturation_traceOne_convex {V : Type} [Fintype V] :
    Convex ℝ (saturationTraceOne V) := by
  intro X hx Y hy a b ha hb hab
  exact ⟨(hx.1.smul ha).add (hy.1.smul hb), by
    simp only [Matrix.trace_add, Matrix.trace_smul, hx.2, hy.2, smul_eq_mul, mul_one, hab]⟩

def saturationSumEntries {V : Type} [Fintype V] (Y : Matrix V V ℝ) : ℝ :=
  ∑ i, ∑ j, Y i j

noncomputable def saturationThetaFeature {V : Type} [Fintype V] (G : SimpleGraph V) :
    Matrix V V ℝ →ₗ[ℝ] (Matrix V V ℝ × ℝ) := by
  classical
  let mask (Y : Matrix V V ℝ) : Matrix V V ℝ := fun i j => if Gᶜ.Adj i j then Y i j else 0
  refine
    { toFun := fun Y => (mask Y, saturationSumEntries Y)
      map_add' := ?_
      map_smul' := ?_ }
  · intro X Y
    apply Prod.ext
    · ext i j
      change mask (X + Y) i j = mask X i j + mask Y i j
      by_cases h : Gᶜ.Adj i j
      · simp only [mask, ite_eq_left h, Matrix.add_apply]
      · simp only [mask, ite_eq_right h, add_zero]
    · simp [saturationSumEntries, Finset.sum_add_distrib]
  · intro a X
    apply Prod.ext
    · ext i j
      change mask (a • X) i j = a • mask X i j
      by_cases h : Gᶜ.Adj i j
      · simp only [mask, ite_eq_left h, Matrix.smul_apply]
      · simp only [mask, ite_eq_right h, smul_zero]
    · simp [saturationSumEntries, Finset.mul_sum]

theorem saturationThetaFeature_apply {V : Type} [Fintype V] (G : SimpleGraph V)
    (Y : Matrix V V ℝ) :
    (saturationThetaFeature G Y).2 = saturationSumEntries Y := rfl

theorem saturationThetaFeature_mask_zero {V : Type} [Fintype V] (G : SimpleGraph V)
    (Y : Matrix V V ℝ) {i j : V} (h : ¬Gᶜ.Adj i j) :
    (saturationThetaFeature G Y).1 i j = 0 := by
  classical
  change (if Gᶜ.Adj i j then Y i j else 0) = 0
  rw [ite_eq_right h]

theorem saturationThetaFeature_mask_eq {V : Type} [Fintype V] (G : SimpleGraph V)
    (Y : Matrix V V ℝ) {i j : V} (h : Gᶜ.Adj i j) :
    (saturationThetaFeature G Y).1 i j = Y i j := by
  classical
  change (if Gᶜ.Adj i j then Y i j else 0) = Y i j
  rw [ite_eq_left h]


theorem saturation_approximate_theta_dual
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hn : 0 < (Fintype.card V : ℝ)) (t : ℝ)
    (hBound : ∀ Y ∈ saturationTraceOne V,
      (∀ i j, Gᶜ.Adj i j → Y i j = 0) → saturationSumEntries Y < t) :
    ∃ M : Matrix V V ℝ, (∀ i, M i i = t) ∧
      (∀ i j, G.Adj i j → M i j = 0) ∧
      (M - Matrix.vecMulVec (fun _ => (1 : ℝ)) (fun _ => 1)).PosSemidef := by
  let n : ℝ := Fintype.card V
  have hn' : 0 < n := hn
  let F := saturationThetaFeature G
  let K := F '' saturationTraceOne V
  let point : Matrix V V ℝ × ℝ := (0, t)
  have hK : IsCompact K := saturation_traceOne_compact.image F.continuous_of_finiteDimensional
  have hConvex : Convex ℝ K := saturation_traceOne_convex.linear_image F
  have hOutside : point ∉ K := by
    rintro ⟨Y, hY, hImage⟩
    have hYZ : ∀ i j, Gᶜ.Adj i j → Y i j = 0 := by
      intro i j hij
      rw [← saturationThetaFeature_mask_eq G Y hij]
      exact congrArg (fun p : Matrix V V ℝ × ℝ => p.1 i j) hImage
    have hyt : saturationSumEntries Y = t := congrArg Prod.snd hImage
    exact (hBound Y hY hYZ).ne hyt
  let _ : LocallyConvexSpace ℝ (Matrix V V ℝ × ℝ) :=
    inferInstanceAs (LocallyConvexSpace ℝ ((V → V → ℝ) × ℝ))
  obtain ⟨L, a, hLow, hHigh⟩ := geometric_hahn_banach_closed_point hConvex hK.isClosed hOutside
  let beta := L (0, 1)
  have hScalar (s : ℝ) : L (0, s) = beta * s := by
    have he : ((0 : Matrix V V ℝ), s) = s • ((0 : Matrix V V ℝ), (1 : ℝ)) := by simp
    rw [he, map_smul]
    exact mul_comm _ _
  have hNormalized : (n⁻¹ • (1 : Matrix V V ℝ)) ∈ saturationTraceOne V := by
    refine ⟨Matrix.PosSemidef.one.smul (inv_nonneg.mpr hn'.le), ?_⟩
    simpa only [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] using inv_mul_cancel₀ hn'.ne'
  have hNormalizedMask : ∀ i j, Gᶜ.Adj i j → (n⁻¹ • (1 : Matrix V V ℝ)) i j = 0 := by
    intro i j h
    simp [h.ne]
  have hNormalizedSum : saturationSumEntries (n⁻¹ • (1 : Matrix V V ℝ)) = 1 := by
    simp [saturationSumEntries, Matrix.one_apply, n, hn.ne']
  have hone : (0, 1) ∈ K := by
    refine ⟨n⁻¹ • 1, hNormalized, Prod.ext ?_ hNormalizedSum⟩
    ext i j
    by_cases hij : Gᶜ.Adj i j
    · rw [saturationThetaFeature_mask_eq G _ hij, hNormalizedMask i j hij]
      rfl
    · exact saturationThetaFeature_mask_zero G _ hij
  have ht : 1 < t := hNormalizedSum ▸ hBound _ hNormalized hNormalizedMask
  have hBeta : 0 < beta := by
    have hb : beta < a := hLow (0, 1) hone
    have he : L point = beta * t := hScalar t
    have hmul : beta < beta * t := hb.trans (he ▸ hHigh)
    by_contra! h
    exact (mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr ht.le)).not_gt (by linarith)
  let g : Matrix V V ℝ →ₗ[ℝ] ℝ :=
    L.toLinearMap.comp ((LinearMap.inl ℝ (Matrix V V ℝ) ℝ).comp
      ((LinearMap.fst ℝ (Matrix V V ℝ) ℝ).comp F))
  let C : Matrix V V ℝ := fun i j => g (Matrix.single i j 1)
  have hCZero (i j : V) (h : ¬Gᶜ.Adj i j) : C i j = 0 := by
    have he : (F (Matrix.single i j (1 : ℝ))).1 = 0 := by
      ext p q
      by_cases hpq : Gᶜ.Adj p q
      · rw [saturationThetaFeature_mask_eq G _ hpq, Matrix.zero_apply, Matrix.single_apply]
        refine ite_eq_right ?_
        rintro ⟨rfl, rfl⟩
        exact h hpq
      · exact saturationThetaFeature_mask_zero G _ hpq
    change L ((F (Matrix.single i j 1)).1, 0) = 0
    rw [he]
    exact L.map_zero
  have hExpand (Y : Matrix V V ℝ) : g Y = ∑ i, ∑ j, Y i j * C i j := by
    have hs : Y = ∑ i, ∑ j, Y i j • Matrix.single i j (1 : ℝ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
      simp [Matrix.smul_single]
    conv_lhs => rw [hs]
    simp only [map_sum, map_smul, smul_eq_mul, C]
  have hCoeff (Y : Matrix V V ℝ) : L (F Y) =
      (∑ i, ∑ j, Y i j * C i j) + beta * saturationSumEntries Y := by
    have hsplit : F Y = ((F Y).1, 0) + (0, saturationSumEntries Y) := by
      apply Prod.ext <;> simp [F, saturationThetaFeature_apply]
    rw [hsplit, map_add, hScalar, ← hExpand]
    rfl
  let Cs : Matrix V V ℝ := (2 : ℝ)⁻¹ • (C + Cᵀ)
  let J : Matrix V V ℝ := Matrix.vecMulVec (fun _ : V => (1 : ℝ)) (fun _ => 1)
  let M : Matrix V V ℝ := t • 1 - beta⁻¹ • Cs
  have hCs (i j : V) : Cs i j = (C i j + C j i) / 2 := by
    simp only [Cs, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  have hCsZero (i j : V) (hij : ¬Gᶜ.Adj i j) : Cs i j = 0 := by
    rw [hCs, hCZero i j hij, hCZero j i (fun h => hij h.symm)]
    norm_num
  refine ⟨M, ?_, ?_, ?_⟩
  · intro i
    simp [M, hCsZero i i (Gᶜ.irrefl)]
  · intro i j hij
    have hNot : ¬Gᶜ.Adj i j := fun h => h.2 hij
    simp [M, hCsZero i j hNot, hij.ne]
  · have hJP : J.PosSemidef := by
      simpa only [J, star_trivial] using
        (Matrix.posSemidef_vecMulVec_self_star (fun _ : V => (1 : ℝ)))
    have hJ : J.IsHermitian := hJP.isHermitian
    have hCsHerm : Cs.IsHermitian := by
      ext i j
      simp [hCs, add_comm]
    have hReal (r : ℝ) : IsSelfAdjoint r := by simp [IsSelfAdjoint]
    have hMH : (M - J).IsHermitian :=
      ((Matrix.isHermitian_one.smul (hReal t)).sub (hCsHerm.smul (hReal beta⁻¹))).sub hJ
    change (M - J).PosSemidef
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hMH ?_
    intro v
    let q := v ⬝ᵥ v
    have hq : 0 ≤ q := by
      change 0 ≤ v ⬝ᵥ v
      rw [saturation_dot_self_eq_sum]
      exact Finset.sum_nonneg fun i _ => sq_nonneg (v i)
    by_cases hZero : q = 0
    · have hv : v = 0 := by
        ext i
        have hSum : (∑ j, (v j)^2) = 0 := (saturation_dot_self_eq_sum v).symm.trans hZero
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => sq_nonneg (v j))).mp hSum i (Finset.mem_univ i))
      simp [hv]
    · have hqPos : 0 < q := lt_of_le_of_ne hq (Ne.symm hZero)
      let Y := q⁻¹ • Matrix.vecMulVec v v
      have hY : Y ∈ saturationTraceOne V := by
        refine ⟨?_, ?_⟩
        · have hvp : (Matrix.vecMulVec v v).PosSemidef := by
            simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v
          exact hvp.smul (inv_nonneg.mpr hq)
        · simp only [Y, Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul]
          exact inv_mul_cancel₀ hZero
      have hSep := (hLow (F Y) ⟨Y, hY, rfl⟩).trans hHigh
      rw [hCoeff, hScalar] at hSep
      have hInner (P : Matrix V V ℝ) :
          (∑ i, ∑ j, Y i j * P i j) = q⁻¹ * (v ⬝ᵥ (P *ᵥ v)) := by
        simp only [Y, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, mul_assoc,
          ← Finset.mul_sum, dotProduct, Matrix.mulVec]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        conv_rhs => rw [Finset.mul_sum]
        conv_lhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hTotal : saturationSumEntries Y = q⁻¹ * (v ⬝ᵥ (J *ᵥ v)) := by
        simpa only [J, Matrix.vecMulVec_apply, mul_one, saturationSumEntries] using hInner J
      have hCsDot : v ⬝ᵥ (Cs *ᵥ v) = v ⬝ᵥ (C *ᵥ v) := by
        have hh : v ⬝ᵥ (Cᵀ *ᵥ v) = v ⬝ᵥ (C *ᵥ v) := by
          rw [dotProduct_comm v, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
        simp only [Cs, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
          smul_eq_mul, hh]
        ring
      rw [hTotal, hInner C, ← hCsDot] at hSep
      have hBound' :
          v ⬝ᵥ (Cs *ᵥ v) + beta * (v ⬝ᵥ (J *ᵥ v)) < (beta * t) * q := by
        apply (div_lt_iff₀ hqPos).mp
        convert hSep using 1
        ring
      simp only [star_trivial, M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      apply sub_nonneg.mpr
      apply (le_of_mul_le_mul_left _ hBeta)
      have he (z : ℝ) : beta * (beta⁻¹ * z) = z := by
        rw [← mul_assoc, mul_inv_cancel₀ hBeta.ne', one_mul]
      rw [mul_sub, he]
      change beta * (v ⬝ᵥ (J *ᵥ v)) ≤ beta * (t * q) - v ⬝ᵥ (Cs *ᵥ v)
      linarith

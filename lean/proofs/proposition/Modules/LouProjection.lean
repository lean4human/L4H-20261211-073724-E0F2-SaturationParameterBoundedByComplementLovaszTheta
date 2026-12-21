-- Based on Fangqi Lou, A Lovász Theta Bound for a Graph Saturation Parameter.
-- https://zenodo.org/records/23044291

import Mathlib

open scoped BigOperators Matrix

def saturationThetaBody {V : Type} [Fintype V] (G : SimpleGraph V) :
    Set (V → ℝ) :=
  {x | ∃ Z : Matrix V V ℝ, (∀ i, Z i i = x i) ∧
    (∀ i j, G.Adj i j → Z i j = 0) ∧ (Z - Matrix.vecMulVec x x).PosSemidef}

theorem saturation_dot_self_eq_sum {V : Type} [Fintype V] (v : V → ℝ) :
    v ⬝ᵥ v = ∑ i, (v i)^2 := by simp only [dotProduct, pow_two]

theorem saturation_projector_complement {V : Type} [Fintype V] [DecidableEq V]
    (u : V → ℝ) (hu : u ⬝ᵥ u = 1) :
    ((1 : Matrix V V ℝ) - Matrix.vecMulVec u u).PosSemidef := by
  have hU : (Matrix.vecMulVec u u).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star u
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.isHermitian_one.sub hU.isHermitian
  intro v
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) v u
  change (v ⬝ᵥ u)^2 ≤ (∑ i, (v i)^2) * ∑ i, (u i)^2 at h
  rw [← saturation_dot_self_eq_sum, ← saturation_dot_self_eq_sum, hu, mul_one] at h
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    Matrix.vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  rw [dotProduct_comm u v]
  nlinarith

theorem saturation_gram_projection {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U : Matrix V V ℝ) (u : V → ℝ)
    (hu : u ⬝ᵥ u = 1)
    (hDiag : ∀ i, (Uᵀ * U) i i = 1)
    (hEdge : ∀ i j, G.Adj i j → (Uᵀ * U) i j = 0) :
    (fun i => ((Uᵀ *ᵥ u) i)^2) ∈ saturationThetaBody G := by
  let a := Uᵀ *ᵥ u
  let D := Matrix.diagonal a
  let P := U * D
  let y := fun i => (a i)^2
  have hConj (M : Matrix V V ℝ) : Mᴴ = Mᵀ := by
    ext i j
    simp
  have hDP : Pᵀ = D * Uᵀ := by simp [P, D, Matrix.transpose_mul]
  have hPP : Pᵀ * P = D * (Uᵀ * U) * D := by
    rw [hDP]
    simp only [P, mul_assoc]
  have hPy : Pᵀ *ᵥ u = y := by
    rw [hDP, ← Matrix.mulVec_mulVec]
    ext i
    simp [D, a, y, Matrix.mulVec_diagonal, pow_two]
  have hP :
      (Pᵀ * ((1 : Matrix V V ℝ) - Matrix.vecMulVec u u) * P).PosSemidef := by
    simpa only [hConj] using (saturation_projector_complement u hu).conjTranspose_mul_mul_same P
  have hMatrix :
      Pᵀ * ((1 : Matrix V V ℝ) - Matrix.vecMulVec u u) * P =
        Pᵀ * P - Matrix.vecMulVec y y := by
    rw [mul_sub, sub_mul, mul_one, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      ← Matrix.mulVec_transpose, hPy]
  rw [hMatrix] at hP
  refine ⟨Pᵀ * P, ?_, ?_, hP⟩
  · intro i
    rw [hPP]
    simp [D, Matrix.mul_diagonal, Matrix.diagonal_mul, hDiag, pow_two, a]
  · intro i j hij
    rw [hPP]
    simp [D, Matrix.mul_diagonal, Matrix.diagonal_mul, hEdge i j hij]



open scoped MatrixOrder

theorem saturation_gram_factor {V : Type} [Fintype V] [DecidableEq V]
    (Z : Matrix V V ℝ) (hZ : Z.PosSemidef) :
    ∃ W : Matrix V V ℝ, Z = Wᵀ * W := by
  obtain ⟨W, hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hZ.nonneg
  refine ⟨W, hW.trans ?_⟩
  have hStar : star W = Wᵀ := by
    change Wᴴ = Wᵀ
    ext i j
    simp
  rw [hStar]

theorem saturation_transpose_norm_transfer {V : Type} [Fintype V] [DecidableEq V]
    (B : Matrix V V ℝ) (n : ℝ) (hn : 0 ≤ n)
    (hUpper : ∀ u : V → ℝ, (Bᵀ *ᵥ u) ⬝ᵥ (Bᵀ *ᵥ u) ≤ n * (u ⬝ᵥ u)) :
    ∀ v : V → ℝ, (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ n * (v ⬝ᵥ v) := by
  intro v
  let u := B *ᵥ v
  let q := u ⬝ᵥ u
  have hAdj : v ⬝ᵥ (Bᵀ *ᵥ u) = q := by
    rw [dotProduct_comm v, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  have hq : 0 ≤ q := by
    change 0 ≤ u ⬝ᵥ u
    rw [saturation_dot_self_eq_sum]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (u i)
  have hv : 0 ≤ v ⬝ᵥ v := by
    rw [saturation_dot_self_eq_sum]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  have hCauchy := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) v (Bᵀ *ᵥ u)
  change (v ⬝ᵥ (Bᵀ *ᵥ u))^2 ≤ (∑ i, (v i)^2) * ∑ i, ((Bᵀ *ᵥ u) i)^2 at hCauchy
  rw [← saturation_dot_self_eq_sum, ← saturation_dot_self_eq_sum, hAdj] at hCauchy
  have hProduct : q^2 ≤ (v ⬝ᵥ v) * (n * q) :=
    hCauchy.trans (mul_le_mul_of_nonneg_left (hUpper u) hv)
  change q ≤ n * (v ⬝ᵥ v)
  by_cases hqZero : q = 0
  · rw [hqZero]
    exact mul_nonneg hn hv
  · have hqPos : 0 < q := lt_of_le_of_ne hq (Ne.symm hqZero)
    apply le_of_mul_le_mul_right _ hqPos
    calc
      q * q = q^2 := by ring
      _ ≤ (v ⬝ᵥ v) * (n * q) := hProduct
      _ = (n * (v ⬝ᵥ v)) * q := by ring



theorem saturation_extend_unit_norm_bound {V : Type} [Fintype V] [DecidableEq V]
    (B : Matrix V V ℝ) (n : ℝ)
    (hUpper : ∀ u : V → ℝ, u ⬝ᵥ u = 1 →
      (B *ᵥ u) ⬝ᵥ (B *ᵥ u) ≤ n) :
    ∀ u : V → ℝ, (B *ᵥ u) ⬝ᵥ (B *ᵥ u) ≤ n * (u ⬝ᵥ u) := by
  intro u
  let q := u ⬝ᵥ u
  have hq : 0 ≤ q := by
    change 0 ≤ u ⬝ᵥ u
    rw [saturation_dot_self_eq_sum]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (u i)
  by_cases hZero : q = 0
  · have hAll : ∀ i, (u i)^2 = 0 := by
      refine fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j))).mp
        ((saturation_dot_self_eq_sum u).symm.trans hZero) i (Finset.mem_univ i)
    have hu : u = 0 := by
      ext i
      exact (sq_eq_zero_iff.mp (hAll i))
    simp [hu]
  · have hqPos : 0 < q := lt_of_le_of_ne hq (Ne.symm hZero)
    let r := Real.sqrt q
    have hrPos : 0 < r := Real.sqrt_pos.2 hqPos
    have hr : r * r = q := Real.mul_self_sqrt hq
    let w := r⁻¹ • u
    have hw : w ⬝ᵥ w = 1 := by
      change (r⁻¹ • u) ⬝ᵥ (r⁻¹ • u) = 1
      rw [smul_dotProduct, dotProduct_smul]
      change r⁻¹ * (r⁻¹ * q) = 1
      rw [← hr]
      field_simp
    have hScaled : B *ᵥ w = r⁻¹ • (B *ᵥ u) := by
      simp [w, Matrix.mulVec_smul]
    have huScaled := hUpper w hw
    rw [hScaled, smul_dotProduct, dotProduct_smul] at huScaled
    change r⁻¹ * (r⁻¹ * ((B *ᵥ u) ⬝ᵥ (B *ᵥ u))) ≤ n at huScaled
    change (B *ᵥ u) ⬝ᵥ (B *ᵥ u) ≤ n * q
    rw [← hr, ← mul_assoc]
    apply (div_le_iff₀ hrPos).mp
    apply (div_le_iff₀ hrPos).mp
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using huScaled

theorem saturation_gram_contraction_of_support {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U : Matrix V V ℝ) (x : V → ℝ) (n : ℝ)
    (hx : ∀ i, 0 < x i) (hn : 0 ≤ n)
    (hDiag : ∀ i, (Uᵀ * U) i i = 1)
    (hEdge : ∀ i j, G.Adj i j → (Uᵀ * U) i j = 0)
    (hSupport : ∀ y ∈ saturationThetaBody G, ∑ i, y i / x i ≤ n) :
    let B := U * Matrix.diagonal (fun i => (Real.sqrt (x i))⁻¹)
    (n • (1 : Matrix V V ℝ) - Bᵀ * B).PosSemidef := by
  dsimp only
  let D := Matrix.diagonal (fun i => (Real.sqrt (x i))⁻¹)
  let B := U * D
  change (n • (1 : Matrix V V ℝ) - Bᵀ * B).PosSemidef
  have hU (u : V → ℝ) (hu : u ⬝ᵥ u = 1) :
      (Bᵀ *ᵥ u) ⬝ᵥ (Bᵀ *ᵥ u) ≤ n := by
    have hPoint := hSupport _ (saturation_gram_projection G U u hu hDiag hEdge)
    have hB : Bᵀ *ᵥ u = D *ᵥ (Uᵀ *ᵥ u) := by
      rw [show Bᵀ = D * Uᵀ by simp [B, D, Matrix.transpose_mul], ← Matrix.mulVec_mulVec]
    rw [saturation_dot_self_eq_sum, hB]
    convert hPoint using 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [D, Matrix.mulVec_diagonal, mul_pow, inv_pow, Real.sq_sqrt (hx i).le]
    ring
  have hBound := saturation_transpose_norm_transfer B n hn
    (saturation_extend_unit_norm_bound Bᵀ n hU)
  have hHermitian : (Bᵀ * B).IsHermitian := by
    have hStar : Bᴴ = Bᵀ := by ext i j; simp
    rw [← hStar]
    exact Matrix.isHermitian_conjTranspose_mul_self B
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.PosSemidef.one.smul hn).isHermitian.sub hHermitian) ?_
  intro v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
    dotProduct_comm v ((B *ᵥ v) ᵥ* B), ← Matrix.dotProduct_mulVec]
  exact sub_nonneg.mpr (hBound v)



theorem saturation_feasible_from_theta_support {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V → ℝ) (t : ℝ)
    (hn : 0 < (Fintype.card V : ℝ)) (ht : 0 < t)
    (hx : ∀ i, 0 < x i) (hxBody : x ∈ saturationThetaBody G)
    (htBody : (fun _ => 1 / t) ∈ saturationThetaBody G)
    (hSupport : ∀ y ∈ saturationThetaBody G, ∑ i, y i / x i ≤ Fintype.card V) :
    ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (1 - X).PosSemidef ∧
      (∀ i j, G.Adj i j → X i j = 0) ∧
      (∑ i, ∑ j, X i j) = Fintype.card V ∧ X.trace ≤ t := by
  obtain ⟨Z, hDiag, hEdge, hDom⟩ := hxBody
  let n : ℝ := Fintype.card V
  let ones : V → ℝ := fun _ => 1
  let J := Matrix.vecMulVec ones ones
  have hXX : (Matrix.vecMulVec x x).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star x
  have hZ : Z.PosSemidef := by simpa only [sub_add_cancel] using hDom.add hXX
  obtain ⟨W, hW⟩ := saturation_gram_factor Z hZ
  let E := Matrix.diagonal (fun i => (Real.sqrt (x i))⁻¹)
  let D := Matrix.diagonal (fun i => (x i)⁻¹)
  let U := W * E
  let B := U * E
  let X := n⁻¹ • (D * Z * D)
  have hEntry (i j : V) : X i j = n⁻¹ * ((x i)⁻¹ * Z i j * (x j)⁻¹) := by
    simp [X, D, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hDStar : Dᴴ = D := by simp [D]
  have hEStar : Eᵀ = E := by simp [E]
  have hED : E * E = D := by
    rw [show E * E = Matrix.diagonal (fun i => (Real.sqrt (x i))⁻¹ * (Real.sqrt (x i))⁻¹) by
      simp [E, ← Matrix.diagonal_mul_diagonal]]
    congr
    funext i
    rw [← mul_inv, Real.mul_self_sqrt (hx i).le]
  have hU : Uᵀ * U = E * Z * E := by
    rw [hW, show Uᵀ = E * Wᵀ by simp [U, Matrix.transpose_mul, hEStar]]
    simp only [U, mul_assoc]
  have hB : Bᵀ * B = D * Z * D := by
    have hb : B = W * D := by simp only [B, U, mul_assoc, hED]
    rw [hb, hW, Matrix.transpose_mul, show Dᵀ = D by simp [D]]
    simp only [mul_assoc]
  have hUdiag (i : V) : (Uᵀ * U) i i = 1 := by
    rw [hU]
    simp only [E, Matrix.diagonal_mul, Matrix.mul_diagonal, hDiag]
    field_simp [(Real.sqrt_pos.mpr (hx i)).ne']
    nlinarith [Real.sq_sqrt (hx i).le]
  have hUedge (i j : V) (hij : G.Adj i j) : (Uᵀ * U) i j = 0 := by
    simp [hU, E, Matrix.diagonal_mul, Matrix.mul_diagonal, hEdge i j hij]
  have hScaled : (n • (1 : Matrix V V ℝ) - D * Z * D).PosSemidef := by
    have hc := saturation_gram_contraction_of_support G U x n hx hn.le hUdiag hUedge hSupport
    change (n • (1 : Matrix V V ℝ) - Bᵀ * B).PosSemidef at hc
    rwa [hB] at hc
  have hX : X.PosSemidef := by
    have hDZ : (D * Z * D).PosSemidef := by
      simpa only [hDStar] using hZ.mul_mul_conjTranspose_same D
    exact hDZ.smul (inv_nonneg.mpr hn.le)
  have hContract : ((1 : Matrix V V ℝ) - X).PosSemidef := by
    have hn' : 0 < n := hn
    have h := hScaled.smul (inv_nonneg.mpr hn'.le)
    simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hn'.ne', one_smul, X] using h
  have hLower : (X - n⁻¹ • J).PosSemidef := by
    have hD := (hDom.mul_mul_conjTranspose_same D).smul (inv_nonneg.mpr hn.le)
    have hDx : D *ᵥ x = ones := by
      ext i
      simp [D, Matrix.mulVec_diagonal, (hx i).ne', ones]
    rw [hDStar, mul_sub, sub_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      ← Matrix.mulVec_transpose, show Dᵀ = D by simp [D], hDx, smul_sub] at hD
    exact hD
  have hMany : ones ⬝ᵥ ones = n := by simp [ones, dotProduct, n]
  have hObjective (M : Matrix V V ℝ) : ones ⬝ᵥ (M *ᵥ ones) = ∑ i, ∑ j, M i j := by
    simp [dotProduct, Matrix.mulVec, ones]
  have hDown := hContract.dotProduct_mulVec_nonneg ones
  have hUp := hLower.dotProduct_mulVec_nonneg ones
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hMany, J, Matrix.vecMulVec_mulVec,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at hDown hUp
  rw [show n⁻¹ * (n * n) = n by field_simp [hn.ne']] at hUp
  refine ⟨X, hX, hContract, ?_, ?_, ?_⟩
  · intro i j hij
    simp [hEntry, hEdge i j hij]
  · rw [← hObjective]
    linarith
  · have hconst : ∑ i, (x i)⁻¹ ≤ n * t := by
      have h := hSupport _ htBody
      have he (i : V) : (1 / t) / x i = t⁻¹ * (x i)⁻¹ := by ring
      simp only [he, ← Finset.mul_sum] at h
      exact (div_le_iff₀ ht).mp (by simpa only [div_eq_mul_inv, mul_comm] using h)
    have hTrace : X.trace = n⁻¹ * ∑ i, (x i)⁻¹ := by
      simp only [Matrix.trace, Matrix.diag, hEntry, hDiag, ← Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [inv_mul_cancel₀ (hx i).ne', one_mul]
    rw [hTrace, mul_comm, ← div_eq_mul_inv]
    have hn' : 0 < n := hn
    exact (div_le_iff₀ hn').mpr (by simpa only [mul_comm] using hconst)

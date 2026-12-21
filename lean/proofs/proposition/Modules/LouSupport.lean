-- Based on Fangqi Lou, A Lovász Theta Bound for a Graph Saturation Parameter.
-- https://zenodo.org/records/23044291

import LouProjection

open scoped Matrix BigOperators
open Set

theorem saturation_thetaBody_convex {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Convex ℝ (saturationThetaBody G) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨X, hXd, hXe, hXp⟩ := hx
  obtain ⟨Y, hYd, hYe, hYp⟩ := hy
  refine ⟨a • X + b • Y, ?_, ?_, ?_⟩
  · intro i
    simp [hXd, hYd]
  · intro i j hij
    simp [hXe i j hij, hYe i j hij]
  · have hR : (Matrix.vecMulVec (x - y) (x - y)).PosSemidef := by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (x - y)
    convert ((hXp.smul ha).add (hYp.smul hb)).add (hR.smul (mul_nonneg ha hb)) using 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    have hca : a - a^2 = a*b := by nlinarith [congrArg (fun t => a*t) hab]
    have hcb : b - b^2 = a*b := by nlinarith [congrArg (fun t => b*t) hab]
    calc
      _ = a*(X i j - x i*x j) + b*(Y i j - y i*y j) +
          (a-a^2)*(x i*x j) + (b-b^2)*(y i*y j) -
          a*b*(x i*y j+y i*x j) := by ring
      _ = _ := by rw [hca, hcb]; ring

def saturationWitnessPairs {V : Type} [Fintype V] (G : SimpleGraph V) :
    Set ((V → ℝ) × Matrix V V ℝ) :=
  {p | (∀ i, p.2 i i = p.1 i) ∧
    (∀ i j, G.Adj i j → p.2 i j = 0) ∧
    (p.2 - Matrix.vecMulVec p.1 p.1).PosSemidef}

theorem saturation_witness_coords {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x : V → ℝ} {Z : Matrix V V ℝ} (h : (x,Z) ∈ saturationWitnessPairs G) :
    (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∀ i j, |Z i j| ≤ 1) := by
  change (∀ i, Z i i = x i) ∧ (∀ i j, G.Adj i j → Z i j = 0) ∧
    (Z - Matrix.vecMulVec x x).PosSemidef at h
  obtain ⟨hDiag, _, hDom⟩ := h
  have hDiagBound (i : V) : 0 ≤ x i - (x i)^2 := by
    have hi := hDom.diag_nonneg (i := i)
    simpa only [Matrix.sub_apply, Matrix.vecMulVec_apply, hDiag, pow_two] using hi
  have hx (i : V) : 0 ≤ x i ∧ x i ≤ 1 := by
    constructor
    · nlinarith [hDiagBound i, sq_nonneg (x i)]
    · by_contra! hh
      nlinarith [mul_pos (zero_lt_one.trans hh) (sub_pos.mpr hh), hDiagBound i]
  refine ⟨hx, ?_⟩
  have hR : (Matrix.vecMulVec x x).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star x
  have hZ : Z.PosSemidef := by simpa only [sub_add_cancel] using hDom.add hR
  obtain ⟨W, hW⟩ := saturation_gram_factor Z hZ
  intro i j
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
    (fun k => W k i) (fun k => W k j)
  have hCS' : ((Wᵀ * W) i j)^2 ≤ (Wᵀ * W) i i * (Wᵀ * W) j j := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hCS
  rw [← hW, hDiag, hDiag] at hCS'
  have hBound : x i * x j ≤ 1 := by
    nlinarith [mul_le_mul (hx i).2 (hx j).2 (hx j).1 (zero_le_one : (0:ℝ) ≤ 1)]
  rw [abs_le]
  constructor
  · by_contra! hh
    nlinarith [hCS'.trans hBound, mul_pos (show 0 < -(Z i j) - 1 by linarith)
      (show 0 < -(Z i j) + 1 by linarith)]
  · by_contra! hh
    nlinarith [hCS'.trans hBound, mul_pos (sub_pos.mpr hh) (by linarith : 0 < Z i j + 1)]

theorem saturation_witnessPairs_compact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : IsCompact (saturationWitnessPairs G) := by
  let box : Set (Matrix V V ℝ) :=
    Set.pi Set.univ (fun _ : V => Set.pi Set.univ (fun _ : V => Icc (-1 : ℝ) 1))
  let K : Set ((V → ℝ) × Matrix V V ℝ) := (Icc 0 1 : Set (V → ℝ)) ×ˢ box
  have hBox : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hK : IsCompact K := isCompact_Icc.prod hBox
  apply hK.of_isClosed_subset
  · have hClosed :
        IsClosed {Z : Matrix V V ℝ | Z.PosSemidef} := Matrix.posSemidef_is_closed
    have hDiag : IsClosed {p : (V → ℝ) × Matrix V V ℝ | ∀ i, p.2 i i = p.1 i} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
    have hEdges :
        IsClosed {p : (V → ℝ) × Matrix V V ℝ | ∀ i j, G.Adj i j → p.2 i j = 0} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) continuous_const
    have hPSD : IsClosed {p : (V → ℝ) × Matrix V V ℝ |
        (p.2 - Matrix.vecMulVec p.1 p.1).PosSemidef} := by
      apply hClosed.preimage
      have hOuter : Continuous (fun p : (V → ℝ) × Matrix V V ℝ =>
          Matrix.vecMulVec p.1 p.1) := by
        apply continuous_pi fun i => continuous_pi fun j => ?_
        change Continuous (fun p : (V → ℝ) × Matrix V V ℝ => p.1 i * p.1 j)
        fun_prop
      exact continuous_snd.sub hOuter
    exact hDiag.inter (hEdges.inter hPSD)
  · rintro ⟨x, Z⟩ hp
    obtain ⟨hx, hZ⟩ := saturation_witness_coords hp
    exact ⟨⟨fun i => (hx i).1, fun i => (hx i).2⟩,
      fun i _ j _ => abs_le.mp (hZ i j)⟩

theorem saturation_thetaBody_compact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : IsCompact (saturationThetaBody G) := by
  have hc := (saturation_witnessPairs_compact G).image continuous_fst
  convert hc using 1
  ext x
  constructor
  · rintro ⟨Z, hZ⟩
    exact ⟨(x, Z), hZ, rfl⟩
  · rintro ⟨⟨y, Z⟩, hZ, rfl⟩
    exact ⟨Z, hZ⟩



theorem saturation_thetaBody_uniform_positive {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 0 < (Fintype.card V : ℝ)) :
    (fun _ => (Fintype.card V : ℝ)⁻¹) ∈ saturationThetaBody G := by
  let n : ℝ := Fintype.card V
  have hn' : 0 < n := hn
  let c := n⁻¹
  let x : V → ℝ := fun _ => c
  let u : V → ℝ := fun _ => (Real.sqrt n)⁻¹
  have hSqrt : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
  have hSqrt0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn').ne'
  have hu2 : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = c := by
    rw [← mul_inv, hSqrt]
  have hu : u ⬝ᵥ u = 1 := by
    simp only [dotProduct, u, hu2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change n * n⁻¹ = 1
    exact mul_inv_cancel₀ hn'.ne'
  have hx : (c • ((1 : Matrix V V ℝ) - Matrix.vecMulVec u u)).PosSemidef :=
    (saturation_projector_complement u hu).smul (inv_nonneg.mpr hn'.le)
  refine ⟨c • (1 : Matrix V V ℝ), ?_, ?_, ?_⟩
  · intro i
    simp [c, n]
  · intro i j hij
    simp [hij.ne]
  · convert hx using 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    change c * (1 : Matrix V V ℝ) i j - c*c =
      c * ((1 : Matrix V V ℝ) i j - (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹)
    rw [hu2]
    ring

theorem saturation_thetaBody_support_exists {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 0 < (Fintype.card V : ℝ)) :
    ∃ x ∈ saturationThetaBody G, (∀ i, 0 < x i) ∧
      ∀ y ∈ saturationThetaBody G, ∑ i, y i / x i ≤ (Fintype.card V : ℝ) := by
  let n : ℝ := Fintype.card V
  let body := saturationThetaBody G
  let P := fun (x : V → ℝ) => ∏ i, x i
  have hUnif : (fun _ => n⁻¹) ∈ body := saturation_thetaBody_uniform_positive G hn
  have hPos (z : V → ℝ) (hz : z ∈ body) (i : V) : 0 ≤ z i := by
    obtain ⟨Z, hZ⟩ := hz
    have hw : (z, Z) ∈ saturationWitnessPairs G := hZ
    exact ((saturation_witness_coords hw).1 i).1
  obtain ⟨x, hx, hMax⟩ := (saturation_thetaBody_compact G).exists_isMaxOn
    ⟨(fun _ => n⁻¹), hUnif⟩ (by
      apply Continuous.continuousOn
      fun_prop : ContinuousOn P body)
  have hUniformProduct : 0 < P (fun _ => n⁻¹) := by
    exact Finset.prod_pos (fun _ _ => inv_pos.mpr hn)
  have hProduct : 0 < P x := hUniformProduct.trans_le (hMax hUnif)
  have hxPos (i : V) : 0 < x i := by
    by_contra! h
    have hz : x i = 0 := le_antisymm h (hPos x hx i)
    exact hProduct.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  refine ⟨x, hx, hxPos, ?_⟩
  intro y hy
  let f := fun t : ℝ => ∏ i, (1 + t * (y i / x i - 1))
  let I := Icc (0 : ℝ) 1
  have hf0 : f 0 = 1 := by simp [f]
  have hMaxOn : IsMaxOn f I 0 := by
    intro t ht
    have ht' : 0 ≤ t ∧ t ≤ 1 := ht
    have hLine := saturation_thetaBody_convex G hx hy (sub_nonneg.mpr ht'.2) ht'.1
      (show 1 - t + t = 1 by ring)
    have hProd := hMax hLine
    have hRatio : f t = P ((1 - t) • x + t • y) / P x := by
      change (∏ i, (1 + t * (y i / x i - 1))) =
        (∏ i, ((1 - t) • x + t • y) i) / (∏ i, x i)
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro i _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [(hxPos i).ne']
      ring
    change f t ≤ f 0
    rw [hf0, hRatio]
    exact (div_le_one₀ hProduct).mpr hProd
  have hDeriv : HasDerivAt f (∑ i, (y i / x i - 1)) 0 := by
    have hEach (i : V) :
        HasDerivAt (fun t : ℝ => 1 + t * (y i / x i - 1)) (y i / x i - 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y i / x i - 1)).const_add 1
    simpa [f] using HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => hEach i
  have htangent : (1 : ℝ) ∈ posTangentConeAt I 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    simp [I]
  have hNonpos := hMaxOn.isLocalMaxOn.hasFDerivWithinAt_nonpos
    hDeriv.hasFDerivAt.hasFDerivWithinAt htangent
  have hSum : (∑ i, (y i / x i - 1)) ≤ 0 := by simpa using hNonpos
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hSum
  linarith

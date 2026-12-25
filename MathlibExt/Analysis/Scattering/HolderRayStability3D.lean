/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadraticRayRigidity3D

/-!
# Hölder stability in semigeodesic gauge from two-sided ray bounds (BR-STAB-3D, rung S1)

`QuadraticRayRigidity3D.exists_gauge_rigidity_of_ray_le` shows `f = 0` when `0 ≤ I f ≤ C₀ M²`.
Here the boundary data are only close: `-η ≤ I f ≤ C₀ M² + η`. Then

  `|f| ≤ C η^{1/10}`

for every symmetric `f` supported in `K`, in semigeodesic gauge `f(∂₀, ·) = 0`, with sixteenth
derivatives at most `ε`. The constants `ε` and `C` depend only on the background, `Ω`, `K` and `C₀`.

Route: the Glaeser bound `|∇_s I f|² ≤ C M (I f + η)` (shifted form of
`CurvedRaySmall3D.exists_fderiv_ray_sq_le`) gives the ray energy `≤ C (M³ + η)`; with the gauge
estimate and the mass bound, `N₀¹⁰ ≤ A N₂⁵ N₁⁶ + P' η`. The first term is absorbed exactly as in the
rigidity proof; the second gives `N₀ ≤ (P η)^{1/10}`.

On paper: Stefanov–Uhlmann, Duke 2004 / JAMS 2005 (Hölder stability of boundary rigidity). This
file is the gauge-fixed analytic core only; the passage from `|d_g - d_{g₀}| ≤ η` to the ray bounds
and the gauge for `η > 0` are later rungs.

## Main results
* `exists_fderiv_ray_sq_le_shift`: `|∇_s I f|² ≤ C M (I f + η)` when `I f ≥ -η`.
* `exists_gauge_holder_of_ray_bounds`: the Hölder estimate.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.HolderRayStability3D

open Real Metric Set Filter MeasureTheory
open scoped _root_.Topology NNReal ENNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D (band)
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (ConvexFoliation)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
open MathlibExt.Analysis.Scattering.CurvedPestovStability3D (rayTensor homExt dirMap)
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (sphereLift sphMeas curvForm)
open MathlibExt.Analysis.Scattering.CurvedGaugeRigidity3D (pd exists_gauge_stability)
open MathlibExt.Analysis.Scattering.CurvedRayAverage3D
open MathlibExt.Analysis.Scattering.CurvedRaySmall3D
open MathlibExt.Analysis.Scattering.LocalGaugeRigidity3D
open MathlibExt.Analysis.Scattering.QuadraticRayRigidity3D (one_le_of_logConvex_sixteen)

noncomputable section

local notation "P3" => ConformalGeodesicFlow3D.Phase 3
local notation "E3" => ConformalGeodesicFlow3D.Ed 3

section Shift

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- **Shifted Glaeser bound.** If `I f ≥ -η` on `Ω`, then `|∇_s I f|² ≤ C M (I f + η)`, with the
same constant for every `η`. -/
theorem exists_fderiv_ray_sq_le_shift {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    (hfol : ConvexFoliation μ hR h) {Ω : Set E3} (hΩ : Ω = {x | h x < 0})
    (hΩR : Ω ⊆ closedBall 0 R) (hsc : StrictlyConvexOver μ hR h (closure Ω))
    {K : Set E3} (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 2 (f i j)) →
      (∀ i j x, f i j x ≠ 0 → x ∈ K) → ∀ M : ℝ, 0 ≤ M →
      (∀ i j, ∀ m : ℕ, m ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) →
      ∀ η : ℝ, (∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → -η ≤ rayTensor hμ hR f x s) →
      ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → rayTensor hμ hR f x s ≤ C * M ∧
        ‖fderiv ℝ (rayTensor hμ hR f x) s‖ ^ 2 ≤ C * M * (rayTensor hμ hR f x s + η) := by
  have hΩb : Bornology.IsBounded Ω := isBounded_closedBall.subset hΩR
  obtain ⟨T, hT0, hU⟩ := exists_uniformExit_of_strictlyConvexOver hμ hR hh hΩ hΩb hsc
  set S : Set (P3 × ℝ) := (closedBall (0 : E3) R ×ˢ closedBall (0 : E3) 2) ×ˢ Icc (-T) T with hSdef
  have hS : IsCompact S := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod
    isCompact_Icc
  have hSc : Convex ℝ S := ((convex_closedBall _ _).prod (convex_closedBall _ _)).prod
    (convex_Icc _ _)
  have hTr := contDiff_traj hμ hR
  have hX : ContDiff ℝ 2 fun z => (traj hμ hR z).1 := contDiff_fst.comp hTr
  have hV : ∀ i, ContDiff ℝ 2 fun z => (traj hμ hR z).2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_snd.comp hTr)
  set a : Fin 3 → Fin 3 → P3 × ℝ → ℝ := fun i j z => (traj hμ hR z).2 i * (traj hμ hR z).2 j
    with ha
  have haC : ∀ i j, ContDiff ℝ 2 (a i j) := fun i j => (hV i).mul (hV j)
  choose c hc0 hc using fun i j => exists_comp_taylor hS hSc hX (haC i j)
  set c' := ∑ i, ∑ j, c i j with hc'
  have hc'0 : 0 ≤ c' := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hc0 i j
  refine ⟨4 * ((2 * T + 1) * c'), by positivity, fun f hf hfK M hM hfM η hI x hx s hs => ?_⟩
  set g : Fin 3 → Fin 3 → P3 × ℝ → ℝ := fun i j z => a i j z * f i j (traj hμ hR z).1 with hg
  have hgC : ∀ i j, ContDiff ℝ 2 (g i j) := fun i j => (haC i j).mul ((hf i j).comp hX)
  set G : P3 × ℝ → ℝ := fun z => ∑ i, ∑ j, g i j z with hG
  set G' : P3 × ℝ → (P3 × ℝ →L[ℝ] ℝ) := fun z => ∑ i, ∑ j, fderiv ℝ (g i j) z with hG'
  have hGc : Continuous G := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hgC i j).continuous
  have hG'c : Continuous G' := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hgC i j).continuous_fderiv (by norm_num)
  have sum2 : ∀ (u : Fin 3 → Fin 3 → ℝ), (∀ i j, u i j ≤ c i j * M) →
      ∑ i, ∑ j, u i j ≤ c' * M := fun u hu => by
    rw [hc', Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => hu i j
  have b0 : ∀ z ∈ S, |G z| ≤ c' * M := fun z hz =>
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      Finset.abs_sum_le_sum_abs _ _)).trans
      (sum2 _ fun i j => (hc i j (f i j) (hf i j) M hM (hfM i j) z hz).1)
  have b1 : ∀ z ∈ S, ‖G' z‖ ≤ c' * M := fun z hz =>
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)).trans
      (sum2 _ fun i j => (hc i j (f i j) (hf i j) M hM (hfM i j) z hz).2.1)
  have b2 : ∀ z ∈ S, ∀ y ∈ S, |G y - G z - G' z (y - z)| ≤ c' * M * ‖y - z‖ ^ 2 := by
    intro z hz y hy
    have e : G y - G z - G' z (y - z) =
        ∑ i, ∑ j, (g i j y - g i j z - fderiv ℝ (g i j) z (y - z)) := by
      simp only [hG, hG', _root_.sum_apply, Finset.sum_sub_distrib]
    rw [e]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      Finset.abs_sum_le_sum_abs _ _)).trans ((Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ =>
          (hc i j (f i j) (hf i j) M hM (hfM i j) z hz).2.2 y hy).trans ?_)
    simp only [← Finset.sum_mul]
    exact le_rfl
  -- the ray transform as an integral over the window
  have hray : ∀ ξ : E3, 1 / 2 ≤ ‖ξ‖ → rayTensor hμ hR f x ξ = ∫ t in (-T)..T, G ((x, ξ), t) := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hξ; norm_num at hξ
    have h1 : ∀ t, G ((x, ξ), t) = CurvedTensorTomographyWiring3D.tensorDatum μ cut f
        (conformalGeodesicFlow hμ hR t (sphereLift μ (x, ‖ξ‖⁻¹ • ξ))) := fun t => by
      have hE : conformalEnergy μ (sphereLift μ (x, ‖ξ‖⁻¹ • ξ)) = 1 := by
        rw [CurvedPestovFlowSolution3D.conformalEnergy_sphereLift]
        simp only [norm_smul, norm_inv, norm_norm]
        rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ0), one_pow]
      rw [CurvedTensorTomographyWiring3D.tensorDatum, conformalGeodesicFlow_energy, hE, cut_one,
        one_mul]
      simp only [hG, hg, ha, traj, normMap_eq (q := (x, ξ)) hξ]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : rayTensor hμ hR f x ξ = ∫ t, G ((x, ξ), t) := by
      simp only [rayTensor, hG, hg, ha, traj, normMap_eq (q := (x, ξ)) hξ]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h2, intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    rw [h1]
    refine eq_zero_of_le_abs hμ hR hh hfol hΩ hU
      (fun p hp => (tensorDatum_support le_rfl le_rfl (fun _ => cut_band) hfK p hp).1)
      (fun p hp => hKΩ (tensorDatum_support le_rfl le_rfl (fun _ => cut_band) hfK p hp).2)
      (subset_closure hx) ?_
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht | ht
    · linarith [neg_le_abs t]
    · linarith [le_abs_self t]
  have hnn : ∀ ξ : E3, 1 / 2 ≤ ‖ξ‖ → -η ≤ rayTensor hμ hR f x ξ := fun ξ hξ => by
    have hξ0 : ‖ξ‖ ≠ 0 := by linarith
    have h1 : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hξ0]
    have h2 := hI x hx _ h1
    simp only [rayTensor, h1, inv_one, one_smul] at h2
    exact h2
  have hxR : x ∈ closedBall (0 : E3) R := hΩR hx
  have hmem : ∀ ξ : E3, ‖ξ‖ ≤ 2 → ∀ t ∈ Icc (-T) T, ((x, ξ), t) ∈ S := fun ξ hξ t ht =>
    ⟨⟨hxR, by simpa using hξ⟩, ht⟩
  -- the derivative
  let ι : E3 →L[ℝ] P3 × ℝ := (ContinuousLinearMap.inl ℝ P3 ℝ).comp (ContinuousLinearMap.inr ℝ E3 E3)
  have hι : ∀ v, ι v = ((0, v), 0) := fun v => rfl
  have hιn : ∀ v, ‖ι v‖ = ‖v‖ := fun v => by simp [hι, Prod.norm_def]
  have hLc : Continuous fun t : ℝ => (G' ((x, s), t)).comp ι :=
    (hG'c.comp (by fun_prop : Continuous fun t : ℝ => ((x, s), t))).clm_comp continuous_const
  set L : E3 →L[ℝ] ℝ := ∫ t in (-T)..T, (G' ((x, s), t)).comp ι with hL
  set b := c' * M with hb
  have hb0 : 0 ≤ b := by positivity
  have hLn : ‖L‖ ≤ 2 * T * b := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T) (C := b)
      (f := fun t => (G' ((x, s), t)).comp ι) fun t ht => by
        rw [uIoc_of_le (by linarith)] at ht
        refine ContinuousLinearMap.opNorm_le_bound _ hb0 fun v => ?_
        rw [ContinuousLinearMap.comp_apply, ← hιn v]
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (b1 _ (hmem s (by linarith) t ⟨ht.1.le, ht.2⟩)) (norm_nonneg _))
    rw [show T - -T = 2 * T by ring, abs_of_nonneg (by linarith)] at this
    linarith
  set B := (2 * T + 1) * b with hB
  have hB0 : 0 ≤ B := by positivity
  have taylor : ∀ v : E3, ‖v‖ ≤ 1 / 2 →
      |rayTensor hμ hR f x (s + v) - rayTensor hμ hR f x s - L v| ≤ B * ‖v‖ ^ 2 := by
    intro v hv
    have n1 : 1 / 2 ≤ ‖s + v‖ := by
      have := norm_sub_norm_le s (-v); rw [norm_neg, sub_neg_eq_add] at this; linarith
    have n2 : ‖s + v‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
    have i1 : ∀ ξ : E3, IntervalIntegrable (fun t => G ((x, ξ), t)) volume (-T) T := fun ξ =>
      (hGc.comp (by fun_prop : Continuous fun t : ℝ => ((x, ξ), t))).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => (G' ((x, s), t)).comp ι) volume (-T) T :=
      hLc.intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun t => (G' ((x, s), t)).comp ι v) volume (-T) T :=
      (hLc.clm_apply continuous_const).intervalIntegrable _ _
    rw [hray _ n1, hray s (by linarith), hL, ContinuousLinearMap.intervalIntegral_apply i2,
      ← intervalIntegral.integral_sub (i1 _) (i1 _),
      ← intervalIntegral.integral_sub ((i1 _).sub (i1 _)) i3]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T)
      (C := b * ‖v‖ ^ 2)
      (f := fun t => G ((x, s + v), t) - G ((x, s), t) - (G' ((x, s), t)).comp ι v) fun t ht => by
        rw [uIoc_of_le (by linarith)] at ht
        have ht' : t ∈ Icc (-T) T := ⟨ht.1.le, ht.2⟩
        have h3 := b2 _ (hmem s (by linarith) t ht') _ (hmem (s + v) n2 t ht')
        have e : (((x, s + v), t) : P3 × ℝ) - ((x, s), t) = ι v := by simp [hι]
        rw [e, hιn] at h3
        exact h3
    rw [show T - -T = 2 * T by ring, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * T)] at this
    refine this.trans ?_
    rw [hB]; nlinarith [mul_nonneg hb0 (sq_nonneg ‖v‖)]
  have hder : HasFDerivAt (rayTensor hμ hR f x) L s := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun v : E3 => ‖v‖ ^ 2) ?_
      (Asymptotics.isLittleO_norm_pow_id one_lt_two)
    refine Asymptotics.IsBigO.of_bound B ?_
    filter_upwards [closedBall_mem_nhds (0 : E3) (by norm_num : (0 : ℝ) < 1 / 2)] with v hv
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v‖)]
    exact taylor v (by simpa using hv)
  have hs2 : 1 / 2 ≤ ‖s‖ := by linarith
  set J := rayTensor hμ hR f x s with hJ
  have hJ0 : 0 ≤ J + η := by linarith [hnn s hs2]
  have hJB : J ≤ B := by
    rw [hJ, hray s hs2]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T) (C := b)
      (f := fun t => G ((x, s), t)) fun t ht => by
        rw [uIoc_of_le (by linarith)] at ht
        exact b0 _ (hmem s (by linarith) t ⟨ht.1.le, ht.2⟩)
    rw [show T - -T = 2 * T by ring, abs_of_nonneg (by linarith)] at this
    refine (le_abs_self _).trans (this.trans ?_)
    rw [hB]; nlinarith
  have hLB : ‖L‖ ≤ B := hLn.trans (by rw [hB]; nlinarith)
  have land : ∀ e : E3, ‖e‖ = 1 → (L e) ^ 2 ≤ 4 * B * (J + η) := by
    intro e he
    have hl : |L e| ≤ B := by
      have := L.le_opNorm e; rw [he, mul_one] at this; exact this.trans hLB
    rcases hB0.eq_or_lt with h0 | hBp
    · have : L e = 0 := abs_nonpos_iff.1 (by rw [h0]; exact hl)
      rw [this, ← h0]; simp
    set τ := -(L e) / (2 * B) with hτ
    have hτ1 : |τ| ≤ 1 / 2 := by
      rw [hτ, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * B), div_le_iff₀ (by positivity)]
      linarith
    have hv : ‖τ • e‖ = |τ| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    have h1 := (abs_le.1 (taylor (τ • e) (by rw [hv]; exact hτ1))).2
    have h2 := hnn (s + τ • e) (by
      have := norm_sub_norm_le s (-(τ • e)); rw [norm_neg, sub_neg_eq_add, hv] at this; linarith)
    rw [hv, sq_abs, map_smul, smul_eq_mul] at h1
    have h3 : 0 ≤ J + η + τ * L e + B * τ ^ 2 := by linarith
    have h4 : J + η + τ * L e + B * τ ^ 2 = J + η - (L e) ^ 2 / (4 * B) := by
      rw [hτ]; field_simp; ring
    rw [h4, sub_nonneg, div_le_iff₀ (by positivity)] at h3
    linarith
  rw [hder.fderiv]
  have e1 : 4 * ((2 * T + 1) * c') * M = 4 * B := by rw [hB, hb]; ring
  rw [e1]
  refine ⟨by linarith, ?_⟩
  have hr0 : 0 ≤ 4 * B * (J + η) := mul_nonneg (by positivity) hJ0
  have hop : ‖L‖ ≤ √(4 * B * (J + η)) := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _) fun e he => ?_
    rw [Real.norm_eq_abs]; exact Real.abs_le_sqrt (land e he)
  calc ‖L‖ ^ 2 ≤ √(4 * B * (J + η)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = 4 * B * (J + η) := Real.sq_sqrt hr0

end Shift

section Holder

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

set_option maxHeartbeats 1600000 in
-- the proof is one long chain of estimates with many local constants
/-- **Hölder stability from two-sided ray bounds.** For every `C₀` there are `ε > 0` and `C ≥ 0`
such that a symmetric `f` supported in `K`, with `f(∂₀, ·) = 0` and sixteenth derivatives at most
`ε`, satisfies `|f| ≤ C η^{1/10}` whenever `-η ≤ I f` and `I f ≤ C₀ M² + η` for every `M` that
bounds `f` and its derivatives of order at most two. At `η = 0` this is
`exists_gauge_rigidity_of_ray_le`. -/
theorem exists_gauge_holder_of_ray_bounds (hμ1 : ∀ i, i ≠ 0 → ∀ x, pd i μ x = 0)
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h) {Ω : Set E3}
    (hΩ : Ω = {x | h x < 0}) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) {K : Set E3} (hKc : IsCompact K) (hKΩ : K ⊆ Ω)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ,
      (∀ i j, ContDiff ℝ 16 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ j x, f 0 j x = 0) →
      (∀ i j x, ‖iteratedFDeriv ℝ 16 (f i j) x‖ ≤ ε) → ∀ η : ℝ, 0 ≤ η →
      (∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → -η ≤ rayTensor hμ hR f x s) →
      (∀ M : ℝ, 0 ≤ M → (∀ i j, ∀ m : ℕ, m ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) →
        ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → rayTensor hμ hR f x s ≤ C₀ * M ^ 2 + η) →
        ∀ i j x, |f i j x| ≤ C * η ^ (1 / 10 : ℝ) := by
  have hΩo : IsOpen Ω := by rw [hΩ]; exact isOpen_lt hh.continuous continuous_const
  have hΩfin : volume Ω ≠ ⊤ := ((measure_mono hΩR).trans_lt measure_closedBall_lt_top).ne
  obtain ⟨C₁, hC₁, hst⟩ := exists_gauge_stability hμ hR hμ1 hK hh hfol hΩ hΩc hΩR hsc hKc hKΩ
  obtain ⟨C₂, hC₂, hgl⟩ := exists_fderiv_ray_sq_le_shift hμ hR hh hfol hΩ hΩR hsc hKΩ
  have hμc := hμ.continuous
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
    hμc.continuousOn
  set D := 2 * R + 1 with hD
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 ≤ D := by linarith
  set m := Real.exp (-B) with hm
  have hm0 : 0 < m := Real.exp_pos _
  set v := volume.real (ball (0 : E3) 1) with hv
  have hv0 : 0 < v := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set V := volume.real Ω * sphMeas.real univ with hV
  have hV0 : 0 ≤ V := by positivity
  set c := (32 / (m * v)) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set A := c * (C₁ * V * (2 * (2 * C₂ * C₀)) * (D ^ 2) ^ 5) with hA
  have hA0 : 0 ≤ A := by positivity
  set S := 8 ^ 10 * 8 ^ 105 * A * 9 + 1 with hS
  have hS0 : 0 < S := by positivity
  set ε := S⁻¹ / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hεS : ε * S < 1 := by rw [hε]; field_simp; norm_num
  set Λ := D ^ 16 * (9 * ε) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set Λ' := D ^ 2 * Λ with hΛ'
  have hΛ'0 : 0 ≤ Λ' := by positivity
  set Kη := 3 * C₂ * Λ' + C₀ * Λ' ^ 2 + 1 with hKη
  have hKη0 : 0 ≤ Kη := by positivity
  set P := c * (C₁ * V * (2 * Kη) * (D ^ 2) ^ 2) * Λ ^ 8 with hP
  have hP0 : 0 ≤ P := by positivity
  set Cf := max (P ^ (1 / 10 : ℝ)) Λ with hCf
  have hCf0 : 0 ≤ Cf := hΛ0.trans (le_max_right _ _)
  refine ⟨ε, hε0, Cf, hCf0, fun f hf hfs hfK hfg hf9 η hη hlo hup => ?_⟩
  have hηr : 0 ≤ η ^ (1 / 10 : ℝ) := Real.rpow_nonneg hη _
  by_cases hz : ∀ i j x, f i j x = 0
  · intro i j x; rw [hz i j x, abs_zero]; exact mul_nonneg hCf0 hηr
  push Not at hz
  obtain ⟨i₀, j₀, x₁, hx₁⟩ := hz
  -- one vector-valued map
  set F : E3 → (Fin 3 → Fin 3 → ℝ) := fun x i j => f i j x with hF
  have hFc : ContDiff ℝ (16 : ℕ) F := contDiff_pi.2 fun i => contDiff_pi.2 fun j => by
    exact_mod_cast hf i j
  have hFK : ∀ x, F x ≠ 0 → x ∈ K := fun x hx => by
    by_contra hxK
    refine hx (funext fun i => funext fun j => ?_)
    by_contra h0; exact hxK (hfK i j x h0)
  have hts : tsupport F ⊆ K := closure_minimal (fun x hx => hFK x hx) hKc.isClosed
  have hFcs : HasCompactSupport F := hKc.of_isClosed_subset (isClosed_tsupport F) hts
  have htsR : tsupport F ⊆ closedBall 0 R := hts.trans (hKΩ.trans hΩR)
  have hex : ∀ j : ℕ, ∃ x₀, j ≤ 16 → ∀ x, ‖iteratedFDeriv ℝ j F x‖ ≤ ‖iteratedFDeriv ℝ j F x₀‖ :=
    fun j => by
      by_cases hj : j ≤ 16
      · obtain ⟨x₀, h0⟩ := exists_max_iteratedFDeriv hFc hFcs hj
        exact ⟨x₀, fun _ => h0⟩
      · exact ⟨0, fun h0 => absurd h0 hj⟩
  choose X hX using hex
  set N : ℕ → ℝ := fun j => ‖iteratedFDeriv ℝ j F (X j)‖ with hN
  have hNs : ∀ j < 16, N j ≤ D * N (j + 1) := fun j hj =>
    iteratedFDeriv_le_succ hFc hR htsR hj (hX (j + 1) hj) _
  have hN0 : 0 < N 0 := by
    refine lt_of_lt_of_le (norm_pos_iff.2 fun h0 => hx₁ ?_) (hX 0 (by norm_num) x₁)
    have h1 : ‖F x₁‖ = 0 := by rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ), h0, norm_zero]
    exact congrFun (congrFun (norm_eq_zero.1 h1) i₀) j₀
  have hNp : ∀ j ≤ 16, 0 < N j := by
    intro j
    induction j with
    | zero => intro _; exact hN0
    | succ j ih =>
      intro hj
      exact pos_of_mul_pos_right ((ih (by omega)).trans_le (hNs j hj)) (by positivity)
  have hNc : ∀ j ≤ 14, N (j + 1) ^ 2 ≤ 8 * N j * N (j + 2) := fun j hj =>
    sq_iteratedFDeriv_le hFc (by omega) (hX j (by omega)) (hNp (j + 2) (by omega))
      (hX (j + 2) (by omega)) _
  -- components
  have hcomp : ∀ i j, ∀ k ≤ 16, ∀ x, ‖iteratedFDeriv ℝ k (f i j) x‖ ≤ N k := fun i j k hk x => by
    set L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) i) with hL
    have hL1 : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      rw [one_mul]; exact (norm_le_pi_norm (w i) j).trans (norm_le_pi_norm w i)
    have h1 := L.norm_iteratedFDeriv_comp_left (x := x) hFc.contDiffAt
      (by exact_mod_cast hk : ((k : ℕ) : WithTop ℕ∞) ≤ (16 : ℕ))
    have h2 : (L ∘ F) = f i j := rfl
    rw [h2] at h1
    exact h1.trans ((mul_le_of_le_one_left (norm_nonneg _) hL1).trans (hX k hk x))
  have hN9 : N 16 ≤ 9 * ε := by
    set E : Fin 3 → Fin 3 → ℝ →L[ℝ] (Fin 3 → Fin 3 → ℝ) := fun i j =>
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => Fin 3 → ℝ) i).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) j) with hE
    have hE1 : ∀ i j, ‖E i j‖ ≤ 1 := fun i j =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by
        simp [hE, Pi.norm_single]
    have hsum : F = fun x => ∑ p : Fin 3 × Fin 3, (E p.1 p.2 ∘ f p.1 p.2) x := by
      funext x a b
      simp only [Finset.sum_apply, Function.comp_apply, hE, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.single_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp [hF]
      · intro j _ hj; simp [hj.symm]
      · simp
      · intro i _ hi; simp [hi.symm]
      · simp
    have hcd : ∀ p : Fin 3 × Fin 3, ContDiff ℝ (16 : ℕ) (E p.1 p.2 ∘ f p.1 p.2) := fun p =>
      (E p.1 p.2).contDiff.comp (by exact_mod_cast hf p.1 p.2)
    simp only [hN]
    rw [hsum, iteratedFDeriv_sum fun p _ => hcd p]
    simp only [Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ε fun p _ => ?_).trans (by simp)
    refine ((E p.1 p.2).norm_iteratedFDeriv_comp_left (n := (16 : ℕ))
      (by exact_mod_cast (hf p.1 p.2).contDiffAt) le_rfl).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (hE1 _ _)).trans (hf9 _ _ _)
  -- the comparison hypotheses
  have hN02 : N 0 ≤ D ^ 2 * N 2 := by
    have a := hNs 0 (by norm_num); have b := hNs 1 (by norm_num)
    calc N 0 ≤ D * N 1 := a
      _ ≤ D * (D * N 2) := mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by ring
  have hN12 : N 1 ≤ D ^ 2 * N 2 := by
    refine (hNs 1 (by norm_num)).trans (mul_le_mul_of_nonneg_right ?_ (hNp 2 (by norm_num)).le)
    exact le_self_pow₀ hD1 (by norm_num)
  have hN22 : N 2 ≤ D ^ 2 * N 2 :=
    le_mul_of_one_le_left (hNp 2 (by norm_num)).le (one_le_pow₀ hD1)
  have hBμ : ∀ x ∈ Ω, |μ x| ≤ B := fun x hx => hB x (hΩR hx)
  have hM0 : 0 ≤ D ^ 2 * N 2 := by have := hNp 2 (by norm_num); positivity
  have hfM : ∀ i j, ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ k (f i j) x‖ ≤ D ^ 2 * N 2 :=
    fun i j k hk x => (hcomp i j k (by omega) x).trans (by
      interval_cases k
      · exact hN02
      · exact hN12
      · exact hN22)
  have hf2 : ∀ i j, ContDiff ℝ 2 (f i j) := fun i j => (hf i j).of_le (by norm_num)
  -- the lower bound for the mass
  have hfc : ∀ i j, Continuous (f i j) := fun i j => (hf i j).continuous
  have hw : ∀ x ∈ Ω, m * ‖F x‖ ^ 2 ≤ Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2 := fun x hx => by
    refine mul_le_mul (Real.exp_le_exp.2 (by linarith [(abs_le.1 (hBμ x hx)).2])) ?_
      (sq_nonneg _) (Real.exp_pos _).le
    have h1 : ‖F x‖ ≤ √(∑ i, ∑ j, f i j x ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
      rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      exact (Finset.single_le_sum (f := fun j => f i j x ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, f i j x ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    calc ‖F x‖ ^ 2 ≤ √(∑ i, ∑ j, f i j x ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hwc : Continuous fun x => Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2 := by fun_prop
  have hN0F : N 0 = ‖F (X 0)‖ := norm_iteratedFDeriv_zero
  have hmass := height_pow_five_le (hFc.of_le (by norm_num))
    (fun x hx => hKΩ (hFK x hx)) (hNp 1 (by norm_num))
    (fun x => by rw [← norm_iteratedFDeriv_one]; exact hX 1 (by norm_num) x) hm0 hw
    (fun x => by positivity)
    ((hwc.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hΩR)
    (x₀ := X 0) (by rw [← hN0F]; exact hN0)
  rw [← hN0F] at hmass
  -- a priori bounds from the sixteenth derivatives
  have hdown : ∀ k ≤ 16, N (16 - k) ≤ D ^ k * N 16 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have e : 16 - k = (16 - (k + 1)) + 1 := by omega
      have h1 := hNs (16 - (k + 1)) (by omega)
      rw [← e] at h1
      calc N (16 - (k + 1)) ≤ D * N (16 - k) := h1
        _ ≤ D * (D ^ k * N 16) := mul_le_mul_of_nonneg_left (ih (by omega)) hD0
        _ = D ^ (k + 1) * N 16 := by ring
  have hNΛ : ∀ j ≤ 16, N j ≤ Λ := fun j hj => by
    have h1 := hdown (16 - j) (by omega)
    rw [show 16 - (16 - j) = j by omega] at h1
    refine h1.trans ?_
    have hN16 := (hNp 16 le_rfl).le
    calc D ^ (16 - j) * N 16 ≤ D ^ 16 * N 16 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD1 (by omega)) hN16
      _ ≤ D ^ 16 * (9 * ε) := mul_le_mul_of_nonneg_left hN9 (by positivity)
  have hfN0 : ∀ i j x, |f i j x| ≤ N 0 := fun i j x => by
    have := hcomp i j 0 (by norm_num) x
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  -- large `η`: the a priori bound suffices
  rcases le_or_gt 1 η with hη1 | hη1
  · intro i j x
    have h1 : 1 ≤ η ^ (1 / 10 : ℝ) := Real.one_le_rpow hη1 (by norm_num)
    calc |f i j x| ≤ N 0 := hfN0 i j x
      _ ≤ Λ := hNΛ 0 (by norm_num)
      _ ≤ Cf := le_max_right _ _
      _ ≤ Cf * η ^ (1 / 10 : ℝ) := le_mul_of_one_le_right hCf0 h1
  -- small `η`: the ray energy
  set M := D ^ 2 * N 2 with hMd
  have hMΛ : M ≤ Λ' := mul_le_mul_of_nonneg_left (hNΛ 2 (by norm_num)) (by positivity)
  have hC₂M : 0 ≤ C₂ * M := mul_nonneg hC₂ hM0
  have hC₀M : 0 ≤ C₀ * M ^ 2 := by positivity
  set bnd := 2 * C₂ * C₀ * M ^ 3 + η * Kη with hbnd
  have hpt : ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → rayTensor hμ hR f x s ^ 2 +
      ‖fderiv ℝ (rayTensor hμ hR f x) s‖ ^ 2 ≤ bnd := fun x hx s hs => by
    obtain ⟨hI1, hI2⟩ := hgl f hf2 hfK M hM0 hfM η hlo x hx s hs
    have hI0 := hlo x hx s hs
    have hIu := hup M hM0 hfM x hx s hs
    set I := rayTensor hμ hR f x s
    have a1 : |I| ≤ C₂ * M + η := abs_le.2 ⟨by linarith, by linarith⟩
    have a2 : |I| ≤ C₀ * M ^ 2 + η := abs_le.2 ⟨by linarith, hIu⟩
    have q1 : I ^ 2 ≤ (C₂ * M + η) * (C₀ * M ^ 2 + η) := by
      rw [← sq_abs, sq]; exact mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    have q2 : ‖fderiv ℝ (rayTensor hμ hR f x) s‖ ^ 2 ≤ C₂ * M * (C₀ * M ^ 2 + 2 * η) :=
      hI2.trans (mul_le_mul_of_nonneg_left (by linarith) hC₂M)
    have k1 : 3 * (C₂ * M) + C₀ * M ^ 2 + η ≤ Kη := by
      have e1 : C₂ * M ≤ C₂ * Λ' := mul_le_mul_of_nonneg_left hMΛ hC₂
      have e2 : C₀ * M ^ 2 ≤ C₀ * Λ' ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 hMΛ 2) hC₀
      rw [hKη]; linarith
    have k2 := mul_le_mul_of_nonneg_left k1 hη
    rw [hbnd]; linarith
  have hbnd0 : 0 ≤ bnd := by positivity
  have hE : ∫ x in Ω, ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
      ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas ≤ V * bnd := by
    have hsn : ∀ s : sphere (0 : E3) 1, ‖(s : E3)‖ = 1 := fun s => by simp
    have hin : ∀ x ∈ Ω, ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
        ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas ≤ sphMeas.real univ * bnd :=
      fun x hx => by
        refine (integral_mono_of_nonneg (ae_of_all _ fun s => by positivity)
          (integrable_const bnd)
          (ae_of_all _ fun s : sphere (0 : E3) 1 => hpt x hx (s : E3) (hsn s))).trans
          (le_of_eq ?_)
        rw [integral_const, smul_eq_mul]
    have hstep := integral_mono_of_nonneg (μ := volume.restrict Ω)
      (f := fun x => ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
        ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas)
      (ae_of_all _ fun x => integral_nonneg fun s => by positivity)
      (integrableOn_const (C := sphMeas.real univ * bnd) hΩfin)
      (by filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx using hin x hx)
    refine hstep.trans (le_of_eq ?_)
    rw [setIntegral_const, smul_eq_mul, hV]; ring
  have hquint : (∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2) ^ 2 ≤
      C₁ * M ^ 2 * (V * bnd) := by
    have h1 := hst f (fun i j => (hf i j).of_le (by norm_num)) hfs hfK hfg _ hM0
      (fun i j x => by have := hfM i j 0 (by norm_num) x; rwa [norm_iteratedFDeriv_zero] at this)
      (fun a i j x => abs_pd_le (hfM i j 1 (by norm_num) x) a)
      (fun a b i j x => abs_pd_pd_le (hf2 i j) (hfM i j 2 le_rfl x) a b)
    exact h1.trans (mul_le_mul_of_nonneg_left hE (by positivity))
  have hN0p := hN0
  have htot : N 0 ^ 10 ≤ c * N 1 ^ 6 * (C₁ * M ^ 2 * (V * bnd)) := by
    calc N 0 ^ 10 = (N 0 ^ 5) ^ 2 := by ring
      _ ≤ (32 / (m * v) * N 1 ^ 3 * ∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmass 2
      _ = c * N 1 ^ 6 * (∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2) ^ 2 := by
          rw [hc]; ring
      _ ≤ c * N 1 ^ 6 * (C₁ * M ^ 2 * (V * bnd)) :=
          mul_le_mul_of_nonneg_left hquint (by positivity)
  have hN1p := (hNp 1 (by norm_num)).le
  have hN2p := (hNp 2 (by norm_num)).le
  rcases le_or_gt (η * Kη) (2 * C₂ * C₀ * M ^ 3) with hcase | hcase
  · -- the cubic term dominates: contradiction with the smallness of the sixteenth derivatives
    exfalso
    have hA' : N 0 ^ 10 ≤ A * N 2 ^ 5 * N 1 ^ 6 := by
      refine htot.trans (le_of_eq_of_le rfl ?_)
      have e : bnd ≤ 2 * (2 * C₂ * C₀ * M ^ 3) := by rw [hbnd]; linarith
      calc c * N 1 ^ 6 * (C₁ * M ^ 2 * (V * bnd))
          ≤ c * N 1 ^ 6 * (C₁ * M ^ 2 * (V * (2 * (2 * C₂ * C₀ * M ^ 3)))) := by
            gcongr
        _ = A * N 2 ^ 5 * N 1 ^ 6 := by rw [hA, hMd]; ring
    have h1 := one_le_of_logConvex_sixteen hNp hNc hA0 hA'
    have h3 : 8 ^ 10 * 8 ^ 105 * A * N 16 ≤ 8 ^ 10 * 8 ^ 105 * A * (9 * ε) :=
      mul_le_mul_of_nonneg_left hN9 (by positivity)
    have h5 : ε * S = 8 ^ 10 * 8 ^ 105 * A * (9 * ε) + ε := by rw [hS]; ring
    linarith
  · -- the `η` term dominates
    have hP' : N 0 ^ 10 ≤ P * η := by
      refine htot.trans ?_
      have e : bnd ≤ 2 * (η * Kη) := by rw [hbnd]; linarith
      have hM2 : M ^ 2 = (D ^ 2) ^ 2 * N 2 ^ 2 := by rw [hMd]; ring
      have hL8 : N 1 ^ 6 * N 2 ^ 2 ≤ Λ ^ 8 := by
        have u1 := pow_le_pow_left₀ hN1p (hNΛ 1 (by norm_num)) 6
        have u2 := pow_le_pow_left₀ hN2p (hNΛ 2 (by norm_num)) 2
        calc N 1 ^ 6 * N 2 ^ 2 ≤ Λ ^ 6 * Λ ^ 2 := mul_le_mul u1 u2 (by positivity) (by positivity)
          _ = Λ ^ 8 := by ring
      calc c * N 1 ^ 6 * (C₁ * M ^ 2 * (V * bnd))
          ≤ c * N 1 ^ 6 * (C₁ * M ^ 2 * (V * (2 * (η * Kη)))) := by gcongr
        _ = c * (C₁ * V * (2 * Kη) * (D ^ 2) ^ 2) * (N 1 ^ 6 * N 2 ^ 2) * η := by
            rw [hM2]; ring
        _ ≤ c * (C₁ * V * (2 * Kη) * (D ^ 2) ^ 2) * Λ ^ 8 * η := by gcongr
        _ = P * η := by rw [hP]
    have hN0r : N 0 ≤ P ^ (1 / 10 : ℝ) * η ^ (1 / 10 : ℝ) := by
      have e : N 0 = (N 0 ^ 10) ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0p.le]; norm_num
      rw [e, ← Real.mul_rpow hP0 hη]
      exact Real.rpow_le_rpow (by positivity) hP' (by norm_num)
    intro i j x
    calc |f i j x| ≤ N 0 := hfN0 i j x
      _ ≤ P ^ (1 / 10 : ℝ) * η ^ (1 / 10 : ℝ) := hN0r
      _ ≤ Cf * η ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hηr

end Holder

end

end MathlibExt.Analysis.Scattering.HolderRayStability3D

/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadraticRayRigidity3D

/-!
# Ray lower bound with slack from boundary distances (BR-STAB-3D, rung S2, lower half)

`QuadraticRayRigidity3D.rayTensor_nonneg_of_riemDist_le` gives `I f ≥ 0` from `d_{g₀} ≤ d_g` on
`∂Ω × ∂Ω`. With only `d_{g₀} ≤ d_g + η` the same argument gives `I f ≥ -2η`: the chord is at most
`η` longer in `g₀` than the `g`-length of the same curve, and `√(1 + u) ≤ 1 + u/2`.

This is the lower hypothesis of `HolderRayStability3D.exists_gauge_holder_of_ray_bounds` (with
slack `2η`).

## Main results
* `rayTensor_ge_of_length`, `length_comparison_of_riemDist_le_add`,
  `rayTensor_ge_of_riemDist_le_add`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.RaySlackLower3D

open Real Metric Set Filter MeasureTheory
open scoped _root_.Topology NNReal ENNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D (band)
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (ConvexFoliation)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (sphereLift curvForm)
open MathlibExt.Analysis.Scattering.CurvedGaugeRigidity3D (pd)
open MathlibExt.Analysis.Scattering.CurvedRaySmall3D
open MathlibExt.Analysis.Scattering.LocalGaugeRigidity3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D (riemSpeed riemCurveLen riemDist
  AdmissibleCurve)
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D (AnisoMatR)
open MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D
open MathlibExt.Analysis.Scattering.CurvedPestovStability3D (rayTensor)
open MathlibExt.Analysis.Scattering.CurvedRayAverage3D

noncomputable section

local notation "P3" => ConformalGeodesicFlow3D.Phase 3
local notation "E3" => ConformalGeodesicFlow3D.Ed 3

section Slack

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- If the `g₀`-geodesic is at most `η` shorter in `g₀ + f` than in `g₀`, and the window contains
the times at which it meets the support of `f`, then `I f ≥ -2η`. -/
theorem rayTensor_ge_of_length {T : ℝ} (hT : 0 ≤ T) {f : Fin 3 → Fin 3 → E3 → ℝ}
    (hf : ∀ i j, Continuous (f i j)) {x s : E3} (hs : ‖s‖ = 1)
    (hout : ∀ t, T ≤ |t| → ∀ i j,
      f i j (conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))).1 = 0)
    (hpos : ∀ t, 0 ≤ 1 + ∑ i, ∑ j,
      f i j (conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))).1 *
        (conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))).2 i *
        (conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))).2 j)
    {η : ℝ} (hL : 2 * T - η ≤ perturbedLength hμ hR T f x s) :
    -(2 * η) ≤ rayTensor hμ hR f x s := by
  set γ := fun t => conformalGeodesicFlow hμ hR t (sphereLift μ (x, s)) with hγ
  set u : ℝ → ℝ := fun t => ∑ i, ∑ j, f i j (γ t).1 * (γ t).2 i * (γ t).2 j with hu
  have hγc : Continuous γ := (conformalGeodesicFlow_contDiff hμ hR 0).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hγ1 : Continuous fun t => (γ t).1 := continuous_fst.comp hγc
  have hγ2 : ∀ i, Continuous fun t => (γ t).2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_snd.comp hγc)
  have huc : Continuous u := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (((hf i j).comp hγ1).mul (hγ2 i)).mul (hγ2 j)
  have h1 : rayTensor hμ hR f x s = ∫ t in (-T)..T, u t := by
    have e : rayTensor hμ hR f x s = ∫ t, u t := by
      simp only [rayTensor, hs, inv_one, one_smul]; rfl
    rw [e, intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    have : T ≤ |t| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with ht | ht
      · linarith [neg_le_abs t]
      · linarith [le_abs_self t]
    simp only [hu]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      rw [hout t this i j]; ring
  have h2 : perturbedLength hμ hR T f x s ≤ ∫ t in (-T)..T, (1 + u t / 2) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((Real.continuous_sqrt.comp (continuous_const.add huc)).intervalIntegrable _ _)
      ((continuous_const.add (huc.div_const 2)).intervalIntegrable _ _) fun t _ => ?_
    have h3 : (0 : ℝ) ≤ 1 + u t := hpos t
    change √(1 + u t) ≤ _
    exact Real.sqrt_one_add_le (by linarith)
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    ((huc.div_const 2).intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_div, smul_eq_mul, mul_one, ← h1] at h2
  linarith

/-- **Length comparison from boundary distances, with slack.** If `d_{g₀} ≤ d_g + η` on
`∂Ω × ∂Ω`, the `g₀`-geodesic through `x` is at most `η` shorter in `g` over long windows. -/
theorem length_comparison_of_riemDist_le_add {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    (hfol : ConvexFoliation μ hR h) {Ω : Set E3} (hΩ : Ω = {x | h x < 0})
    (hΩR : Ω ⊆ closedBall 0 R) (hsc : StrictlyConvexOver μ hR h (closure Ω)) {U : Set E3}
    (hU : IsSimpleOn hμ hR U) (hΩU : closure Ω ⊆ U) {f : Fin 3 → Fin 3 → E3 → ℝ}
    (hf : ∀ i j, Continuous (f i j)) (hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ Ω)
    {η : ℝ} (hdist : ∀ p ∈ frontier Ω, ∀ p' ∈ frontier Ω,
      riemDist (closure Ω) (expConformalMetric μ) p p' ≤
        riemDist (closure Ω) (perturbedMetric μ f) p p' + η)
    {x : E3} (hx : x ∈ Ω) {s : E3} (hs : ‖s‖ = 1) :
    ∀ᶠ T in atTop, 2 * T - η ≤ perturbedLength hμ hR T f x s := by
  set q := sphereLift μ (x, s) with hq
  have hE : conformalEnergy μ q = 1 := by
    rw [hq, CurvedPestovFlowSolution3D.conformalEnergy_sphereLift]; simp [hs]
  obtain ⟨a, b, ha0, hb0, hiff, hfa, hfb, hout⟩ := exists_chord_times hμ hR hh hfol hΩ hΩR hsc
    (q := q) hx (by rw [hE]; constructor <;> norm_num)
  have hab : a ≤ b := by linarith
  have hin : ∀ t ∈ Icc a b, (conformalGeodesicFlow hμ hR t q).1 ∈ closure Ω := fun t ht => by
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1]; exact frontier_subset_closure hfa
    rcases ht.2.eq_or_lt with h2 | h2
    · rw [h2]; exact frontier_subset_closure hfb
    exact subset_closure ((hiff t).2 ⟨h1, h2⟩)
  have hΩcR : closure Ω ⊆ closedBall 0 R := closure_minimal hΩR isClosed_closedBall
  have hchord : b - a ≤ _ := (chord_le_riemDist hμ hR hΩR hU hΩU hE hab hin hout).trans
    ((hdist _ hfa _ hfb).trans
      (add_le_add_left (riemDist_le_integral hμ hR (f := f) hΩcR hE hab hin) η))
  set W : ℝ → ℝ := fun t => √(1 + ∑ i, ∑ j, f i j (conformalGeodesicFlow hμ hR t q).1 *
    (conformalGeodesicFlow hμ hR t q).2 i * (conformalGeodesicFlow hμ hR t q).2 j) with hW
  have hflow : Continuous fun t => conformalGeodesicFlow hμ hR t q :=
    (conformalGeodesicFlow_contDiff hμ hR 0).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hv : ∀ i, Continuous fun t => (conformalGeodesicFlow hμ hR t q).2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_snd.comp hflow)
  have hWc : Continuous W := Real.continuous_sqrt.comp (continuous_const.add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((hf i j).comp (continuous_fst.comp hflow)).mul (hv i)).mul (hv j)))
  have hW1 : ∀ t, t ∉ Ioo a b → W t = 1 := fun t ht => by
    have h0 : ∀ i j, f i j (conformalGeodesicFlow hμ hR t q).1 = 0 := fun i j => by
      by_contra hne; exact ht ((hiff t).1 (hfΩ i j _ hne))
    simp [hW, h0]
  have hii : ∀ c d, IntervalIntegrable W volume c d := fun c d => hWc.intervalIntegrable c d
  filter_upwards [eventually_ge_atTop (max (-a) b)] with T hT
  have hTa : -T ≤ a := by linarith [(le_max_left (-a) b).trans hT]
  have hTb : b ≤ T := (le_max_right (-a) b).trans hT
  have e1 : ∫ t in (-T)..a, W t = a + T := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => hW1 t fun h => by
      rw [uIcc_of_le hTa] at ht; linarith [ht.2, h.1]]
    simp
  have e2 : ∫ t in b..T, W t = T - b := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => hW1 t fun h => by
      rw [uIcc_of_le hTb] at ht; linarith [ht.1, h.2]]
    simp
  have e3 : perturbedLength hμ hR T f x s = ∫ t in (-T)..T, W t := rfl
  rw [e3, ← intervalIntegral.integral_add_adjacent_intervals (hii (-T) a) (hii a T),
    ← intervalIntegral.integral_add_adjacent_intervals (hii a b) (hii b T), e1, e2]
  have hchord' : b - a ≤ (∫ t in a..b, W t) + η := hchord
  linarith

/-- **`I f ≥ -2η` from boundary distances**, for `f` small against `g₀` and
`d_{g₀} ≤ d_g + η` on `∂Ω × ∂Ω`. At `η = 0` this is `rayTensor_nonneg_of_riemDist_le`. -/
theorem rayTensor_ge_of_riemDist_le_add {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    (hfol : ConvexFoliation μ hR h) {Ω : Set E3} (hΩ : Ω = {x | h x < 0})
    (hΩR : Ω ⊆ closedBall 0 R) (hsc : StrictlyConvexOver μ hR h (closure Ω)) {U : Set E3}
    (hU : IsSimpleOn hμ hR U) (hΩU : closure Ω ⊆ U) {f : Fin 3 → Fin 3 → E3 → ℝ}
    (hf : ∀ i j, Continuous (f i j)) (hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ Ω)
    (hsmall : ∀ i j x, |f i j x| ≤ Real.exp (2 * μ x) / 3)
    {η : ℝ} (hdist : ∀ p ∈ frontier Ω, ∀ p' ∈ frontier Ω,
      riemDist (closure Ω) (expConformalMetric μ) p p' ≤
        riemDist (closure Ω) (perturbedMetric μ f) p p' + η)
    {x : E3} (hx : x ∈ Ω) {s : E3} (hs : ‖s‖ = 1) : -(2 * η) ≤ rayTensor hμ hR f x s := by
  obtain ⟨T, hT0, hT⟩ := exists_exit_time hμ hR hh hfol hΩ hΩR hsc (subset_refl Ω)
  obtain ⟨T', hT', hle⟩ := ((length_comparison_of_riemDist_le_add hμ hR hh hfol hΩ hΩR hsc hU hΩU hf
    hfΩ hdist hx hs).and (eventually_ge_atTop T)).exists
  refine rayTensor_ge_of_length hμ hR (hT0.trans hle) hf hs (fun t ht i j => ?_)
    (fun t => neg_one_le_quad (norm_velocity_sq hμ hR hs t) fun i j => hsmall i j _) hT'
  by_contra hne
  exact hT x hx s hs t (hle.trans ht) (hfΩ i j _ hne)

end Slack

end

end MathlibExt.Analysis.Scattering.RaySlackLower3D

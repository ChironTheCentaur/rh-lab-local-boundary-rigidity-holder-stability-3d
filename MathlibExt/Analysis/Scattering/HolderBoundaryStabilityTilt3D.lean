/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaugeWithDefectTilt3D
public import MathlibExt.Analysis.Scattering.GeneralBackgroundStability3D
public import MathlibExt.Analysis.Scattering.TiltRayUpper3D

/-!
# Hölder stability of local boundary rigidity near `e^{2a x₀}δ` (BR-LOCAL-STAB-3D, rung G5)

Background `g₀ = e^{2a x₀}δ` (`μ = tilt a`). For `a ≠ 0` it is not of constant curvature
(`GeneralBackgroundStability3D.not_constantCurvature_tilt`); `a = 0` is the Euclidean metric.
This file assembles the earlier rungs:

* `exists_holder_of_gauge_defect_tilt` (G5a): the twin of
  `HolderBoundaryStability3D.exists_holder_of_gauge_defect_hyp`. The proof is the same split
  `f = f̃ + D` (`D` the `e₀` row); the row-removal step is background-free (a trivial bound on the
  ray transform of `D`). The background inputs are replaced: upper ray bound
  `TiltRayUpper3D.rayTensor_le_tilt_add` (G2), lower ray bound
  `RaySlackLower3D.rayTensor_ge_of_riemDist_le_add` (generic), simplicity
  `BoundaryLengthComparison3D.isSimpleOn_tilt_ball`, foliation and convexity `convexFoliation_tilt`,
  `strictlyConvexOver_tilt`, and the Hölder core
  `GeneralBackgroundStability3D.exists_gauge_holder_tilt` (G1).
* `local_boundary_stability_tilt_ball_of_gauge` (G5b): the twin of
  `HolderBoundaryStabilityHyp3D.local_boundary_stability_hyperbolic_ball_of_gauge`, from the gauge
  input `GaugeWithDefectTilt3D.GaugeWithDefectTilt`.
* `local_boundary_stability_tilt_ball_final` (G5c): the twin of
  `GaugeWithDefect3D.local_boundary_stability_hyperbolic_ball_final`, with the gauge input
  discharged by `GaugeWithDefectTilt3D.gaugeWithDefectTilt_tilt`. No named hypothesis;
  `0 ≤ a ≤ 1/18`, `0 < r < ρ ≤ 1/4`, exponent `(1/8)/10 = 1/80`.

No novelty is claimed for the mathematics. The final theorem is a special case, in weaker form, of
Stefanov–Uhlmann (JAMS 2005, Theorem 5), who prove Hölder stability near every simple `g₀` with
s-injective ray transform. Here, compared with that theorem: one background `e^{2a x₀}δ` with
`0 ≤ a ≤ 1/18` on a ball of radius at most `1/4`; perturbations supported in a smaller ball and
compared with `g₀` itself; an entrywise `C⁰` bound on `Φ^* g - g₀` where theirs is `C²`; exponent
`1/80` where theirs is any `μ < 1` (for high enough regularity); and a diffeomorphism that is the
identity outside a slightly larger ball, so it need not fix the boundary sphere, where theirs fixes
`∂M`. This is a first formalization of that special case.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.HolderBoundaryStabilityTilt3D

open Real Metric Set Filter MeasureTheory
open scoped _root_.Topology NNReal ENNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.CurvedPestovStability3D (rayTensor)
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (sphereLift)
open MathlibExt.Analysis.Scattering.RayUpperBound3D (tensorQuad)
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D (perturbedMetric
  isSimpleOn_tilt_ball)
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D (heightCometric)
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D
  (contDiff_ballDefining ball_eq_ballDefining ballDefining tilt contDiff_tilt convexFoliation_tilt)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D (strictlyConvexOver_tilt)
open MathlibExt.Analysis.Scattering.HolderBoundaryStability3D (rayTensor_eq_integral
  integrable_tensorQuad_flow abs_integral_tensorQuad_le)
open MathlibExt.Analysis.Scattering.NearTiltSimple3D (tiltProfile)
open MathlibExt.Analysis.Scattering.GaugeWithDefectTilt3D (GaugeWithDefectTilt
  gaugeWithDefectTilt_tilt)

noncomputable section

local notation "E3" => Ed 3

section Assembly

variable {R : ℝ}

/-- **Hölder stability near `e^{2a x₀}δ` with a gauge defect** (BR-LOCAL-STAB-3D, rung G5a; the
twin of `HolderBoundaryStability3D.exists_holder_of_gauge_defect_hyp`). `0 ≤ a`, `a (R + 1) ≤ 1/6`,
`Ω = ball 0 ρ`, `0 < ρ < ρ' ≤ R`, `K ⊆ Ω` compact. There are `ε > 0` and `C ≥ 0` such that every
symmetric `C¹⁶` tensor `f` supported in `K` with `|D¹⁶ f| ≤ ε` and `|f| ≤ e^{2μ}/3`, whose `e₀` row
is at most `θ` in `C¹` (gauge defect), and whose metric `g = g₀ + f` has `|d_g - d_{g₀}| ≤ η` on
`∂Ω × ∂Ω`, satisfies `|f| ≤ C (η + θ + θ²)^{1/10} + θ`. -/
theorem exists_holder_of_gauge_defect_tilt (hR : 0 < R) {a : ℝ} (ha : 0 ≤ a)
    (haR : a * (R + 1) ≤ 1 / 6) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (hρ'R : ρ' ≤ R) {K : Set E3} (hKc : IsCompact K)
    (hKρ : K ⊆ ball (0 : E3) ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ,
      (∀ i j, ContDiff ℝ 16 (f i j)) → (∀ i j x, f i j x = f j i x) →
      (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ i j x, ‖iteratedFDeriv ℝ 16 (f i j) x‖ ≤ ε) →
      (∀ i j x, |f i j x| ≤ Real.exp (2 * (tilt a) x) / 3) →
      ∀ θ : ℝ, (∀ j, ∀ m : ℕ, m ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ m (f 0 j) x‖ ≤ θ) →
      ∀ η : ℝ, 0 ≤ η →
      (∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
        |riemDist (closure (ball (0 : E3) ρ)) (perturbedMetric (tilt a) f) p p' -
          riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric (tilt a)) p p'| ≤ η) →
      ∀ i j x, |f i j x| ≤ C * (η + θ + θ ^ 2) ^ (1 / 10 : ℝ) + θ := by
  have hρR : ρ ≤ R := by linarith
  have hΩR : ball (0 : E3) ρ ⊆ closedBall 0 R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hρR)
  have hsc : CurvedPestovStrictConvex3D.StrictlyConvexOver (tilt a) hR (ballDefining ρ)
      (closure (ball (0 : E3) ρ)) := by
    rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_tilt hR ha haR hρR
  obtain ⟨C₀, C₁, hC₀, hC₁, hup⟩ := TiltRayUpper3D.rayTensor_le_tilt_add hR ha haR hρ hρρ' hρ'R
  obtain ⟨T, hT0, hT⟩ := CurvedRaySmall3D.exists_exit_time (contDiff_tilt a) hR
    (contDiff_ballDefining ρ) (convexFoliation_tilt hR ha haR ρ) (ball_eq_ballDefining hρ) hΩR hsc
    hKρ
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (contDiff_tilt a).continuous.continuousOn
  have hB' : ∀ y ∈ K, |(tilt a) y| ≤ B := fun y hy => by
    have := hB y hy; rwa [Real.norm_eq_abs] at this
  set cD := 2 * T * (9 * Real.exp (2 * B)) with hcD
  have hcD0 : 0 ≤ cD := by positivity
  obtain ⟨ε, hε, C, hC, hS1⟩ :=
    GeneralBackgroundStability3D.exists_gauge_holder_tilt hR ha haR hρ hρR hKc hKρ
    (by positivity : (0 : ℝ) ≤ 2 * C₀)
  set k := max 2 C₁ + cD + 2 * C₀ with hk
  have hk0 : 0 ≤ k := by positivity
  refine ⟨ε, hε, C * k ^ (1 / 10 : ℝ), by positivity,
    fun f hf hsym hfK hf16 hsmall θ hθ η hη hdist i j x => ?_⟩
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans (hθ 0 0 (by norm_num) 0)
  -- the split `f = f̃ + D`
  set ft : Fin 3 → Fin 3 → E3 → ℝ := fun i j => if i = 0 ∨ j = 0 then fun _ => 0 else f i j
    with hft
  set D : Fin 3 → Fin 3 → E3 → ℝ := fun i j => if i = 0 ∨ j = 0 then f i j else fun _ => 0
    with hD
  have hsplit : ∀ i j x, f i j x = ft i j x + D i j x := fun i j x => by
    by_cases h : i = 0 ∨ j = 0 <;> simp [hft, hD, h]
  have hfc : ∀ i j, Continuous (f i j) := fun i j => (hf i j).continuous
  have hftd : ∀ i j, ContDiff ℝ 16 (ft i j) := fun i j => by
    by_cases h : i = 0 ∨ j = 0
    · simp only [hft, h, ite_true]; exact contDiff_const
    · simp only [hft, h, ite_false]; exact hf i j
  have hDc : ∀ i j, Continuous (D i j) := fun i j => by
    by_cases h : i = 0 ∨ j = 0
    · simp only [hD, h, ite_true]; exact hfc i j
    · simp only [hD, h, ite_false]; exact continuous_const
  have hrow : ∀ i, f i 0 = f 0 i := fun i => funext fun y => hsym i 0 y
  have hDθ : ∀ i j y, |D i j y| ≤ θ := fun i j y => by
    by_cases h : i = 0 ∨ j = 0
    · simp only [hD, h, ite_true]
      have hb : ∀ j', |f 0 j' y| ≤ θ := fun j' => by
        have := hθ j' 0 (by norm_num) y
        rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      rcases h with h | h
      · rw [h]; exact hb j
      · rw [h, hrow]; exact hb i
    · simp only [hD, h, ite_false, abs_zero]; exact hθ0
  have hftK : ∀ i j y, ft i j y ≠ 0 → y ∈ K := fun i j y hy => by
    by_cases h : i = 0 ∨ j = 0
    · simp [hft, h] at hy
    · simp only [hft, h, ite_false] at hy; exact hfK i j y hy
  have hDK : ∀ i j y, D i j y ≠ 0 → y ∈ K := fun i j y hy => by
    by_cases h : i = 0 ∨ j = 0
    · simp only [hD, h, ite_true] at hy; exact hfK i j y hy
    · simp [hD, h] at hy
  -- ray transforms
  have hray : ∀ y ∈ ball (0 : E3) ρ, ∀ s : E3, ‖s‖ = 1 →
      rayTensor (contDiff_tilt a) hR f y s = rayTensor (contDiff_tilt a) hR ft y s +
        rayTensor (contDiff_tilt a) hR D y s ∧
      |rayTensor (contDiff_tilt a) hR D y s| ≤ cD * θ := by
    intro y hy s hs
    have hTq := hT y hy s hs
    have hE : conformalEnergy (tilt a) (sphereLift (tilt a) (y, s)) = 1 := by
      rw [CurvedPestovFlowSolution3D.conformalEnergy_sphereLift]; simp [hs]
    rw [rayTensor_eq_integral _ _ _ hs, rayTensor_eq_integral _ _ _ hs,
      rayTensor_eq_integral _ _ _ hs]
    refine ⟨?_, ?_⟩
    · rw [← integral_add (integrable_tensorQuad_flow (contDiff_tilt a) hR
          (fun i j => (hftd i j).continuous) hftK hTq)
        (integrable_tensorQuad_flow (contDiff_tilt a) hR hDc hDK hTq)]
      congr 1; funext t
      simp only [tensorQuad, hsplit _ _ (conformalGeodesicFlow (contDiff_tilt a) hR t _).1]
      simp only [add_mul, Finset.sum_add_distrib]
    · have := abs_integral_tensorQuad_le (contDiff_tilt a) hR hDK hT0 hTq hE hDθ hB'
      calc _ ≤ 2 * T * (9 * θ * Real.exp (2 * B)) := this
        _ = cD * θ := by rw [hcD]; ring
  have hdl : ∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
      riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric (tilt a)) p p' ≤
        riemDist (closure (ball (0 : E3) ρ)) (perturbedMetric (tilt a) f) p p' + η :=
    fun p hp p' hp' => by linarith [(abs_le.1 (hdist p hp p' hp')).1]
  have hdu : ∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
      riemDist (closure (ball (0 : E3) ρ)) (perturbedMetric (tilt a) f) p p' ≤
        riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric (tilt a)) p p' + η :=
    fun p hp p' hp' => by linarith [(abs_le.1 (hdist p hp p' hp')).2]
  -- the slack
  set σ := k * (η + θ + θ ^ 2) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hθσ : cD * θ + 2 * η ≤ σ ∧ cD * θ + C₁ * η + 2 * C₀ * θ ^ 2 ≤ σ := by
    have h2 : 2 ≤ max 2 C₁ := le_max_left _ _
    have h3 : C₁ ≤ max 2 C₁ := le_max_right _ _
    rw [hσ, hk]
    constructor <;> nlinarith [sq_nonneg θ, mul_nonneg hcD0 hθ0, mul_nonneg hC₀ (sq_nonneg θ)]
  have hlow : ∀ y ∈ ball (0 : E3) ρ, ∀ s : E3, ‖s‖ = 1 →
      -σ ≤ rayTensor (contDiff_tilt a) hR ft y s := by
    intro y hy s hs
    obtain ⟨he, hDb⟩ := hray y hy s hs
    have h1 := RaySlackLower3D.rayTensor_ge_of_riemDist_le_add (contDiff_tilt a) hR
      (contDiff_ballDefining ρ) (convexFoliation_tilt hR ha haR ρ) (ball_eq_ballDefining hρ) hΩR hsc
      (isSimpleOn_tilt_ball hR ha haR (by linarith) hρ'R)
      (by rw [closure_ball 0 hρ.ne']; exact closedBall_subset_ball hρρ') hfc
      (fun i j y hy => hKρ (hfK i j y hy)) hsmall
      hdl hy hs
    linarith [(abs_le.1 hDb).2, hθσ.1]
  have hhigh : ∀ M : ℝ, 0 ≤ M →
      (∀ i j, ∀ m : ℕ, m ≤ 2 → ∀ y, ‖iteratedFDeriv ℝ m (ft i j) y‖ ≤ M) →
      ∀ y ∈ ball (0 : E3) ρ, ∀ s : E3, ‖s‖ = 1 →
        rayTensor (contDiff_tilt a) hR ft y s ≤ 2 * C₀ * M ^ 2 + σ := by
    intro M hM hftM y hy s hs
    obtain ⟨he, hDb⟩ := hray y hy s hs
    have hfM : ∀ i j, ∀ m : ℕ, m ≤ 1 → ∀ z, ‖iteratedFDeriv ℝ m (f i j) z‖ ≤ M + θ := by
      intro i j m hm z
      by_cases h : i = 0 ∨ j = 0
      · rcases h with h | h
        · rw [h]; linarith [hθ j m hm z]
        · rw [h, hrow]; linarith [hθ i m hm z]
      · have e : f i j = ft i j := by simp only [hft, h, ite_false]
        rw [e]; linarith [hftM i j m (by omega) z]
    have h1 := hup f (fun i j => (hf i j).of_le (by norm_num)) (fun i j y hy => hKρ (hfK i j y hy))
      (M + θ) (by positivity) hfM η hη
      hdu y hy s hs
    have h2 : C₀ * (M + θ) ^ 2 ≤ 2 * C₀ * M ^ 2 + 2 * C₀ * θ ^ 2 := by
      nlinarith [sq_nonneg (M - θ), mul_nonneg hC₀ (sq_nonneg (M - θ))]
    linarith [(abs_le.1 hDb).1, hθσ.2]
  have hft0 : ∀ j y, ft 0 j y = 0 := fun j y => by simp [hft]
  have hftsym : ∀ i j y, ft i j y = ft j i y := fun i j y => by
    by_cases h : i = 0 ∨ j = 0
    · have h' : j = 0 ∨ i = 0 := h.symm
      simp [hft, h, h']
    · have h' : ¬ (j = 0 ∨ i = 0) := fun h'' => h h''.symm
      simp only [hft, h, h', ite_false]; exact hsym i j y
  have hft16 : ∀ i j y, ‖iteratedFDeriv ℝ 16 (ft i j) y‖ ≤ ε := fun i j y => by
    by_cases h : i = 0 ∨ j = 0
    · simp only [hft, h, ite_true]
      rw [iteratedFDeriv_const_of_ne (by norm_num), Pi.zero_apply, norm_zero]; exact hε.le
    · simp only [hft, h, ite_false]; exact hf16 i j y
  have hmain := hS1 ft hftd hftsym hftK hft0 hft16 σ hσ0 hlow hhigh i j x
  have hpow : σ ^ (1 / 10 : ℝ) = k ^ (1 / 10 : ℝ) * (η + θ + θ ^ 2) ^ (1 / 10 : ℝ) :=
    Real.mul_rpow hk0 (by positivity)
  rw [hpow] at hmain
  calc |f i j x| = |ft i j x + D i j x| := by rw [hsplit]
    _ ≤ |ft i j x| + |D i j x| := abs_add_le _ _
    _ ≤ C * (k ^ (1 / 10 : ℝ) * (η + θ + θ ^ 2) ^ (1 / 10 : ℝ)) + θ :=
        add_le_add hmain (hDθ i j x)
    _ = C * k ^ (1 / 10 : ℝ) * (η + θ + θ ^ 2) ^ (1 / 10 : ℝ) + θ := by ring


/-- The entries of `g₀ + f` minus `g₀` are those of `f` (any `μ`). -/
lemma sub_expConformalMetric_eq_tilt (a : ℝ) (f : Fin 3 → Fin 3 → E3 → ℝ) (x : E3) (i j : Fin 3) :
    perturbedMetric (tilt a) f x i j - expConformalMetric (tilt a) x i j = f i j x := by
  simp only [perturbedMetric, expConformalMetric, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **Hölder stability of local boundary rigidity near `e^{2a x₀}δ`**, from the gauge
input `GaugeWithDefectTilt` (rung G3). `0 ≤ a`, `a (R + 1) ≤ 1/6`,
`0 < ρΩ < ρ' ≤ R`, `K ⊆ ball 0 ρΩ` compact,
`0 < β`. There are `δ > 0` and `C ≥ 0` such that every metric `g` of the `δ`-class whose
distances on `∂(ball 0 ρ)` are within `η ≤ 1` of the `g₀`-distances has a diffeomorphism `Φ`,
the identity off `ball 0 ρΩ`, with `|(Φ^* g - g₀)ᵢⱼ| ≤ C η^{β/10}` everywhere. -/
theorem local_boundary_stability_tilt_ball_of_gauge {r ρ ρΩ ρ' β : ℝ} (hR : 0 < R) {a : ℝ}
    (ha : 0 ≤ a) (haR : a * (R + 1) ≤ 1 / 6) (hρΩ : 0 < ρΩ) (hρΩρ' : ρΩ < ρ') (hρ'R : ρ' ≤ R)
    {K : Set E3}
    (hKc : IsCompact K) (hKρ : K ⊆ ball (0 : E3) ρΩ) (hβ0 : 0 < β)
    (hgauge : GaugeWithDefectTilt a r ρ ρΩ K β) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : E3 → E3 →L[ℝ] E3) (_hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3) (g : AnisoMatR 3),
      (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) → (∀ x, (g x).IsSymm) →
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) →
      (∀ z ∉ closedBall (0 : E3) r, G z = heightCometric (tiltProfile a) z) →
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric (tiltProfile a) y) x‖ ≤ δ) →
      ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      (∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
        |riemDist (closure (ball (0 : E3) ρ)) g p p' -
          riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric (tilt a)) p p'| ≤ η) →
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ ball (0 : E3) ρΩ, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∀ x i j, |pullbackMetric Φ g x i j - expConformalMetric (tilt a) x i j| ≤
          C * η ^ (β / 10) := by
  obtain ⟨ε, hε, C, hC, hS5a⟩ :=
    exists_holder_of_gauge_defect_tilt hR ha haR hρΩ hρΩρ' hρ'R hKc hKρ
  obtain ⟨δ, hδ, Cg, hCg, hG⟩ := hgauge ε hε
  set q := 2 * Cg + Cg ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  refine ⟨δ, hδ, C * q ^ (1 / 10 : ℝ) + Cg, by positivity,
    fun G hGc gL g h1 h2 h3 h4 h5 h6 η hη hη1 hdist => ?_⟩
  obtain ⟨Φ, hΦid, hΦs, hΦs', f, hpull, hf, hsym, hfK, hf16, hsmall, hrow, hdistf⟩ :=
    hG G hGc gL g h1 h2 h3 h4 h5 h6 η hη hη1 hdist
  refine ⟨Φ, hΦid, hΦs, hΦs', fun x i j => ?_⟩
  set e := η ^ β with he
  have he0 : 0 ≤ e := Real.rpow_nonneg hη _
  have he1 : e ≤ 1 := Real.rpow_le_one hη hη1 hβ0.le
  have hmain := hS5a f hf hsym hfK hf16 hsmall (Cg * e) hrow (Cg * e) (by positivity) hdistf i j x
  rw [hpull, sub_expConformalMetric_eq_tilt]
  -- `Cg e + Cg e + (Cg e)² ≤ q e` and `e^{1/10} = η^{β/10}`, `e ≤ η^{β/10}`
  have hsum : Cg * e + Cg * e + (Cg * e) ^ 2 ≤ q * e := by
    rw [hq]; nlinarith [mul_nonneg (sq_nonneg Cg) he0, mul_le_mul_of_nonneg_left he1
      (mul_nonneg (sq_nonneg Cg) he0)]
  have he10 : e ^ (1 / 10 : ℝ) = η ^ (β / 10) := by
    rw [he, ← Real.rpow_mul hη]; ring_nf
  have hele : e ≤ η ^ (β / 10) :=
    Real.rpow_le_rpow_of_exponent_ge' hη hη1 (by positivity) (by linarith)
  have hpow : (Cg * e + Cg * e + (Cg * e) ^ 2) ^ (1 / 10 : ℝ) ≤
      q ^ (1 / 10 : ℝ) * η ^ (β / 10) := by
    rw [← he10, ← Real.mul_rpow hq0 he0]
    exact Real.rpow_le_rpow (by positivity) hsum (by norm_num)
  calc |f i j x| ≤ C * (Cg * e + Cg * e + (Cg * e) ^ 2) ^ (1 / 10 : ℝ) + Cg * e := hmain
    _ ≤ C * (q ^ (1 / 10 : ℝ) * η ^ (β / 10)) + Cg * η ^ (β / 10) := by
        gcongr
    _ = (C * q ^ (1 / 10 : ℝ) + Cg) * η ^ (β / 10) := by ring

/-- **Hölder stability of local boundary rigidity near `e^{2a x₀}δ`, unconditional** (rung G5c;
the twin of `GaugeWithDefect3D.local_boundary_stability_hyperbolic_ball_final`). For
`0 ≤ a ≤ 1/18` and `0 < r < ρ ≤ 1/4` there are `δ > 0` and `C ≥ 0` such that every smooth metric
`g` with `g = g₀` off `closedBall 0 r`, `g⁻¹` `δ`-close to `g₀⁻¹` up to order 18, whose boundary
distances on `∂(ball 0 ρ)` are within `η ≤ 1` of those of `g₀ = e^{2a x₀}δ`, has a diffeomorphism
`Φ`, the identity off `ball 0 (ρ + 8(3/8 - ρ)/12)`, with `|(Φ^* g - g₀)ᵢⱼ| ≤ C η^{1/80}`. -/
theorem local_boundary_stability_tilt_ball_final {a : ℝ} (ha : 0 ≤ a) (ha18 : a ≤ 1 / 18)
    {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : E3 → E3 →L[ℝ] E3) (_hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3) (g : AnisoMatR 3),
      (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) → (∀ x, (g x).IsSymm) →
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) →
      (∀ z ∉ closedBall (0 : E3) r, G z = heightCometric (tiltProfile a) z) →
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric (tiltProfile a) y) x‖ ≤ δ) →
      ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      (∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
        |riemDist (closure (ball (0 : E3) ρ)) g p p' -
          riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric (tilt a)) p p'| ≤ η) →
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ ball (0 : E3) (ρ + 8 * ((3 / 8 - ρ) / 12)), Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∀ x i j, |pullbackMetric Φ g x i j - expConformalMetric (tilt a) x i j| ≤
          C * η ^ ((1 / 8 : ℝ) / 10) := by
  have hρ0 : 0 < ρ := hr.trans hrρ
  exact local_boundary_stability_tilt_ball_of_gauge (R := 2) (ρ' := 3 / 8) (by norm_num) ha
    (by linarith) (by linarith) (by linarith) (by norm_num)
    (isCompact_closedBall _ _) (closedBall_subset_ball (by linarith)) (by norm_num)
    (gaugeWithDefectTilt_tilt ha ha18 hr hrρ hρ4)

end Assembly

end

end MathlibExt.Analysis.Scattering.HolderBoundaryStabilityTilt3D

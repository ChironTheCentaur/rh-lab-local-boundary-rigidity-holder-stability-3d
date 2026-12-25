/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CutGaugeBounds3D
public import MathlibExt.Analysis.Scattering.PullbackJetSmall3D
public import MathlibExt.Analysis.Scattering.LensStabilityGaugeHyp3D
public import MathlibExt.Analysis.Scattering.HolderBoundaryStabilityHyp3D
public import MathlibExt.Analysis.Scattering.DistanceDefectOuter3D

/-!
# The gauge with a defect (BR-STAB-3D, rungs S3b-1 to S3b-3 and S3b-5)

Background `g₀ = e^{2μ} δ` hyperbolic, `Ω = ball 0 ρ`, `0 < r < ρ ≤ 1/4`, `a = (3/8 - ρ)/12`.
For a metric `g` of the `δ`-class (`g = g₀` off `closedBall 0 r`, `C¹⁸`-close) whose boundary
distances on `∂Ω` are within `η` of those of `g₀`, the semigeodesic gauge `ψ` (plane
`x₀ = -3/8`) is cut off: `Φ' = id + χ (ψ - id)` with `χ = 1` on `closedBall 0 (ρ + 6a)` and `0` off
`ball 0 (ρ + 7a)`. Then `f = Φ'^* g - g₀`

* is `C¹⁶`-small and supported in `K = closedBall 0 (ρ + 7a)` (S3b-2:
  `PullbackJetSmall3D.exists_pullTensor_small` with `θ = O(δ)`);
* has `e₀` row `0` on `ball 0 (ρ + 6a)`, where `Φ' = ψ` (the gauge condition), and of size
  `O(η^{1/8})` in `C¹` on the annulus (S3b-3: `‖ψ - id‖ ≤ C √η` off `Ω` from S3a-4b, Landau twice,
  `PullbackJetSmall3D` with `N = 1` and `G = G₀`);
* has boundary distances on `∂(ball 0 (ρ + 8a))` within `η` of the `g₀` ones, from the named
  input `DistanceDefectHyp` (rung S3b-4, thread "Bound distance defect for rigidity stability").

`gaugeWithDefectHyp_of_distanceDefect` proves the S5 input `GaugeWithDefectHyp` with `β = 1/8`
from `DistanceDefectHyp r ρ (ρ + 8a) 1`. No novelty is claimed for the mathematics
(Stefanov–Uhlmann); this is a first formalization at most.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.GaugeWithDefect3D

open Real Metric Set Filter Function
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.HyperbolicBackground3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D (metric0)
open MathlibExt.Analysis.Scattering.NearHypSimple3D
open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBall3D
open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBallFinal3D (noConjugateNearHyp_hyp)
open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D (pullbackMetric_apply_eq_inner
  mem_iff_of_injective_of_eq_self gaugeBase_linePoint)
open MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D (perturbedMetric)
open MathlibExt.Analysis.Scattering.HolderBoundaryStabilityHyp3D (GaugeWithDefectHyp)
open MathlibExt.Analysis.Scattering.PullbackJetSmall3D
open MathlibExt.Analysis.Scattering.CutGaugeBounds3D
open MathlibExt.Analysis.Scattering.DistanceDefectOuter3D (DistanceDefectHyp
  distanceDefectHyp_hyp)

local notation "E3" => Ed 3
local notation "G₀" => heightCometric hypProfile

local instance instNACGEnd3 : NormedAddCommGroup (E3 →L[ℝ] E3) := inferInstance
local instance instNSEnd3 : NormedSpace ℝ (E3 →L[ℝ] E3) := inferInstance

/-! ## Small lemmas -/

/-- Where `G = G₀`, its inverse `gL` is `g₀ = e^{2μ} id`. -/
lemma gL_eq_metric0 {G gL : E3 → E3 →L[ℝ] E3} (hgG : ∀ x, (gL x).comp (G x) =
    ContinuousLinearMap.id ℝ E3) {z : E3} (hz : G z = G₀ z) :
    gL z = metric0 hypProfile z := by
  set a := Real.exp (2 * hypProfile (z 0))
  have h1 : (G z).comp (a • ContinuousLinearMap.id ℝ E3) = ContinuousLinearMap.id ℝ E3 := by
    rw [hz, heightCometric_hyp_apply]
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, hypMu, a]
    rw [← Real.exp_add, show -2 * hypProfile (z 0) + 2 * hypProfile (z 0) = 0 by ring,
      Real.exp_zero, one_smul]
  calc gL z = (gL z).comp ((G z).comp (a • ContinuousLinearMap.id ℝ E3)) := by
        rw [h1, ContinuousLinearMap.comp_id]
    _ = ((gL z).comp (G z)).comp (a • ContinuousLinearMap.id ℝ E3) := by
        rw [ContinuousLinearMap.comp_assoc]
    _ = metric0 hypProfile z := by rw [hgG z, ContinuousLinearMap.id_comp]; rfl

/-- `G₀` and `g₀` are inverse. -/
lemma metric0_comp_G₀ (x : E3) :
    (metric0 hypProfile x).comp (G₀ x) = ContinuousLinearMap.id ℝ E3 := by
  rw [heightCometric_hyp_apply, metric0]
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul, hypMu]
  rw [← Real.exp_add, show 2 * hypProfile (x 0) + -2 * hypProfile (x 0) = 0 by ring,
    Real.exp_zero, one_smul]

/-- The gauged tensor is the pulled-back tensor (indices swapped). -/
lemma gaugedTensorH_eq_pullTensor {Φ : E3 → E3} {g : AnisoMatR 3} {gL : E3 → E3 →L[ℝ] E3}
    (hlink : ∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) (i j : Fin 3) (y : E3) :
    gaugedTensorH Φ g i j y = pullTensor hypProfile gL Φ j i y := by
  simp only [gaugedTensorH, pullTensor, pullbackMetric_apply_eq_inner hlink, ev, hypMu]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Where `Φ` agrees with the gauge near `y`, the gauged tensor is the gauge tensor. -/
lemma gaugedTensorH_eq_gaugeTensor {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ}
    (hR : 0 < R) {c : ℝ} {Φ : E3 → E3} {g : AnisoMatR 3} {gL : E3 → E3 →L[ℝ] E3}
    (hlink : ∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) {y : E3}
    (hΦ : Φ =ᶠ[nhds y] gaugeMap hG hR hypProfile c) (i j : Fin 3) :
    gaugedTensorH Φ g i j y = gaugeTensor hG hR gL hypProfile c j i y := by
  rw [gaugedTensorH_eq_pullTensor hlink]
  simp only [pullTensor, gaugeTensor, gaugePullback, hΦ.fderiv_eq, hΦ.eq_of_nhds]

/-- `e^{2μ} ≥ 64/121` on `ball 0 (3/8)`. -/
lemma exp_two_hypMu_ge {x : E3} (hx : ‖x‖ < 3 / 8) : 64 / 121 ≤ Real.exp (2 * hypMu x) := by
  have h0 : |x 0| ≤ ‖x‖ := by
    have := PiLp.norm_apply_le x 0; rwa [Real.norm_eq_abs] at this
  have hx0 : x 0 < 3 / 8 := by linarith [le_abs_self (x 0)]
  have hx0' : -1 / 2 ≤ x 0 := by linarith [neg_abs_le (x 0)]
  have hpos : 0 < 1 + x 0 := by linarith
  have hsq : (1 + x 0) ^ 2 ≤ 121 / 64 := by nlinarith
  rw [exp_two_hypMu hx0', le_inv_comm₀ (by norm_num) (by positivity)]
  calc (1 + x 0) ^ 2 ≤ 121 / 64 := hsq
    _ = (64 / 121 : ℝ)⁻¹ := by norm_num

lemma norm_fderiv_fderiv_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E3 → F)
    (z : E3) : ‖fderiv ℝ (fderiv ℝ f) z‖ = ‖iteratedFDeriv ℝ 2 f z‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

lemma norm_fderiv3_eq (f : E3 → E3) (z : E3) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ = ‖iteratedFDeriv ℝ 3 f z‖ := by
  rw [norm_fderiv_fderiv_eq (F := E3 →L[ℝ] E3) (fderiv ℝ f), norm_iteratedFDeriv_fderiv]

/-! ## Landau twice on the annulus (S3b-3) -/

/-- The constant of two Landau steps. -/
def landauL (C₀ a : ℝ) : ℝ :=
  C₀ + (2 * Real.sqrt (2 * C₀ * 1) + 4 * C₀ / a) +
    (2 * Real.sqrt (2 * (2 * Real.sqrt (2 * C₀ * 1) + 4 * C₀ / a) * 1) +
      4 * (2 * Real.sqrt (2 * C₀ * 1) + 4 * C₀ / a) / a)

lemma landauL_nonneg {C₀ a : ℝ} (hC₀ : 0 ≤ C₀) (ha : 0 < a) : 0 ≤ landauL C₀ a := by
  unfold landauL; positivity

/-- **Jets of `ψ - id` on the inner annulus are `O(η^{1/8})`** (S3b-3): from `‖ψ - id‖ ≤ C₀ √η`
and `‖D^j (ψ - id)‖ ≤ 1` (`j ≤ 3`) on `ρ < ‖z‖ < ρ + 12a`, by Landau twice. -/
theorem annulus_jet_bounds {ψ : E3 → E3} (hψ : ∀ n : ℕ, ContDiff ℝ n ψ) {ρ a C₀ η : ℝ}
    (ha : 0 < a) (hC₀ : 0 ≤ C₀) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (h3 : ∀ j ≤ 3, ∀ z : E3, ρ < ‖z‖ → ‖z‖ < ρ + 12 * a →
      ‖iteratedFDeriv ℝ j (fun y => ψ y - y) z‖ ≤ 1)
    (h0 : ∀ z : E3, ρ < ‖z‖ → ‖z‖ < ρ + 12 * a → ‖ψ z - z‖ ≤ C₀ * Real.sqrt η) :
    ∀ k ≤ 2, ∀ z : E3, ρ + 4 * a < ‖z‖ → ‖z‖ < ρ + 8 * a →
      ‖iteratedFDeriv ℝ k (fun y => ψ y - y) z‖ ≤ landauL C₀ a * η ^ (1 / 8 : ℝ) := by
  set u : E3 → E3 := fun y => ψ y - y with hu
  have huc : ∀ n : ℕ, ContDiff ℝ n u := fun n => (hψ n).sub contDiff_id
  have hopen : ∀ s t : ℝ, IsOpen {z : E3 | s < ‖z‖ ∧ ‖z‖ < t} := fun s t =>
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  set L₁ := 2 * Real.sqrt (2 * C₀ * 1) + 4 * C₀ / a with hL₁
  have hL₁0 : 0 ≤ L₁ := by positivity
  set L₂ := 2 * Real.sqrt (2 * L₁ * 1) + 4 * L₁ / a with hL₂
  have hL₂0 : 0 ≤ L₂ := by positivity
  have hsqrt : Real.sqrt η = η ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow η
  -- Landau 1: `‖Du‖ ≤ L₁ η^{1/4}` on `ρ + 2a ≤ ‖z‖ ≤ ρ + 10a`
  have hD1 : ∀ z : E3, ρ + 2 * a ≤ ‖z‖ → ‖z‖ ≤ ρ + 10 * a →
      ‖fderiv ℝ u z‖ ≤ L₁ * η ^ (1 / 4 : ℝ) := by
    intro z hz1 hz2
    have h := norm_fderiv_le_landau_annulus_pow (f := u) (hopen ρ (ρ + 12 * a))
      ((huc 2).contDiffOn) (A := C₀) (M := 1) (p := 1 / 2) hC₀ (by norm_num) hη0 hη1
      subset_rfl (fun w hw => by rw [← hsqrt]; exact h0 w hw.1 hw.2)
      (fun w hw => by rw [norm_fderiv_fderiv_eq]; exact h3 2 (by norm_num) w hw.1 hw.2)
      ha (by linarith) (by linarith) hz1 hz2
    rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at h
    exact h
  -- Landau 2: `‖D²u‖ ≤ L₂ η^{1/8}` on `ρ + 4a ≤ ‖z‖ ≤ ρ + 8a`
  have hD2 : ∀ z : E3, ρ + 4 * a ≤ ‖z‖ → ‖z‖ ≤ ρ + 8 * a →
      ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ L₂ * η ^ (1 / 8 : ℝ) := by
    intro z hz1 hz2
    have hc : ContDiffOn ℝ 2 (fderiv ℝ u) {z : E3 | ρ + 2 * a < ‖z‖ ∧ ‖z‖ < ρ + 10 * a} :=
      ((huc 3).fderiv_right (by norm_num)).contDiffOn
    have h := norm_fderiv_le_landau_annulus_pow (f := fderiv ℝ u)
      (hopen (ρ + 2 * a) (ρ + 10 * a)) hc (A := L₁) (M := 1) (p := 1 / 4) hL₁0 (by norm_num)
      hη0 hη1 subset_rfl (fun w hw => hD1 w hw.1.le hw.2.le)
      (fun w hw => by
        rw [norm_fderiv3_eq]
        exact h3 3 le_rfl w (by linarith [hw.1]) (by linarith [hw.2]))
      ha (by linarith) (by linarith) hz1 hz2
    rw [show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] at h
    exact h
  have hq : ∀ p : ℝ, 1 / 8 ≤ p → η ^ p ≤ η ^ (1 / 8 : ℝ) := fun p hp =>
    Real.rpow_le_rpow_of_exponent_ge' hη0 hη1 (by norm_num) hp
  have hq0 : 0 ≤ η ^ (1 / 8 : ℝ) := Real.rpow_nonneg hη0 _
  have hLdef : landauL C₀ a = C₀ + L₁ + L₂ := rfl
  intro k hk z hz1 hz2
  rw [hLdef]
  interval_cases k
  · rw [norm_iteratedFDeriv_zero]
    have h := h0 z (by linarith) (by linarith)
    rw [hsqrt] at h
    have := mul_le_mul_of_nonneg_left (hq (1 / 2) (by norm_num)) hC₀
    nlinarith
  · rw [norm_iteratedFDeriv_one]
    have h := hD1 z (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left (hq (1 / 4) (by norm_num)) hL₁0
    nlinarith
  · rw [← norm_fderiv_fderiv_eq]
    have h := hD2 z hz1.le hz2.le
    nlinarith

/-! ## Confinement of the gauge geodesics -/

/-- **The gauge geodesics stay in `closedBall 0 R`** when `ψ` moves every point of the vertical
segment below `x` by at most `1`. -/
theorem gauge_confined_defect {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)
    (hR2 : 2 ≤ R) {x : E3} (hx : ‖x‖ < 3 / 8)
    (hψ : ∀ s ∈ Icc (-(3 / 8) : ℝ) (x 0),
      ‖gaugeMap hG hR hypProfile (-(3 / 8)) (linePoint (-(3 / 8)) x s) -
        linePoint (-(3 / 8)) x s‖ ≤ 1) :
    ∀ t ∈ Icc 0 (gaugeTime hypProfile (-(3 / 8)) (x 0)),
      ‖(metricFlow hG hR t (gaugeDatum hypProfile (-(3 / 8)) x)).1‖ ≤ R := by
  intro t ht
  have h0 : |x 0| ≤ ‖x‖ := by
    have := PiLp.norm_apply_le x 0; rwa [Real.norm_eq_abs] at this
  have hcx : -(3 / 8) ≤ x 0 := by linarith [neg_abs_le (x 0)]
  have hm := contDiff_hypProfile.continuous
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ Icc (-(3 / 8) : ℝ) (x 0),
      gaugeTime hypProfile (-(3 / 8)) s = t := by
    have h := intermediate_value_Icc hcx (continuous_gaugeTime hm (-(3 / 8))).continuousOn
    rw [gaugeTime_self] at h
    exact h ht
  rw [← hst, flow_eq_gaugeMap_linePoint_gen]
  have hz : ‖linePoint (-(3 / 8)) x s‖ ≤ 1 := by
    have hx2 : ‖x‖ ^ 2 ≤ (3 / 8) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx.le 2
    refine norm_linePoint_le_one (by nlinarith [sq_nonneg (x 0)]) ?_
    refine (sq_le_of_mem_Icc hs).trans (max_le (by norm_num) ?_)
    nlinarith [abs_nonneg (x 0), sq_abs (x 0)]
  have h1 := hψ s hs
  calc ‖gaugeMap hG hR hypProfile (-(3 / 8)) (linePoint (-(3 / 8)) x s)‖
      = ‖(gaugeMap hG hR hypProfile (-(3 / 8)) (linePoint (-(3 / 8)) x s) -
          linePoint (-(3 / 8)) x s) + linePoint (-(3 / 8)) x s‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ R := by linarith

/-! ## The assembly (S3b-5) -/

set_option maxHeartbeats 4000000 in
-- one long assembly proof, split into many `have`s
/-- **The gauge with a defect** (S3b-1 to S3b-3, S3b-5), from the named input S3b-4
`DistanceDefectHyp r ρ (ρ + 8a) 1`. `0 < r < ρ ≤ 1/4`, `a = (3/8 - ρ)/12`, `β = 1/8`,
`K = closedBall 0 (ρ + 7a)`, `ρΩ = ρ + 8a`. -/
theorem gaugeWithDefectHyp_of_distanceDefect {r ρ a : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (hρ4 : ρ ≤ 1 / 4) (ha_def : a = (3 / 8 - ρ) / 12)
    (hdd : DistanceDefectHyp r ρ (ρ + 8 * a) 1) :
    GaugeWithDefectHyp r ρ (ρ + 8 * a) (closedBall 0 (ρ + 7 * a)) (1 / 8) := by
  intro ε hε
  have ha : 0 < a := by rw [ha_def]; linarith
  have h12 : ρ + 12 * a = 3 / 8 := by rw [ha_def]; ring
  have hρ0 : 0 < ρ := hr.trans hrρ
  have hR : (0 : ℝ) < 2 := by norm_num
  have habs : ∀ y : E3, |y 0| ≤ ‖y‖ := fun y => by
    have := PiLp.norm_apply_le y 0; rwa [Real.norm_eq_abs] at this
  -- the bumps
  let χ : ContDiffBump (0 : E3) := ⟨ρ + 6 * a, ρ + 7 * a, by linarith, by linarith⟩
  let χin : ContDiffBump (0 : E3) := ⟨ρ + 5 * a, ρ + 11 / 2 * a, by linarith, by linarith⟩
  have hχs : ContDiff ℝ (⊤ : ℕ∞) (χ : E3 → ℝ) := χ.contDiff
  have hχ0 : ∀ y : E3, ρ + 7 * a ≤ ‖y‖ → χ y = 0 := fun y hy =>
    χ.zero_of_le_dist (by rw [dist_zero_right]; exact hy)
  have hχ1 : ∀ y : E3, ‖y‖ ≤ ρ + 6 * a → χ y = 1 := fun y hy =>
    χ.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hy)
  have hχin0 : ∀ y : E3, ρ + 11 / 2 * a ≤ ‖y‖ → χin y = 0 := fun y hy =>
    χin.zero_of_le_dist (by rw [dist_zero_right]; exact hy)
  have hχin1 : ∀ y : E3, ‖y‖ ≤ ρ + 5 * a → χin y = 1 := fun y hy =>
    χin.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hy)
  set w : E3 → ℝ := fun y => χ y * (1 - χin y) with hw_def
  have hws : ContDiff ℝ (⊤ : ℕ∞) w := hχs.mul (contDiff_const.sub χin.contDiff)
  obtain ⟨Bχ, hBχ0, hBχ⟩ := exists_bump_bound hχs (R := ρ + 7 * a) hχ0 17
  obtain ⟨Bw, hBw0, hBw⟩ := exists_bump_bound hws (R := ρ + 7 * a)
    (fun y hy => by simp only [w, hχ0 y hy, zero_mul]) 2
  -- the inputs
  obtain ⟨Cψ, δψ, hCψ, hδψ, hψsm⟩ := exists_gaugeMap_sub_id_small hR (c := -(3 / 8))
    (rb := 3 / 8) (by norm_num) (by norm_num)
    (by rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)]; norm_num) 17 (by norm_num)
  obtain ⟨K16, δ16, hK16, hδ16, hpull16⟩ :=
    exists_pullTensor_small hypProfile contDiff_hypProfile one_pos (N := 16) le_rfl
  obtain ⟨K1, δ1, hK1, hδ1, hpull1⟩ :=
    exists_pullTensor_small hypProfile contDiff_hypProfile one_pos (N := 1) (by norm_num)
  obtain ⟨C0, η₀, δ₀, hC0, hη₀, hδ₀, hlens⟩ := exists_norm_gaugeMap_sub_le_hyp hR (r := r)
    (ρ := ρ) (ρ' := 3 / 8) (c := -(3 / 8)) (b := 3 / 8) hr.le hrρ (by linarith) (by norm_num)
    (by norm_num) (by linarith) (by linarith)
  obtain ⟨δnc, hδnc, hnc⟩ := noConjugateNearHyp_hyp hR r (ρ' := 3 / 8) (by norm_num)
    (by norm_num)
  obtain ⟨δd, hδd, Cd, hCd, hdist'⟩ := hdd
  set L := landauL C0 a with hL_def
  have hL0 : 0 ≤ L := landauL_nonneg hC0 ha
  -- the threshold `η₁`
  set q : ℝ := 1 / (8 * (4 * (Bw * L) + 1)) with hq_def
  have hq0 : 0 < q := by positivity
  set η₁ : ℝ := min η₀ (min ((1 / (C0 + 1)) ^ 2) (q ^ 8)) with hη₁_def
  have hη₁ : 0 < η₁ := lt_min hη₀ (lt_min (by positivity) (by positivity))
  -- the choice of `δ`
  set T0 : ℝ := 2 ^ 17 * (Bχ * Cψ) with hT0_def
  have hT0 : 0 ≤ T0 := by positivity
  set e : ℝ := min (min ε (1 / 8)) (min (1 / 2) a) with he_def
  have he : 0 < e := lt_min (lt_min hε (by norm_num)) (lt_min (by norm_num) ha)
  have heε : e ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have he8 : e ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have he2 : e ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hea : e ≤ a := (min_le_right _ _).trans (min_le_right _ _)
  set S : ℝ := Cψ + T0 + K16 * (T0 + 1) + 1 with hS_def
  have hS : 0 < S := by positivity
  set δ : ℝ := min (min (min δψ δ16) (min δ₀ δnc)) (min (min (1 / 16) δd) (e / S)) with hδ_def
  have hδ : 0 < δ := lt_min (lt_min (lt_min hδψ hδ16) (lt_min hδ₀ hδnc))
    (lt_min (lt_min (by norm_num) hδd) (by positivity))
  have hδψ' : δ ≤ δψ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ16' : δ ≤ δ16 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ₀' : δ ≤ δ₀ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδnc' : δ ≤ δnc := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ16'' : δ ≤ 1 / 16 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδd' : δ ≤ δd := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδS : δ ≤ e / S := (min_le_right _ _).trans (min_le_right _ _)
  have hSδ : S * δ ≤ e := by rw [le_div_iff₀ hS] at hδS; linarith
  have hCψδ : Cψ * δ ≤ e := by
    have : S * δ = Cψ * δ + T0 * δ + K16 * (T0 + 1) * δ + δ := by rw [hS_def]; ring
    nlinarith [mul_nonneg hT0 hδ.le, mul_nonneg (mul_nonneg hK16 (by linarith : 0 ≤ T0 + 1)) hδ.le]
  have hT0δ : T0 * δ ≤ e := by
    have : S * δ = Cψ * δ + T0 * δ + K16 * (T0 + 1) * δ + δ := by rw [hS_def]; ring
    nlinarith [mul_nonneg hCψ hδ.le, mul_nonneg (mul_nonneg hK16 (by linarith : 0 ≤ T0 + 1)) hδ.le]
  have hKδ : K16 * (T0 * δ + δ) ≤ e := by
    have : S * δ = Cψ * δ + T0 * δ + K16 * (T0 * δ + δ) + δ := by rw [hS_def]; ring
    nlinarith [mul_nonneg hCψ hδ.le, mul_nonneg hT0 hδ.le]
  -- the constant
  set Cbig : ℝ := (1 / 8) / η₁ ^ (1 / 8 : ℝ) with hCbig_def
  have hCbig : 0 ≤ Cbig := by positivity
  set Cg : ℝ := max (K1 * (2 ^ 2 * (Bw * L))) (max Cbig Cd) with hCg_def
  have hCg1 : K1 * (2 ^ 2 * (Bw * L)) ≤ Cg := le_max_left _ _
  have hCg2 : Cbig ≤ Cg := (le_max_left _ _).trans (le_max_right _ _)
  have hCg3 : Cd ≤ Cg := (le_max_right _ _).trans (le_max_right _ _)
  have hCg0 : 0 ≤ Cg := hCbig.trans hCg2
  refine ⟨δ, hδ, Cg, hCg0, fun G hG gL g hgG hlink hgs hgsm hGK hGδ η hη0 hη1 hdist => ?_⟩
  have hGb : ∀ k ≤ 18, ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - G₀ y) x‖ ≤ δ :=
    fun k hk x => hGδ k hk x
  have hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp := fun x v => by
    rw [← hlink]
    have := congrArg (fun T : E3 →L[ℝ] E3 => T v) (hgG x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rw [this]
  have hgK : ∀ x ∉ closedBall (0 : E3) r,
      g x = Real.exp (2 * hypMu x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    fun x hx => matrix_eq_exp_of_mulVec hg (hGK x hx)
  have hnotK : ∀ z : E3, r < ‖z‖ → z ∉ closedBall (0 : E3) r := fun z hz h => by
    rw [mem_closedBall_zero_iff] at h; linarith
  -- simplicity on `ball 0 (3/8)`
  have hconj := hnc G hG hGK fun k hk x => (hGb k (by omega) x).trans hδnc'
  have hsimple := simpleBallHyps_of_noConjugatePoints_iter hR hG hr (by linarith)
    (by norm_num) (by norm_num) (δ := 1 / 16) le_rfl hGK
    (fun k hk x => (hGb k (by omega) x).trans hδ16'') hconj
  -- the gauge and its smallness
  set ψ := gaugeMap hG hR hypProfile (-(3 / 8)) with hψ_def
  have hψc : ∀ n : ℕ, ContDiff ℝ n ψ := fun n =>
    contDiff_gaugeMap hG hR contDiff_hypProfile _ n
  have hu17 := hψsm G hG δ hδψ' (fun j hj x => hGb j (by omega) x)
  have hu1 : ∀ j ≤ 17, ∀ x ∈ ball (0 : E3) (3 / 8),
      ‖iteratedFDeriv ℝ j (fun y => ψ y - y) x‖ ≤ 1 / 2 := fun j hj x hx =>
    (hu17 j hj x hx).trans (hCψδ.trans he2)
  -- the cut-off gauge `Φ' = id + χ (ψ - id)`
  set Φ' : E3 → E3 := fun y => y + χ y • (ψ y - y) with hΦ'_def
  have hΦ'sub : (fun y => Φ' y - y) = fun y => χ y • (ψ y - y) := by
    funext y; simp only [Φ', add_sub_cancel_left]
  have hΦ'c : ∀ n : ℕ, ContDiff ℝ n Φ' := fun n =>
    contDiff_id.add ((χ.contDiff).smul ((hψc n).sub contDiff_id))
  set θ := T0 * δ with hθ_def
  have hθ0 : 0 ≤ θ := by positivity
  have hcut : ∀ k ≤ 17, ∀ y, ‖iteratedFDeriv ℝ k (fun y => Φ' y - y) y‖ ≤ θ := by
    rw [hΦ'sub]
    intro k hk y
    have h := norm_iteratedFDeriv_smul_sub_le hχs hBχ (O := ball (0 : E3) (3 / 8))
      (fun y hy => by
        have hyn : 3 / 8 ≤ ‖y‖ := by rwa [mem_ball_zero_iff, not_lt] at hy
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show y ∈ {z : E3 | ρ + 7 * a < ‖z‖} by simp only [mem_ofPred_eq]; linarith)]
          with z hz
        exact hχ0 z (le_of_lt hz))
      (hψc 17) (by positivity) hu17 k hk y
    calc _ ≤ 2 ^ 17 * (Bχ * (Cψ * δ)) := h
      _ = θ := by rw [hθ_def, hT0_def]; ring
  have hθe : θ ≤ e := hT0δ
  have hΦ'y : ∀ y, ‖Φ' y - y‖ ≤ θ := fun y => by
    have := hcut 0 (by norm_num) y; rwa [norm_iteratedFDeriv_zero] at this
  have hDΦ' : ∀ x, ‖fderiv ℝ Φ' x - ContinuousLinearMap.id ℝ E3‖ ≤ θ := fun x => by
    have h := hcut 1 (by norm_num) x
    rw [norm_iteratedFDeriv_one, fderiv_fun_sub (f := Φ') (g := fun z : E3 => z)
      ((hΦ'c 1).differentiable (by simp) x) differentiableAt_fun_id, fderiv_fun_id] at h
    exact h
  have hθ1 : θ < 1 := by linarith
  obtain ⟨Φ, hΦ, -⟩ := exists_homeomorph_of_norm_fderiv_sub_id_le (hΦ'c 1) le_rfl hθ0 hθ1 hDΦ'
  have hΦs : ∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3) := fun n => by
    obtain ⟨Ψ, hΨ, hsymm⟩ := exists_homeomorph_of_norm_fderiv_sub_id_le (hΦ'c (n + 1))
      (by exact_mod_cast Nat.le_add_left 1 n) hθ0 hθ1 hDΦ'
    have : Ψ = Φ := Homeomorph.ext fun x => by rw [hΨ, hΦ]
    rw [this] at hsymm
    exact hsymm.of_le (by exact_mod_cast Nat.le_succ n)
  have hopenOut : ∀ s : ℝ, IsOpen {z : E3 | s < ‖z‖} := fun s =>
    isOpen_lt continuous_const continuous_norm
  have hΦid : ∀ x : E3, ρ + 7 * a < ‖x‖ → (Φ : E3 → E3) =ᶠ[nhds x] id := fun x hx => by
    rw [hΦ]
    filter_upwards [(hopenOut (ρ + 7 * a)).mem_nhds hx] with z hz
    change z + χ z • (ψ z - z) = z
    rw [hχ0 z (le_of_lt hz), zero_smul, add_zero]
  have hΦψ : ∀ x : E3, ‖x‖ < ρ + 6 * a → (Φ : E3 → E3) =ᶠ[nhds x] ψ := fun x hx => by
    rw [hΦ]
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with z hz
    change z + χ z • (ψ z - z) = ψ z
    rw [hχ1 z (mem_ball_zero_iff.mp hz).le, one_smul, add_sub_cancel]
  have hidΩ : ∀ x ∉ ball (0 : E3) (ρ + 8 * a), Φ x = x := fun x hx => by
    rw [mem_ball_zero_iff, not_lt] at hx
    exact (hΦid x (by linarith)).eq_of_nhds
  -- the tensor
  set f := gaugedTensorH Φ g with hf_def
  have hfpt : ∀ i j y, f i j y = pullTensor hypProfile gL Φ' j i y := fun i j y => by
    rw [hf_def, hΦ]; exact gaugedTensorH_eq_pullTensor hlink i j y
  have hf0near : ∀ i j x, ρ + 7 * a < ‖x‖ → f i j =ᶠ[nhds x] fun _ => 0 := fun i j x hx => by
    filter_upwards [(hopenOut (ρ + 7 * a)).mem_nhds hx] with z hz
    have hz' : ρ + 7 * a < ‖z‖ := hz
    exact gaugedTensorH_eq_zero (hgK z (hnotK z (by linarith)))
      (hΦid z hz) i j
  have hP16 := hpull16 G gL δ θ hδ16' hG.smooth hgG (fun j hj x => hGb j (by omega) x) Φ'
    hΦ'c (hθe.trans he2) (fun k hk y => hcut k (by omega) y)
  have hKe : K16 * (θ + δ) ≤ e := hKδ
  have hzeroD : ∀ (h : E3 → ℝ) (n : ℕ) (x : E3), h =ᶠ[nhds x] (fun _ => 0) →
      ‖iteratedFDeriv ℝ n h x‖ = 0 := fun h n x hh => by
    rw [(hh.iteratedFDeriv ℝ n).eq_of_nhds, show (fun _ : E3 => (0 : ℝ)) = 0 from rfl,
      iteratedFDeriv_zero]
    simp
  have hfD : ∀ n ≤ 16, ∀ i j x, ‖iteratedFDeriv ℝ n (f i j) x‖ ≤ e := by
    intro n hn i j x
    by_cases hx : ‖x‖ ≤ 1
    · have hfeq : f i j = pullTensor hypProfile gL Φ' j i := funext (hfpt i j)
      rw [hfeq]; exact (hP16 x hx n hn j i).trans hKe
    · rw [hzeroD _ n x (hf0near i j x (by linarith))]; exact he.le
  have hfs : ∀ i j x, f i j x = f j i x := gaugedTensorH_symm Φ hgs
  have hfc : ∀ i j, ContDiff ℝ 16 (f i j) := fun i j => by
    have hc := contDiff_gaugedTensorH (n := 16) (g := g) (Φ := (Φ : E3 → E3))
      (by rw [hΦ]; exact hΦ'c 17) (fun k l => hgsm k l 16) i j
    exact_mod_cast hc
  have hfK : ∀ i j x, f i j x ≠ 0 → x ∈ closedBall (0 : E3) (ρ + 7 * a) := fun i j x h => by
    by_contra hx
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact h (hf0near i j x hx).eq_of_nhds
  have hfexp : ∀ i j x, |f i j x| ≤ Real.exp (2 * hypMu x) / 3 := by
    intro i j x
    by_cases hx : ‖x‖ ≤ ρ + 7 * a
    · have h1 := hfD 0 (by norm_num) i j x
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
      have h2 := exp_two_hypMu_ge (x := x) (by linarith)
      linarith
    · rw [(hf0near i j x (by linarith)).eq_of_nhds, abs_zero]; positivity
  -- the plane `x₀ = -3/8` is outside `closedBall 0 r`
  have hGc : ∀ z : E3, z 0 = -(3 / 8) →
      G z = Real.exp (-2 * hypProfile (-(3 / 8))) • ContinuousLinearMap.id ℝ E3 := by
    intro z hz
    have hzK : z ∉ closedBall (0 : E3) r := fun hzK => by
      have h1 : ‖z‖ ≤ r := by rwa [mem_closedBall_zero_iff] at hzK
      have h2 := habs z
      rw [hz, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)] at h2
      linarith
    rw [hGK z hzK, heightCometric_hyp_apply, hypMu, hz]
  -- the lens bound (S3a-4b)
  have hdata : ∀ p : E3, ‖p‖ = ρ → ∀ p' : E3, ‖p'‖ = ρ →
      |riemDist (closedBall (0 : E3) ρ) g p p' -
        riemDist (closedBall (0 : E3) ρ) (expConformalMetric hypMu) p p'| ≤ η := by
    intro p hp p' hp'
    have := hdist p (by rw [frontier_ball 0 hρ0.ne', mem_sphere_zero_iff_norm]; exact hp)
      p' (by rw [frontier_ball 0 hρ0.ne', mem_sphere_zero_iff_norm]; exact hp')
    rwa [closure_ball 0 hρ0.ne'] at this
  have hlens' : η ≤ η₁ → ∀ x : E3, ρ ≤ ‖x‖ → -(3 / 8) ≤ x 0 → x 0 ≤ 3 / 8 →
      ‖x‖ ^ 2 - x 0 ^ 2 ≤ 1 / 4 → ‖ψ x - x‖ ≤ C0 * Real.sqrt η := by
    intro hηs x h1 h2 h3 h4
    refine hlens G hG g hg hsimple.simple (fun z hz => hGK z (hnotK z hz))
      (fun z hz => hgK z (hnotK z hz)) (fun j hj x => (hGb j (by omega) x).trans hδ₀') η hη0
      (hηs.trans (min_le_left _ _)) hdata x h1 h2 h3 (fun s hs => ?_)
    refine (norm_linePoint_le_one h4 ?_).trans (by norm_num)
    exact (sq_le_of_mem_Icc hs).trans (max_le (by norm_num) (by norm_num))
  have hC0η : η ≤ η₁ → C0 * Real.sqrt η ≤ 1 := by
    intro hηs
    have h1 : η ≤ (1 / (C0 + 1)) ^ 2 := hηs.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : Real.sqrt η ≤ 1 / (C0 + 1) := by
      calc Real.sqrt η ≤ Real.sqrt ((1 / (C0 + 1)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 1 / (C0 + 1) := Real.sqrt_sq (by positivity)
    have h3 : C0 * (1 / (C0 + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    calc C0 * Real.sqrt η ≤ C0 * (1 / (C0 + 1)) := mul_le_mul_of_nonneg_left h2 hC0
      _ ≤ 1 := h3
  have hq8 : 0 ≤ η ^ (1 / 8 : ℝ) := Real.rpow_nonneg hη0 _
  -- the row of `f` (S3b-3)
  have hrow : ∀ j, ∀ m : ℕ, m ≤ 1 → ∀ x,
      ‖iteratedFDeriv ℝ m (f 0 j) x‖ ≤ Cg * η ^ (1 / 8 : ℝ) := by
    intro j m hm x
    by_cases hηs : η ≤ η₁
    swap
    · -- large `η`: the crude bound
      have h1 : η₁ ^ (1 / 8 : ℝ) ≤ η ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow hη₁.le (le_of_lt (not_le.mp hηs)) (by norm_num)
      have hpos : 0 < η₁ ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hη₁ _
      have hc : Cbig * η₁ ^ (1 / 8 : ℝ) = 1 / 8 := div_mul_cancel₀ _ hpos.ne'
      have hb : 1 / 8 ≤ Cbig * η ^ (1 / 8 : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 hCbig; linarith
      calc ‖iteratedFDeriv ℝ m (f 0 j) x‖ ≤ e := hfD m (by omega) 0 j x
        _ ≤ 1 / 8 := he8
        _ ≤ Cbig * η ^ (1 / 8 : ℝ) := hb
        _ ≤ Cg * η ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right hCg2 hq8
    have hRHS : 0 ≤ Cg * η ^ (1 / 8 : ℝ) := mul_nonneg hCg0 hq8
    by_cases hx1 : ‖x‖ < ρ + 6 * a
    · -- inside: the gauge condition
      have hev : f 0 j =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx1)] with y hy
        have hyn : ‖y‖ < ρ + 6 * a := mem_ball_zero_iff.mp hy
        have hy38 : ‖y‖ < 3 / 8 := by linarith
        rw [hfs 0 j y, hf_def, gaugedTensorH_eq_gaugeTensor hG hR hlink (hΦψ y hyn) j 0]
        refine gaugeTensor_zero_left hG hR hgG contDiff_hypProfile.continuous hGc
          (by linarith [neg_abs_le (y 0), habs y])
          (gauge_confined_defect hG hR le_rfl hy38 fun s hs => ?_) j
        by_cases hz : ‖linePoint (-(3 / 8)) y s‖ < 3 / 8
        · have := hu1 0 (by norm_num) _ (mem_ball_zero_iff.mpr hz)
          rw [norm_iteratedFDeriv_zero] at this
          linarith
        · rw [not_lt] at hz
          have hz0 : linePoint (-(3 / 8)) y s 0 = s := linePoint_zero _ _ _
          have hzn := norm_linePoint_sq (-(3 / 8)) y s
          have hy2 : ‖y‖ ^ 2 ≤ (3 / 8) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy38.le 2
          refine (hlens' hηs _ (by linarith) (by rw [hz0]; exact hs.1)
            (by rw [hz0]; linarith [hs.2, le_abs_self (y 0), habs y]) ?_).trans (hC0η hηs)
          rw [hzn, hz0]; nlinarith [sq_nonneg (y 0)]
      rw [hzeroD _ m x hev]; exact hRHS
    by_cases hx2 : ρ + 7 * a < ‖x‖
    · rw [hzeroD _ m x (hf0near 0 j x hx2)]; exact hRHS
    rw [not_lt] at hx1
    rw [not_lt] at hx2
    -- the annulus: compare with `Φr = id + w (ψ - id)` and `G = G₀`
    have hann := annulus_jet_bounds (ρ := ρ) hψc ha hC0 hη0 hη1
      (fun j hj z hz1 hz2 => (hu1 j (by omega) z (by rw [mem_ball_zero_iff]; linarith)).trans
        (by norm_num))
      (fun z hz1 hz2 => by
        have h38 : ‖z‖ < 3 / 8 := by linarith
        have hz2' : ‖z‖ ^ 2 ≤ (3 / 8) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) h38.le 2
        exact hlens' hηs z hz1.le (by linarith [neg_abs_le (z 0), habs z])
          (by linarith [le_abs_self (z 0), habs z]) (by nlinarith [sq_nonneg (z 0)]))
    set Φr : E3 → E3 := fun y => y + w y • (ψ y - y) with hΦr_def
    have hΦrc : ∀ n : ℕ, ContDiff ℝ n Φr := fun n =>
      contDiff_id.add ((hws.of_le (by exact_mod_cast le_top)).smul ((hψc n).sub contDiff_id))
    set θr : ℝ := 2 ^ 2 * (Bw * (L * η ^ (1 / 8 : ℝ))) with hθr_def
    have hcutr : ∀ k ≤ 2, ∀ y, ‖iteratedFDeriv ℝ k (fun y => Φr y - y) y‖ ≤ θr := by
      rw [show (fun y => Φr y - y) = fun y => w y • (ψ y - y) by
        funext y; simp only [Φr, add_sub_cancel_left]]
      refine norm_iteratedFDeriv_smul_sub_le hws hBw
        (O := {z : E3 | ρ + 4 * a < ‖z‖ ∧ ‖z‖ < ρ + 8 * a}) (fun y hy => ?_) (hψc 2)
        (by positivity) (fun k hk y hy => hann k hk y hy.1 hy.2)
      simp only [mem_ofPred_eq, not_and_or, not_lt] at hy
      rcases hy with hy | hy
      · filter_upwards [isOpen_ball.mem_nhds
          (show y ∈ ball (0 : E3) (ρ + 5 * a) by rw [mem_ball_zero_iff]; linarith)] with z hz
        simp only [w, hχin1 z (mem_ball_zero_iff.mp hz).le, sub_self, mul_zero]
      · filter_upwards [(hopenOut (ρ + 7 * a)).mem_nhds
          (show y ∈ {z : E3 | ρ + 7 * a < ‖z‖} by simp only [mem_ofPred_eq]; linarith)]
          with z hz
        simp only [w, hχ0 z (le_of_lt hz), zero_mul]
    have hθr : θr ≤ 1 / 2 := by
      have h1 : η ≤ q ^ 8 := hηs.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : η ^ (1 / 8 : ℝ) ≤ q := by
        calc η ^ (1 / 8 : ℝ) ≤ (q ^ 8) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow hη0 h1 (by norm_num)
          _ = q := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
      have h3 : q * (8 * (4 * (Bw * L) + 1)) = 1 := by
        rw [hq_def]; field_simp
      have hBL : 0 ≤ Bw * L := mul_nonneg hBw0 hL0
      have h4 : Bw * (L * η ^ (1 / 8 : ℝ)) ≤ Bw * L * q := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hBL
      rw [hθr_def]; nlinarith
    have hP1 := hpull1 G₀ (metric0 hypProfile) 0 θr hδ1.le
      (isCometric_height contDiff_hypProfile).smooth metric0_comp_G₀
      (fun j hj x => by
        simp only [sub_self]
        rw [show (fun _ : E3 => (0 : E3 →L[ℝ] E3)) = 0 from rfl, iteratedFDeriv_zero]
        simp)
      Φr hΦrc hθr (fun k hk y => hcutr k (by omega) y) x (by linarith) m hm j 0
    have hloc : f 0 j =ᶠ[nhds x] pullTensor hypProfile (metric0 hypProfile) Φr j 0 := by
      filter_upwards [((hopenOut (ρ + 11 / 2 * a)).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds
        (show x ∈ {z : E3 | ρ + 11 / 2 * a < ‖z‖} ∩ {z : E3 | ‖z‖ < 3 / 8} by
          simp only [mem_inter_iff, mem_ofPred_eq]; constructor <;> linarith)] with y hy
      have hy1 : ρ + 11 / 2 * a < ‖y‖ := hy.1
      have hev : Φ' =ᶠ[nhds y] Φr := by
        filter_upwards [(hopenOut (ρ + 11 / 2 * a)).mem_nhds hy1] with z hz
        simp only [Φ', Φr, w, hχin0 z (le_of_lt hz), sub_zero, mul_one]
      have hΦ'yn : r < ‖Φ' y‖ := by
        have h1 := norm_le_norm_add_norm_sub' y (Φ' y)
        rw [norm_sub_rev] at h1
        linarith [hΦ'y y]
      have hgLm : gL (Φ' y) = metric0 hypProfile (Φ' y) :=
        gL_eq_metric0 hgG (hGK _ (hnotK _ hΦ'yn))
      rw [hfpt]
      simp only [pullTensor]
      rw [hgLm, hev.fderiv_eq, hev.eq_of_nhds]
    rw [(hloc.iteratedFDeriv ℝ m).eq_of_nhds]
    calc _ ≤ K1 * (θr + 0) := hP1
      _ = K1 * (2 ^ 2 * (Bw * L)) * η ^ (1 / 8 : ℝ) := by rw [hθr_def]; ring
      _ ≤ Cg * η ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right hCg1 hq8
  -- boundary distances on `∂(ball 0 (ρ + 8a))` (S3b-4)
  have hΦ1 : ContDiff ℝ 1 (Φ : E3 → E3) := by rw [hΦ]; exact_mod_cast hΦ'c 1
  have hdΦ : ∀ p ∈ frontier (ball (0 : E3) (ρ + 8 * a)),
      ∀ p' ∈ frontier (ball (0 : E3) (ρ + 8 * a)),
      |riemDist (closure (ball (0 : E3) (ρ + 8 * a))) (perturbedMetric hypMu f) p p' -
        riemDist (closure (ball (0 : E3) (ρ + 8 * a))) (expConformalMetric hypMu) p p'| ≤
          Cg * η ^ (1 / 8 : ℝ) := by
    intro p hp p' hp'
    have hne : ρ + 8 * a ≠ 0 := by positivity
    have hpn : p ∉ ball (0 : E3) (ρ + 8 * a) := by
      rw [frontier_ball 0 hne, mem_sphere_zero_iff_norm] at hp
      rw [mem_ball_zero_iff]; linarith
    have hpn' : p' ∉ ball (0 : E3) (ρ + 8 * a) := by
      rw [frontier_ball 0 hne, mem_sphere_zero_iff_norm] at hp'
      rw [mem_ball_zero_iff]; linarith
    rw [hf_def, perturbedMetric_gaugedTensorH,
      boundary_rigidity_isometry_gauge_invariance hΦ1 (by exact_mod_cast hΦs 1)
        (fun x => Φ.symm_apply_apply x) (fun y => Φ.apply_symm_apply y)
        (mem_iff_of_injective_of_eq_self Φ.injective subset_closure hidΩ)
        (hidΩ p hpn) (hidΩ p' hpn')]
    have h := hdist' G hG gL g hgG hlink hgs hgsm hGK (fun k hk x => (hGb k hk x).trans hδd')
      η hη0 hη1 hdist p hp p' hp'
    rw [Real.rpow_one] at h
    have hηq : η ≤ η ^ (1 / 8 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge' hη0 hη1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
        (by norm_num : (1 / 8 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    calc _ ≤ Cd * η := h
      _ ≤ Cd * η ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_left hηq hCd
      _ ≤ Cg * η ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right hCg3 hq8
  refine ⟨Φ, hidΩ, fun n => by rw [hΦ]; exact hΦ'c n, hΦs, f,
    fun x => (congrFun (perturbedMetric_gaugedTensorH Φ g) x).symm, hfc, hfs, hfK,
    fun i j x => (hfD 16 le_rfl i j x).trans heε, hfexp, hrow, hdΦ⟩

/-- **The gauge with a defect holds** (S3 discharged, using S3b-4 `distanceDefectHyp_hyp` from
#1353): `GaugeWithDefectHyp r ρ (ρ + 8a) (closedBall 0 (ρ + 7a)) (1/8)` for `0 < r < ρ ≤ 1/4`,
`a = (3/8 - ρ)/12`. No named hypothesis. -/
theorem gaugeWithDefectHyp_hyp {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) :
    GaugeWithDefectHyp r ρ (ρ + 8 * ((3 / 8 - ρ) / 12))
      (closedBall 0 (ρ + 7 * ((3 / 8 - ρ) / 12))) (1 / 8) :=
  gaugeWithDefectHyp_of_distanceDefect hr hrρ hρ4 rfl
    (distanceDefectHyp_hyp hr hrρ (by linarith) (by linarith))

/-- **Hölder stability of local boundary rigidity on a small hyperbolic ball** (BR-STAB-3D,
S5 + S3 + S3b-4), with no named hypothesis. `g₀ = e^{2μ} δ` hyperbolic, `Ω = ball 0 ρ`,
`0 < r < ρ ≤ 1/4`, flow radius `R ≥ 3/8`. There are `δ > 0` and `C ≥ 0` such that every smooth
metric `g = G⁻¹` with `G = G₀` off `closedBall 0 r`, `‖D^k (G - G₀)‖ ≤ δ` (`k ≤ 18`), whose
boundary distances on `∂Ω` are within `η ≤ 1` of those of `g₀`, has a diffeomorphism `Φ`, the
identity off `ball 0 (ρ + 8a)` (`a = (3/8 - ρ)/12`, so off `ball 0 (3/8)`), with
`|(Φ^* g - g₀)ᵢⱼ| ≤ C η^{1/80}` everywhere. -/
theorem local_boundary_stability_hyperbolic_ball_final {r ρ R : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (hρ4 : ρ ≤ 1 / 4) (hR : 3 / 8 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : E3 → E3 →L[ℝ] E3) (_hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3) (g : AnisoMatR 3),
      (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) → (∀ x, (g x).IsSymm) →
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) →
      (∀ z ∉ closedBall (0 : E3) r, G z = heightCometric hypProfile z) →
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric hypProfile y) x‖ ≤ δ) →
      ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      (∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
        |riemDist (closure (ball (0 : E3) ρ)) g p p' -
          riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p'| ≤ η) →
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ ball (0 : E3) (ρ + 8 * ((3 / 8 - ρ) / 12)), Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∀ x i j, |pullbackMetric Φ g x i j - expConformalMetric hypMu x i j| ≤
          C * η ^ ((1 / 8 : ℝ) / 10) := by
  have hρ0 : 0 < ρ := hr.trans hrρ
  exact HolderBoundaryStabilityHyp3D.local_boundary_stability_hyperbolic_ball_of_gauge
    (ρ' := 3 / 8) (by linarith) (by linarith) (by linarith) (by norm_num) hR
    (isCompact_closedBall _ _) (closedBall_subset_ball (by linarith)) (by norm_num)
    (gaugeWithDefectHyp_hyp hr hrρ hρ4)

end MathlibExt.Analysis.Scattering.GaugeWithDefect3D

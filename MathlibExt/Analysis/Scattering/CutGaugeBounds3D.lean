/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D
public import MathlibExt.Analysis.Scattering.LandauInterpolation3D

/-!
# The cut-off gauge: jet bounds (BR-STAB-3D, rung S3b-1)

For `η > 0` the semigeodesic gauge `ψ` is no longer the identity off the perturbation, so it is
cut off smoothly: `Φ' = id + χ (ψ - id)` with a radial bump `χ`. This file has the analytic
ingredients, with no reference to boundary distances:

* `norm_iteratedFDeriv_smul_sub_le`: if `w` is smooth with bounded derivatives and vanishes near
  every point off an open `O`, and `‖D^k (ψ - id)‖ ≤ θ` on `O` (`k ≤ N`), then
  `‖D^k (w • (ψ - id))‖ ≤ 2^N B_w θ` everywhere.
* `exists_bump_bound`: a smooth compactly supported `w` has such a bound `B_w`.
* `exists_gaugeMap_sub_id_small`: `‖D^j (ψ - id)‖ ≤ C δ` on `ball 0 r_b` for `j ≤ k`, when `G` is
  `δ`-close to `G₀` to order `k + 1` (from `SemigeodesicGaugeSmallHyp3D.exists_gaugeHatB_diff`).
* `norm_fderiv_le_landau_annulus_pow`: Landau interpolation on an annulus in the `η^p ↦ η^{p/2}`
  form (from `LandauInterpolation3D.norm_fderiv_le_landau_annulus`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CutGaugeBounds3D

open Real Metric Set Filter Function
open scoped NNReal Nat
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.MetricFieldDifference
open MathlibExt.Analysis.Scattering.MetricFieldDifferenceBg
open MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D
open MathlibExt.Analysis.Scattering.LandauInterpolation3D

noncomputable section

local notation "E3" => Ed 3

/-! ## Cutting off a near-identity map -/

/-- **Leibniz for the cut-off difference.** `w` smooth, `‖D^k w‖ ≤ B_w` (`k ≤ N`), `w = 0` near
every point off `O`, `‖D^k (ψ - id)‖ ≤ θ` on `O`: then `‖D^k (w • (ψ - id))‖ ≤ 2^N B_w θ`
everywhere. -/
theorem norm_iteratedFDeriv_smul_sub_le {w : E3 → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) {N : ℕ}
    {Bw : ℝ} (hBw : ∀ k ≤ N, ∀ y, ‖iteratedFDeriv ℝ k w y‖ ≤ Bw) {O : Set E3}
    (hO : ∀ y ∉ O, w =ᶠ[nhds y] fun _ => 0) {ψ : E3 → E3} (hψ : ContDiff ℝ N ψ) {θ : ℝ}
    (hθ : 0 ≤ θ) (hu : ∀ k ≤ N, ∀ y ∈ O, ‖iteratedFDeriv ℝ k (fun y => ψ y - y) y‖ ≤ θ) :
    ∀ k ≤ N, ∀ y, ‖iteratedFDeriv ℝ k (fun y => w y • (ψ y - y)) y‖ ≤ 2 ^ N * (Bw * θ) := by
  have hBw0 : 0 ≤ Bw := (norm_nonneg _).trans (hBw 0 (Nat.zero_le _) 0)
  intro k hk y
  by_cases hy : y ∈ O
  · have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ N := by exact_mod_cast hk
    have h := norm_iteratedFDeriv_smul_le' (hw.of_le (by exact_mod_cast le_top))
      ((hψ.sub contDiff_id).of_le hk') y (a := Bw) (b := θ)
      (fun i hi => hBw i (hi.trans hk) y) (fun i hi => hu i (hi.trans hk) y hy)
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk)
      (by positivity))
  · have hev : (fun y => w y • (ψ y - y)) =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [hO y hy] with z hz
      simp [hz]
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, show (fun _ : E3 => (0 : E3)) = 0 from rfl,
      iteratedFDeriv_zero]
    simp only [Pi.zero_apply, norm_zero]
    positivity

/-- A smooth function vanishing off a ball has globally bounded derivatives. -/
theorem exists_bump_bound {w : E3 → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) {R : ℝ}
    (hsupp : ∀ y : E3, R ≤ ‖y‖ → w y = 0) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ N, ∀ y, ‖iteratedFDeriv ℝ k w y‖ ≤ B :=
  exists_uniform_bound (isBoundedContDiff_of_compact_support hw hsupp N).2

/-! ## Smallness of the gauge to every order on the ball -/

/-- **`ψ - id` is `O(δ)` to order `k` on `ball 0 r_b`** (hyperbolic background, start plane
`x₀ = c ≤ -r_b`, `2|c| + 3 r_b ≤ R`), when `G` is `δ`-close to `G₀` to order `k + 1`. -/
theorem exists_gaugeMap_sub_id_small {R : ℝ} (hR : 0 < R) {c rb : ℝ} (hrb : 0 < rb)
    (hcr : c ≤ -rb) (hRr : 2 * |c| + 3 * rb ≤ R) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C δ₁ : ℝ, 0 ≤ C ∧ 0 < δ₁ ∧ ∀ (G : E3 → E3 →L[ℝ] E3) (hG : IsCometric G) (δ : ℝ),
      δ ≤ δ₁ →
      (∀ j ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ j
        (fun y => G y - heightCometric HyperbolicBackground3D.hypProfile y) x‖ ≤ δ) →
      ∀ j ≤ k, ∀ x ∈ ball (0 : E3) rb, ‖iteratedFDeriv ℝ j
        (fun y => gaugeMap hG hR HyperbolicBackground3D.hypProfile c y - y) x‖ ≤ C * δ := by
  set m := HyperbolicBackground3D.hypProfile
  have hm : ContDiff ℝ (⊤ : ℕ∞) m := HyperbolicBackground3D.contDiff_hypProfile
  obtain ⟨Tb, hTb⟩ := (isCompact_Icc (a := -rb) (b := rb)).exists_bound_of_continuousOn
    (contDiff_gaugeTime hm c 1).continuous.continuousOn
  set T : ℝ := max Tb 0
  have hT : 0 ≤ T := le_max_right _ _
  have habs : ∀ y : E3, |y 0| ≤ ‖y‖ := fun y => by
    have := PiLp.norm_apply_le y 0
    rwa [Real.norm_eq_abs] at this
  have hTt : ∀ y ∈ ball (0 : E3) rb, |gaugeTime m c (y 0)| ≤ T + 1 := fun y hy => by
    have hy := mem_ball_zero_iff.mp hy
    have h := hTb (y 0) ⟨by linarith [neg_abs_le (y 0), habs y], by
      linarith [le_abs_self (y 0), habs y]⟩
    rw [Real.norm_eq_abs] at h
    linarith [le_max_left Tb 0]
  obtain ⟨C, δ₁, hC, hδ₁, hhat⟩ := exists_gaugeHatB_diff c hm hT hR hrb k hk
  refine ⟨C, δ₁, hC, hδ₁, fun G hG δ hδ hGb j hj x hx => ?_⟩
  have hd := hhat G hG δ hδ hGb j hj x
  have hψ0 := gaugeHatB_bg_eventuallyEq c hT hR hm hrb le_rfl hcr hRr hTt hx
  have hψU : gaugeHatB m c hT hR hG hrb =ᶠ[nhds x] gaugeMap hG hR m c := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact gaugeHatB_eq_gaugeMap c hT hR hG hrb
      ((habs y).trans (mem_ball_zero_iff.mp hy).le) (hTt y hy)
  have hev : (fun y => gaugeMap hG hR m c y - y) =ᶠ[nhds x]
      fun y => gaugeHatB m c hT hR hG hrb y - gaugeHatB m c hT hR (isCometric_height hm) hrb y := by
    filter_upwards [hψU, hψ0] with y h1 h2
    rw [h1, h2]
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hd

/-! ## Landau on an annulus, power form -/

/-- **Landau interpolation on an annulus, `η^p ↦ η^{p/2}`.** If `‖f‖ ≤ A η^p` and `‖D²f‖ ≤ M` on an
open `O` containing the annulus `ρ₀ < ‖z‖ < R'`, then `‖Df(x)‖ ≤ (2 √(2AM) + 4A/s₀) η^{p/2}` for
`ρ_a ≤ ‖x‖ ≤ ρ_b`, `s₀ < ρ_a - ρ₀`, `ρ_b + s₀ < R'`, `0 ≤ η ≤ 1`. -/
theorem norm_fderiv_le_landau_annulus_pow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E3 → F} {O : Set E3} (hO : IsOpen O) (hf : ContDiffOn ℝ 2 f O)
    {A M p η ρ₀ ρa ρb R' s₀ : ℝ} (hA : 0 ≤ A) (hp : 0 ≤ p) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hannO : {z : E3 | ρ₀ < ‖z‖ ∧ ‖z‖ < R'} ⊆ O) (he : ∀ z ∈ O, ‖f z‖ ≤ A * η ^ p)
    (hM : ∀ z ∈ O, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M) (hs₀ : 0 < s₀) (hρa : s₀ < ρa - ρ₀)
    (hρb : ρb + s₀ < R') {x : E3} (hx₁ : ρa ≤ ‖x‖) (hx₂ : ‖x‖ ≤ ρb) :
    ‖fderiv ℝ f x‖ ≤ (2 * Real.sqrt (2 * A * M) + 4 * A / s₀) * η ^ (p / 2) := by
  have hxO : x ∈ O := hannO ⟨by linarith, by linarith⟩
  have hM0 : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans (hM x hxO)
  have h := norm_fderiv_le_landau_annulus hO hf hannO he hM hs₀ hρa hρb hx₁ hx₂
  have hq0 : 0 ≤ η ^ (p / 2) := Real.rpow_nonneg hη0 _
  have hsq : Real.sqrt (2 * (A * η ^ p) * M) = Real.sqrt (2 * A * M) * η ^ (p / 2) := by
    rw [show 2 * (A * η ^ p) * M = (2 * A * M) * η ^ p by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (η ^ p), ← Real.rpow_mul hη0]
    ring_nf
  have hle : η ^ p ≤ η ^ (p / 2) :=
    Real.rpow_le_rpow_of_exponent_ge' hη0 hη1 (by linarith) (by linarith)
  have h2 : 4 * (A * η ^ p) / s₀ ≤ 4 * A / s₀ * η ^ (p / 2) := by
    rw [show 4 * (A * η ^ p) / s₀ = 4 * A / s₀ * η ^ p by ring]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  rw [hsq] at h
  nlinarith

end

end MathlibExt.Analysis.Scattering.CutGaugeBounds3D

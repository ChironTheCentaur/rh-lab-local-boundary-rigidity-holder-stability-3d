/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HolderBoundaryStability3D
public import MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBallFinal3D

/-!
# Hölder stability of local boundary rigidity on a small hyperbolic ball (BR-STAB-3D, rung S5b)

Let `g₀ = e^{2μ} δ` be the hyperbolic metric (`HyperbolicBackground3D`) and `g` a smooth metric
with `g = g₀` off `closedBall 0 r`, `δ`-close to `g₀` in `C¹⁸` (the class of
`LocalBoundaryRigidityHypBallFinal3D`). If the boundary distances on `∂(ball 0 ρ)` agree up to `η`,
then `|Φ^* g - g₀| ≤ C η^{β/10}` for a diffeomorphism `Φ` that is the identity off a ball.

The gauge for `η > 0` (rung S3) is the one named input, `GaugeWithDefectHyp`: for every `ε > 0`, on
a `δ`-neighbourhood, a diffeomorphism `Φ` (identity off `ball 0 ρΩ`) whose pull-back is
`g₀ + f` with `f` supported in a fixed compact `K`, `C¹⁶`-small, at most `e^{2μ}/3`, with gauge
defect (`e₀` row of `f` in `C¹`) and boundary-distance defect on `∂(ball 0 ρΩ)` both at most
`C_g η^β`. Everything else is `HolderBoundaryStability3D.exists_holder_of_gauge_defect_hyp` (S5a).

At `η = 0` with `β > 0` the conclusion is `Φ^* g = g₀`. No novelty is claimed for the mathematics
(Stefanov–Uhlmann, Duke 2004 / JAMS 2005); this is a first formalization at most.

## Main results
* `GaugeWithDefectHyp`: the named input (rung S3).
* `sub_expConformalMetric_eq`, `local_boundary_stability_hyperbolic_ball_of_gauge`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.HolderBoundaryStabilityHyp3D

open Real Metric Set Filter
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.HyperbolicBackground3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D (heightCometric)
open MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D (perturbedMetric)

local notation "E3" => Ed 3

/-- **The gauge with a defect (named input, rung S3).** For every `ε > 0` there are `δ > 0` and
`C_g ≥ 0` such that every metric `g` of the `δ`-class of `LocalBoundaryRigidityHypBallFinal3D`
(`g = g₀` off `closedBall 0 r`, `G = g⁻¹` `δ`-close to `G₀` up to order 18) whose distances on
`∂(ball 0 ρ)` are within `η ≤ 1` of the `g₀`-distances has a diffeomorphism `Φ`, the identity off
`ball 0 ρΩ`, with `Φ^* g = g₀ + f`, where `f` is `C¹⁶`, symmetric, supported in `K`,
`|D¹⁶ f| ≤ ε`, `|f| ≤ e^{2μ}/3`, the `e₀` row of `f` is at most `C_g η^β` in `C¹`, and the
`(g₀ + f)`-distances on `∂(ball 0 ρΩ)` are within `C_g η^β` of the `g₀`-distances. -/
def GaugeWithDefectHyp (r ρ ρΩ : ℝ) (K : Set E3) (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ Cg : ℝ, 0 ≤ Cg ∧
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
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ ball (0 : E3) ρΩ, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∃ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ x, pullbackMetric Φ g x = perturbedMetric hypMu f x) ∧
          (∀ i j, ContDiff ℝ 16 (f i j)) ∧ (∀ i j x, f i j x = f j i x) ∧
          (∀ i j x, f i j x ≠ 0 → x ∈ K) ∧ (∀ i j x, ‖iteratedFDeriv ℝ 16 (f i j) x‖ ≤ ε) ∧
          (∀ i j x, |f i j x| ≤ Real.exp (2 * hypMu x) / 3) ∧
          (∀ j, ∀ m : ℕ, m ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ m (f 0 j) x‖ ≤ Cg * η ^ β) ∧
          ∀ p ∈ frontier (ball (0 : E3) ρΩ), ∀ p' ∈ frontier (ball (0 : E3) ρΩ),
            |riemDist (closure (ball (0 : E3) ρΩ)) (perturbedMetric hypMu f) p p' -
              riemDist (closure (ball (0 : E3) ρΩ)) (expConformalMetric hypMu) p p'| ≤ Cg * η ^ β

/-- The entries of `g₀ + f` minus `g₀` are those of `f`. -/
lemma sub_expConformalMetric_eq (f : Fin 3 → Fin 3 → E3 → ℝ) (x : E3) (i j : Fin 3) :
    perturbedMetric hypMu f x i j - expConformalMetric hypMu x i j = f i j x := by
  simp only [perturbedMetric, expConformalMetric, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **Hölder stability of local boundary rigidity on a small hyperbolic ball**, from the gauge
input `GaugeWithDefectHyp` (rung S3). `0 < ρΩ < ρ' < 1/2`, `ρ' ≤ R`, `K ⊆ ball 0 ρΩ` compact,
`0 < β`. There are `δ > 0` and `C ≥ 0` such that every metric `g` of the `δ`-class whose
distances on `∂(ball 0 ρ)` are within `η ≤ 1` of the `g₀`-distances has a diffeomorphism `Φ`,
the identity off `ball 0 ρΩ`, with `|(Φ^* g - g₀)ᵢⱼ| ≤ C η^{β/10}` everywhere. -/
theorem local_boundary_stability_hyperbolic_ball_of_gauge {r ρ ρΩ ρ' R β : ℝ} (hR : 0 < R)
    (hρΩ : 0 < ρΩ) (hρΩρ' : ρΩ < ρ') (hρ'2 : ρ' < 1 / 2) (hρ'R : ρ' ≤ R) {K : Set E3}
    (hKc : IsCompact K) (hKρ : K ⊆ ball (0 : E3) ρΩ) (hβ0 : 0 < β)
    (hgauge : GaugeWithDefectHyp r ρ ρΩ K β) :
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
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ ball (0 : E3) ρΩ, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∀ x i j, |pullbackMetric Φ g x i j - expConformalMetric hypMu x i j| ≤
          C * η ^ (β / 10) := by
  obtain ⟨ε, hε, C, hC, hS5a⟩ :=
    HolderBoundaryStability3D.exists_holder_of_gauge_defect_hyp hR hρΩ hρΩρ' hρ'2 hρ'R hKc hKρ
  obtain ⟨δ, hδ, Cg, hCg, hG⟩ := hgauge ε hε
  set a := 2 * Cg + Cg ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  refine ⟨δ, hδ, C * a ^ (1 / 10 : ℝ) + Cg, by positivity,
    fun G hGc gL g h1 h2 h3 h4 h5 h6 η hη hη1 hdist => ?_⟩
  obtain ⟨Φ, hΦid, hΦs, hΦs', f, hpull, hf, hsym, hfK, hf16, hsmall, hrow, hdistf⟩ :=
    hG G hGc gL g h1 h2 h3 h4 h5 h6 η hη hη1 hdist
  refine ⟨Φ, hΦid, hΦs, hΦs', fun x i j => ?_⟩
  set e := η ^ β with he
  have he0 : 0 ≤ e := Real.rpow_nonneg hη _
  have he1 : e ≤ 1 := Real.rpow_le_one hη hη1 hβ0.le
  have hmain := hS5a f hf hsym hfK hf16 hsmall (Cg * e) hrow (Cg * e) (by positivity) hdistf i j x
  rw [hpull, sub_expConformalMetric_eq]
  -- `Cg e + Cg e + (Cg e)² ≤ a e` and `e^{1/10} = η^{β/10}`, `e ≤ η^{β/10}`
  have hsum : Cg * e + Cg * e + (Cg * e) ^ 2 ≤ a * e := by
    rw [ha]; nlinarith [mul_nonneg (sq_nonneg Cg) he0, mul_le_mul_of_nonneg_left he1
      (mul_nonneg (sq_nonneg Cg) he0)]
  have he10 : e ^ (1 / 10 : ℝ) = η ^ (β / 10) := by
    rw [he, ← Real.rpow_mul hη]; ring_nf
  have hele : e ≤ η ^ (β / 10) :=
    Real.rpow_le_rpow_of_exponent_ge' hη hη1 (by positivity) (by linarith)
  have hpow : (Cg * e + Cg * e + (Cg * e) ^ 2) ^ (1 / 10 : ℝ) ≤
      a ^ (1 / 10 : ℝ) * η ^ (β / 10) := by
    rw [← he10, ← Real.mul_rpow ha0 he0]
    exact Real.rpow_le_rpow (by positivity) hsum (by norm_num)
  calc |f i j x| ≤ C * (Cg * e + Cg * e + (Cg * e) ^ 2) ^ (1 / 10 : ℝ) + Cg * e := hmain
    _ ≤ C * (a ^ (1 / 10 : ℝ) * η ^ (β / 10)) + Cg * η ^ (β / 10) := by
        gcongr
    _ = (C * a ^ (1 / 10 : ℝ) + Cg) * η ^ (β / 10) := by ring

end MathlibExt.Analysis.Scattering.HolderBoundaryStabilityHyp3D

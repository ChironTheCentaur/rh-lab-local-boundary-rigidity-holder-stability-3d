/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
import MathlibExt.Analysis.Scattering.GaugeWithDefect3D
import MathlibExt.Analysis.Scattering.HolderBoundaryStabilityHyp3D
import MathlibExt.Analysis.Scattering.BumpStabilityWitness3D
import MathlibExt.Analysis.Scattering.HolderBoundaryStabilityTilt3D
import MathlibExt.Analysis.Scattering.TiltStabilityWitness3D
import MathlibExt.Analysis.Scattering.GeneralBackgroundStability3D

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace LocalBoundaryRigidityHolderStability3DChallenge
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace

abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev AnisoMatR (d : ℕ) := Ed d → Matrix (Fin d) (Fin d) ℝ

structure IsCometric {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G
  symm : ∀ x u w, ⟪G x u, w⟫ = ⟪u, G x w⟫
  pos : ∀ x u, u ≠ 0 → 0 < ⟪u, G x u⟫

noncomputable def conformalCometric {d : ℕ} (μ : Ed d → ℝ) (x : Ed d) : Ed d →L[ℝ] Ed d :=
  Real.exp (-2 * μ x) • ContinuousLinearMap.id ℝ (Ed d)
noncomputable def heightCometric (m : ℝ → ℝ) : Ed 3 → Ed 3 →L[ℝ] Ed 3 :=
  conformalCometric (fun x : Ed 3 => m (x 0))
noncomputable def hypTau (t : ℝ) : ℝ := t * Real.smoothTransition (4 * t)
noncomputable def hypSigma (r : ℝ) : ℝ := -3 / 4 + hypTau (r + 3 / 4)
noncomputable def hypRate (r : ℝ) : ℝ := (1 + hypSigma r)⁻¹
noncomputable def hypProfile (s : ℝ) : ℝ := -∫ r in (0 : ℝ)..s, hypRate r
noncomputable def hypMu (x : Ed 3) : ℝ := hypProfile (x 0)
def tiltProfile (a : ℝ) (s : ℝ) : ℝ := a * s
def tilt (a : ℝ) (x : Ed 3) : ℝ := a * x 0
noncomputable def expConformalMetric {d : ℕ} (μ : Ed d → ℝ) : AnisoMatR d :=
  fun x => Real.exp (2 * μ x) • (1 : Matrix (Fin d) (Fin d) ℝ)
noncomputable def clmToMat {d : ℕ} (L : Ed d →L[ℝ] Ed d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (L (EuclideanSpace.single j 1)) i
noncomputable def riemSpeed {d : ℕ} (g : AnisoMatR d) (x v : Ed d) : ℝ :=
  Real.sqrt (dotProduct v.ofLp ((g x).mulVec v.ofLp))
noncomputable def riemCurveLen {d : ℕ} (g : AnisoMatR d) (γ : ℝ → Ed d) (a b : ℝ) : ℝ :=
  ∫ t in a..b, riemSpeed g (γ t) (deriv γ t)
noncomputable def pullbackMetric {d : ℕ} (Φ : Ed d → Ed d) (g : AnisoMatR d) : AnisoMatR d :=
  fun x => let J := clmToMat (fderiv ℝ Φ x); Jᵀ * g (Φ x) * J
def AdmissibleCurve {d : ℕ} (Ω : Set (Ed d)) (p q : Ed d) (γ : ℝ → Ed d) : Prop :=
  γ 0 = p ∧ γ 1 = q ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω) ∧ ContDiff ℝ 1 γ
noncomputable def riemDist {d : ℕ} (Ω : Set (Ed d)) (g : AnisoMatR d) (p q : Ed d) : ℝ :=
  sInf ((fun γ => riemCurveLen g γ 0 1) '' {γ | AdmissibleCurve Ω p q γ})

noncomputable def dμ (μ : Ed 3 → ℝ) (i : Fin 3) (x : Ed 3) : ℝ :=
  fderiv ℝ μ x (EuclideanSpace.single i 1)
noncomputable def dotμ (μ : Ed 3 → ℝ) (x ξ : Ed 3) : ℝ := ∑ i, ξ i * dμ μ i x
def nsq (ξ : Ed 3) : ℝ := ∑ i, ξ i ^ 2
noncomputable def d2μ (μ : Ed 3 → ℝ) (i j : Fin 3) (x : Ed 3) : ℝ :=
  fderiv ℝ (dμ μ j) x (EuclideanSpace.single i 1)
noncomputable def curvForm (μ : Ed 3 → ℝ) (x ξ : Ed 3) (Y : Fin 3 → ℝ) : ℝ :=
  -(Real.exp (-μ x)) ^ 2 *
    ((∑ i, Y i ^ 2) * ((∑ i, ∑ j, ξ i * ξ j * d2μ μ i j x) - dotμ μ x ξ ^ 2) +
      nsq ξ * ((∑ i, ∑ j, Y i * Y j * d2μ μ i j x) - (∑ i, Y i * dμ μ i x) ^ 2) +
      nsq ξ * (∑ i, Y i ^ 2) * (∑ i, dμ μ i x ^ 2))

theorem local_boundary_stability_hyperbolic_ball_3d {r ρ R : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (hρ4 : ρ ≤ 1 / 4) (hR : 3 / 8 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : Ed 3 → Ed 3 →L[ℝ] Ed 3) (_hG : IsCometric G) (gL : Ed 3 → Ed 3 →L[ℝ] Ed 3) (g : AnisoMatR 3),
      (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ (Ed 3)) →
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) → (∀ x, (g x).IsSymm) →
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) →
      (∀ z ∉ closedBall (0 : Ed 3) r, G z = heightCometric hypProfile z) →
      (∀ k : ℕ, k ≤ 18 → ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric hypProfile y) x‖ ≤ δ) →
      ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      (∀ p ∈ frontier (ball (0 : Ed 3) ρ), ∀ p' ∈ frontier (ball (0 : Ed 3) ρ),
        |riemDist (closure (ball (0 : Ed 3) ρ)) g p p' -
          riemDist (closure (ball (0 : Ed 3) ρ)) (expConformalMetric hypMu) p p'| ≤ η) →
      ∃ Φ : Ed 3 ≃ₜ Ed 3, (∀ x ∉ ball (0 : Ed 3) (ρ + 8 * ((3 / 8 - ρ) / 12)), Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : Ed 3 → Ed 3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : Ed 3 → Ed 3)) ∧
        ∀ x i j, |pullbackMetric Φ g x i j - expConformalMetric hypMu x i j| ≤
          C * η ^ ((1 / 8 : ℝ) / 10) := by
  obtain ⟨δ, hδ, C, hC, hmain⟩ :=
    MathlibExt.Analysis.Scattering.GaugeWithDefect3D.local_boundary_stability_hyperbolic_ball_final
      hr hrρ hρ4 hR
  exact ⟨δ, hδ, C, hC, fun G hG => hmain G ⟨hG.smooth, hG.symm, hG.pos⟩⟩

theorem local_boundary_stability_hyperbolic_ball_nonvacuous_3d {r ρ R : ℝ} (hr : 0 < r)
    (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) (hR : 3 / 8 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ η₀ : ℝ, 0 < η₀ →
      ∃ (G : Ed 3 → Ed 3 →L[ℝ] Ed 3) (_hG : IsCometric G) (gL : Ed 3 → Ed 3 →L[ℝ] Ed 3)
      (g : AnisoMatR 3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ (Ed 3)) ∧
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) ∧ (∀ x, (g x).IsSymm) ∧
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) ∧
      (∀ z ∉ closedBall (0 : Ed 3) r, G z = heightCometric hypProfile z) ∧
      (∀ k : ℕ, k ≤ 18 → ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric hypProfile y) x‖ ≤ δ) ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧ η ≤ 1 ∧
      (∀ p ∈ frontier (ball (0 : Ed 3) ρ), ∀ p' ∈ frontier (ball (0 : Ed 3) ρ),
        |riemDist (closure (ball (0 : Ed 3) ρ)) g p p' -
          riemDist (closure (ball (0 : Ed 3) ρ)) (expConformalMetric hypMu) p p'| ≤ η) ∧
      (∃ p ∈ frontier (ball (0 : Ed 3) ρ), ∃ p' ∈ frontier (ball (0 : Ed 3) ρ),
        riemDist (closure (ball (0 : Ed 3) ρ)) g p p' ≠
          riemDist (closure (ball (0 : Ed 3) ρ)) (expConformalMetric hypMu) p p') ∧
      ∃ Φ : Ed 3 ≃ₜ Ed 3, (∀ x ∉ ball (0 : Ed 3) (ρ + 8 * ((3 / 8 - ρ) / 12)), Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : Ed 3 → Ed 3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : Ed 3 → Ed 3)) ∧
        ∀ x i j, |pullbackMetric Φ g x i j - expConformalMetric hypMu x i j| ≤
          C * η ^ ((1 / 8 : ℝ) / 10) := by
  obtain ⟨δ, hδ, C, hC, hmain⟩ :=
    MathlibExt.Analysis.Scattering.BumpStabilityWitness3D.local_boundary_stability_hyperbolic_ball_final_nonvacuous
      hr hrρ hρ4 hR
  refine ⟨δ, hδ, C, hC, fun η₀ hη₀ => ?_⟩
  obtain ⟨G, hG, gL, g, hrest⟩ := hmain η₀ hη₀
  exact ⟨G, ⟨hG.smooth, hG.symm, hG.pos⟩, gL, g, hrest⟩

theorem local_boundary_stability_tilt_ball_3d {a r ρ : ℝ} (ha : 0 ≤ a) (ha18 : a ≤ 1 / 18)
    (hr : 0 < r) (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : Ed 3 → Ed 3 →L[ℝ] Ed 3) (_hG : IsCometric G) (gL : Ed 3 → Ed 3 →L[ℝ] Ed 3) (g : AnisoMatR 3),
      (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ (Ed 3)) →
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) → (∀ x, (g x).IsSymm) →
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) →
      (∀ z ∉ closedBall (0 : Ed 3) r, G z = heightCometric (tiltProfile a) z) →
      (∀ k : ℕ, k ≤ 18 → ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric (tiltProfile a) y) x‖ ≤ δ) →
      ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      (∀ p ∈ frontier (ball (0 : Ed 3) ρ), ∀ p' ∈ frontier (ball (0 : Ed 3) ρ),
        |riemDist (closure (ball (0 : Ed 3) ρ)) g p p' -
          riemDist (closure (ball (0 : Ed 3) ρ)) (expConformalMetric (tilt a)) p p'| ≤ η) →
      ∃ Φ : Ed 3 ≃ₜ Ed 3, (∀ x ∉ ball (0 : Ed 3) (ρ + 8 * ((3 / 8 - ρ) / 12)), Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : Ed 3 → Ed 3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : Ed 3 → Ed 3)) ∧
        ∀ x i j, |pullbackMetric Φ g x i j - expConformalMetric (tilt a) x i j| ≤
          C * η ^ ((1 / 8 : ℝ) / 10) := by
  obtain ⟨δ, hδ, C, hC, hmain⟩ :=
    MathlibExt.Analysis.Scattering.HolderBoundaryStabilityTilt3D.local_boundary_stability_tilt_ball_final
      ha ha18 hr hrρ hρ4
  exact ⟨δ, hδ, C, hC, fun G hG => hmain G ⟨hG.smooth, hG.symm, hG.pos⟩⟩

theorem local_boundary_stability_tilt_ball_nonvacuous_3d {a r ρ : ℝ} (ha : 0 ≤ a) (ha18 : a ≤ 1 / 18)
    (hr : 0 < r) (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ η₀ : ℝ, 0 < η₀ →
      ∃ (G : Ed 3 → Ed 3 →L[ℝ] Ed 3) (_hG : IsCometric G) (gL : Ed 3 → Ed 3 →L[ℝ] Ed 3)
      (g : AnisoMatR 3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ (Ed 3)) ∧
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) ∧ (∀ x, (g x).IsSymm) ∧
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) ∧
      (∀ z ∉ closedBall (0 : Ed 3) r, G z = heightCometric (tiltProfile a) z) ∧
      (∀ k : ℕ, k ≤ 18 → ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric (tiltProfile a) y) x‖ ≤ δ) ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧ η ≤ 1 ∧
      (∀ p ∈ frontier (ball (0 : Ed 3) ρ), ∀ p' ∈ frontier (ball (0 : Ed 3) ρ),
        |riemDist (closure (ball (0 : Ed 3) ρ)) g p p' -
          riemDist (closure (ball (0 : Ed 3) ρ)) (expConformalMetric (tilt a)) p p'| ≤ η) ∧
      (∃ p ∈ frontier (ball (0 : Ed 3) ρ), ∃ p' ∈ frontier (ball (0 : Ed 3) ρ),
        riemDist (closure (ball (0 : Ed 3) ρ)) g p p' ≠
          riemDist (closure (ball (0 : Ed 3) ρ)) (expConformalMetric (tilt a)) p p') ∧
      ∃ Φ : Ed 3 ≃ₜ Ed 3, (∀ x ∉ ball (0 : Ed 3) (ρ + 8 * ((3 / 8 - ρ) / 12)), Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : Ed 3 → Ed 3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : Ed 3 → Ed 3)) ∧
        ∀ x i j, |pullbackMetric Φ g x i j - expConformalMetric (tilt a) x i j| ≤
          C * η ^ ((1 / 8 : ℝ) / 10) := by
  obtain ⟨δ, hδ, C, hC, hmain⟩ :=
    MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.local_boundary_stability_tilt_ball_final_nonvacuous
      ha ha18 hr hrρ hρ4
  refine ⟨δ, hδ, C, hC, fun η₀ hη₀ => ?_⟩
  obtain ⟨G, hG, gL, g, hrest⟩ := hmain η₀ hη₀
  exact ⟨G, ⟨hG.smooth, hG.symm, hG.pos⟩, gL, g, hrest⟩

theorem tilt_not_constant_curvature_3d {a : ℝ} (ha : a ≠ 0) (x : Ed 3) :
    ¬ ∃ κ : ℝ, ∀ (ξ : Ed 3) (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 →
      curvForm (tilt a) x ξ Y = κ * ((∑ i, ξ i ^ 2) * ∑ i, Y i ^ 2) :=
  MathlibExt.Analysis.Scattering.GeneralBackgroundStability3D.not_constantCurvature_tilt ha x

end LocalBoundaryRigidityHolderStability3DChallenge
end

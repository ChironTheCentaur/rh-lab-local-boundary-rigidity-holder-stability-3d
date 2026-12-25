/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LensStabilityJoin3D
public import MathlibExt.Analysis.Scattering.MetricFieldDifferenceBg

/-!
# The Grönwall join for the metric geodesic flow, uniform near a background (BR-STAB-3D, S3a-4)

`LensStabilityJoin3D.norm_sub_le_of_lens_join` is stated for trajectories of a field with explicit
Lipschitz and size bounds. Here it is applied to the geodesic flow `metricFlow` of a cometric `G`
close to a background `G₀`: the field layer `MetricFieldDifferenceBg.exists_fieldDiffBg` bounds
the cut-off field of `G` and its derivative by one constant `B` for every `G` that is `δ₀`-close
to `G₀` in `C²`, so the join constant does not depend on `G`.

* `exists_metricFlow_join`: there are `B, δ₀ > 0` such that for every cometric `G` with
  `‖D^j (G - G₀)‖ ≤ δ ≤ δ₀` (`j ≤ 2`), every pair of data `q, q₁` with `‖q - q₁‖ ≤ ε₁`, times
  `T, T₁ ≥ 0` with `|T₁ - T| ≤ η` and every `z` with `‖φ^G_{T₁} q₁ - z‖ ≤ ε₂`,
  `‖φ^G_T q - z‖ ≤ ε₁ e^{B T} + B η + ε₂`.

No novelty is claimed (Grönwall's inequality).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Set
open scoped NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricFieldDifference
open MathlibExt.Analysis.Scattering.MetricFieldDifferenceBg

variable {d : ℕ}

/-- **Uniform Grönwall join for the geodesic flow.** The constant `B` bounds the cut-off field
of every cometric `C²`-close to `G₀` and its derivative, so it is the same for all of them. -/
theorem exists_metricFlow_join {G₀ : Ed d → Ed d →L[ℝ] Ed d} (hG₀ : IsCometric G₀) {R : ℝ}
    (hR : 0 < R) :
    ∃ B δ₀ : ℝ, 0 ≤ B ∧ 0 < δ₀ ∧ ∀ G : Ed d → Ed d →L[ℝ] Ed d, ∀ hG : IsCometric G,
      ∀ δ : ℝ, δ ≤ δ₀ →
      (∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j (fun y => G y - G₀ y) x‖ ≤ δ) →
      ∀ (q q₁ z : Phase d) (T T₁ ε₁ ε₂ η : ℝ), 0 ≤ T → 0 ≤ T₁ → ‖q - q₁‖ ≤ ε₁ →
      |T₁ - T| ≤ η → ‖metricFlow hG hR T₁ q₁ - z‖ ≤ ε₂ →
      ‖metricFlow hG hR T q - z‖ ≤ ε₁ * Real.exp (B * T) + B * η + ε₂ := by
  obtain ⟨C, B, δ₀, -, hB, hδ₀, hfield⟩ := exists_fieldDiffBg hG₀ hR 1
  refine ⟨B, δ₀, hB, hδ₀, fun G hG δ hδ hclose q q₁ z T T₁ ε₁ ε₂ η hT hT₁ h0 hη hz => ?_⟩
  have hbd := (hfield G hG δ hδ (fun j hj x => hclose j (by omega) x)).2
  set W := cutField G hR
  have hdiff : Differentiable ℝ W := (contDiff_cutField hG hR).differentiable (by simp)
  have hsize : ∀ y, ‖W y‖ ≤ B := fun y => by
    simpa [norm_iteratedFDeriv_zero] using hbd 0 (by omega) y
  have hlip : LipschitzWith ⟨B, hB⟩ W := lipschitzWith_of_nnNorm_fderiv_le hdiff fun y => by
    have h1 := hbd 1 le_rfl y
    rw [norm_iteratedFDeriv_one] at h1
    exact h1
  have hder : ∀ (p : Phase d) (t : ℝ),
      HasDerivAt (fun s => metricFlow hG hR s p) (W (metricFlow hG hR t p)) t :=
    fun p t => hamFlow_hasDerivAt _ hR _ p t
  have := norm_sub_le_of_lens_join (W := W) (S := univ) (K := ⟨B, hB⟩) (M := B)
    (T' := max T T₁) (γ := fun s => metricFlow hG hR s q)
    (γ₁ := fun s => metricFlow hG hR s q₁) (z := z)
    hlip.lipschitzOnWith (fun y _ => hsize y) hT (le_max_left _ _) hT₁ (le_max_right _ _)
    (fun t _ => hder q t) (fun t _ => hder q₁ t) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (by simpa [metricFlow_zero] using h0) hη hz
  exact this

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

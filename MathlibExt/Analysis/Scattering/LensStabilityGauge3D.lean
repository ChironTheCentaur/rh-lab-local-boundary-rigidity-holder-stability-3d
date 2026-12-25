/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LensStabilityChord3D
public import MathlibExt.Analysis.Scattering.VerticalLensBall3D

/-!
# The semigeodesic gauge moves points above the exit by `O(√η)` (BR-STAB-3D, S3a-4b)

With equal boundary distances the gauge `ψ` of `SemigeodesicGauge3D` is the identity off the
perturbation (`VerticalLensBall3D.gaugeMap_eq_self_ball`). With `η`-close distances the vertical
`g`-geodesic leaves the ball `O(√η)`-close to the `g₀`-line (`LensStabilityChord3D`), and above
the exit it follows the background field, so `ψ` moves the points above the exit by `O(√η)`.

* `norm_metricFlow_sub_le_of_join`: the join constant `B` of `exists_metricFlow_join` is also a
  Grönwall constant, `‖φ_s p - φ_s p₀‖ ≤ ‖p - p₀‖ e^{B s}`.
* `norm_gaugeMap_sub_le_of_chord`: for a vertical line that is a `g`-geodesic below the entry
  height `-h` and above the exit height `h`, a chord error `E` across the ball gives
  `‖ψ(x) - x‖ ≤ E e^{B (τ(x₀) - τ(h))}` for `h ≤ x₀`.

No novelty is claimed: this is the lens step of the Stefanov–Uhlmann stability argument.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SemigeodesicGauge3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D

local notation "E3" => Ed 3
local notation "P3" => Phase 3

/-- **The join constant is a Grönwall constant.** -/
theorem norm_metricFlow_sub_le_of_join {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    {R : ℝ} (hR : 0 < R) {B : ℝ}
    (hjoin : ∀ (q q₁ z : Phase d) (T T₁ ε₁ ε₂ η : ℝ), 0 ≤ T → 0 ≤ T₁ → ‖q - q₁‖ ≤ ε₁ →
      |T₁ - T| ≤ η → ‖metricFlow hG hR T₁ q₁ - z‖ ≤ ε₂ →
      ‖metricFlow hG hR T q - z‖ ≤ ε₁ * Real.exp (B * T) + B * η + ε₂)
    (p p₀ : Phase d) {s : ℝ} (hs : 0 ≤ s) :
    ‖metricFlow hG hR s p - metricFlow hG hR s p₀‖ ≤ ‖p - p₀‖ * Real.exp (B * s) := by
  have := hjoin p p₀ (metricFlow hG hR s p₀) s s ‖p - p₀‖ 0 0 hs hs le_rfl (by simp)
    (by simp)
  simpa using this

variable {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **The gauge above the exit from the chord error.** Let the vertical line through `x` (start
height `c`) be a `g`-geodesic near heights `[c, -h]` and `[h, b]` (`g = g₀` there), stay in
`closedBall 0 R`, and let the `g`-geodesic with the `g₀`-datum at height `-h` arrive within `E`
of the `g₀`-datum at height `h` after the `g₀`-time `τ(h) - τ(-h)`. If `B` is a Grönwall constant
for the `g`-flow, then `‖ψ(x) - x‖ ≤ E e^{B (τ(x₀) - τ(h))}` for `h ≤ x₀ ≤ b`. -/
theorem norm_gaugeMap_sub_le_of_chord {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m) {c h b : ℝ}
    {x : E3} (hch : c ≤ -h) (hh : 0 ≤ h) (hhx : h ≤ x 0) (hxb : x 0 ≤ b)
    (hloc₁ : ∀ s ∈ Icc c (-h), G =ᶠ[𝓝 (linePoint c x s)] heightCometric m)
    (hloc₃ : ∀ s ∈ Icc h b, G =ᶠ[𝓝 (linePoint c x s)] heightCometric m)
    (hball : ∀ s ∈ Icc c b, ‖linePoint c x s‖ ≤ R) {B E : ℝ}
    (hlip : ∀ (p p₀ : P3) (s : ℝ), 0 ≤ s →
      ‖metricFlow hG hR s p - metricFlow hG hR s p₀‖ ≤ ‖p - p₀‖ * Real.exp (B * s))
    (hchord : ‖metricFlow hG hR (gaugeTime m c h - gaugeTime m c (-h)) (lineDatum m c x (-h)) -
      lineDatum m c x h‖ ≤ E) :
    ‖gaugeMap hG hR m c x - x‖ ≤ E * Real.exp (B * (gaugeTime m c (x 0) - gaugeTime m c h)) := by
  have hmono := (gaugeTime_strictMono hm.continuous c).monotone
  have hτc := gaugeTime_self m c
  -- piece 1: from the foot to the entry height
  have hP1 := metricFlow_lineDatum hG hR hm hch hloc₁
    (fun s hs => hball s ⟨hs.1, hs.2.trans (by linarith)⟩)
  rw [hτc, sub_zero, lineDatum_start] at hP1
  -- piece 3: from the exit height to `x₀`
  have hP3 := metricFlow_lineDatum hG hR hm hhx (fun s hs => hloc₃ s ⟨hs.1, hs.2.trans hxb⟩)
    (fun s hs => hball s ⟨by linarith [hs.1], hs.2.trans hxb⟩)
  set T := gaugeTime m c h - gaugeTime m c (-h)
  set s₃ := gaugeTime m c (x 0) - gaugeTime m c h
  have hs₃ : 0 ≤ s₃ := sub_nonneg.2 (hmono hhx)
  have hsum : gaugeTime m c (x 0) = s₃ + (T + gaugeTime m c (-h)) := by ring
  have hflow : metricFlow hG hR (gaugeTime m c (x 0)) (gaugeDatum m c x) =
      metricFlow hG hR s₃ (metricFlow hG hR T (lineDatum m c x (-h))) := by
    rw [hsum, metricFlow_add, metricFlow_add, hP1]
  have key := hlip (metricFlow hG hR T (lineDatum m c x (-h))) (lineDatum m c x h) s₃ hs₃
  calc ‖gaugeMap hG hR m c x - x‖
      = ‖(metricFlow hG hR s₃ (metricFlow hG hR T (lineDatum m c x (-h))) -
          metricFlow hG hR s₃ (lineDatum m c x h)).1‖ := by
        rw [Prod.fst_sub, hP3, gaugeMap, hflow]
        simp only [lineDatum, linePoint_self]
    _ ≤ ‖metricFlow hG hR s₃ (metricFlow hG hR T (lineDatum m c x (-h))) -
          metricFlow hG hR s₃ (lineDatum m c x h)‖ := norm_fst_le _
    _ ≤ ‖metricFlow hG hR T (lineDatum m c x (-h)) - lineDatum m c x h‖ * Real.exp (B * s₃) :=
        key
    _ ≤ E * Real.exp (B * s₃) := by gcongr

end MathlibExt.Analysis.Scattering.SemigeodesicGauge3D

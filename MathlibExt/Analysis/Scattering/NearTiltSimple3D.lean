/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearHypNoConjugate3D
public import MathlibExt.Analysis.Scattering.VerticalLensBall3D
public import MathlibExt.Analysis.Scattering.TiltRayUpper3D

/-!
# Metrics near the tilted background `e^{2a x₀} δ`: simplicity, no conjugate points, lens gauge
(BR-LOCAL-STAB-3D, rung G3a)

Background: `G₀ = conformalCometric (tilt a)` (`= heightCometric (tiltProfile a)`, definitionally),
the cometric of `g₀ = e^{2a x₀} δ`, `0 ≤ a`, `a (R + 1) ≤ 1/6`. Its sectional curvature is `≤ 0`
but **not** strictly negative (it vanishes on the plane `(∂₀, ∂₁)`,
`GeneralBackgroundStability3D.curvForm_tilt_e0_e1`), and not constant.

This file redoes, for `g₀`, the hyperbolic-specific steps of the gauge-with-defect line
(`NearHypSimple3D`, `NearHypNoConjugate3D`, `VerticalLensBall3D`):

* `isMetricTouchFree_tilt_ball`, `isMetricTouchFree_near_tilt`, `isMetricPolarConvexOn_near_tilt`:
  spheres `‖x‖ = r ≤ R` are touch-free (strictly convex, `1 + a x₀ > 0`), exactly also for any `G`
  equal to `G₀` near the sphere.
* `unit_bounds_near_tilt`, `isMetricNonTrappingOn_near_tilt`: `C¹`-close `G` (`δ ≤ 1/16`) has
  `|ξ| ≤ 3` and rate `≥ 1/3` on `‖z‖ < 1/2`, so leaves `ball 0 ρ'` by time `10`.
* `metricJacobi_tilt_lower`: `t ‖c‖ ≤ 4 ‖J_x(t)‖` for the `G₀` Jacobi field. Only `K ≤ 0` is used
  (`curvForm_nonneg_of_hessian_zero`: `μ = a x₀` is affine), so the zero curvature on `(∂₀, ∂₁)`
  costs nothing: the lower bound `|J(t)| ≥ t |D_t J(0)|` needs `K ≤ 0`, not `K < 0`.
* `eq_zero_of_metricJacobi_near_tilt`, `metricNoConjugatePointsOn_near_tilt`, `noConjugateNearTilt`:
  there is `δ > 0` such that every `G` with `‖D^k(G - G₀)‖ ≤ δ` (`k ≤ 2`) has no conjugate points
  on `ball 0 ρ'`, `ρ' < 1/2`, `ρ' < R` (Gronwall comparison with `G₀` over time `≤ 10`, the route of
  `NearHypNoConjugate3D`, whose generic lemmas are reused).
* `simpleBallHyps_of_noConjugatePoints_tilt`, `simpleBallHyps_near_tilt`, `simpleBallHyps_tilt`:
  the simplicity bundle `SimpleBallHyps` for `G` near `G₀` (no named hypothesis left) and for `G₀`.
* `isMetricSimpleOn_tilt_ball`, `isMetricBallConvex_tilt_of_eqOn`, `gaugeMap_eq_self_tilt_ball`:
  the vertical lens step (`VerticalLensBall3D`) with `m = tiltProfile a`.

No novelty is claimed for the mathematics (small perturbations of a simple metric are simple;
Stefanov-Uhlmann, JAMS 2005). This is a first formalization of these steps for `e^{2a x₀} δ`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.NearTiltSimple3D

open Real Metric Set Filter Function
open scoped _root_.Topology RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D
open MathlibExt.Analysis.Scattering.NearHypSimple3D
open MathlibExt.Analysis.Scattering.NearHypNoConjugate3D

local notation "E3" => Ed 3

/-- The height profile of the tilt: `e^{2a x₀} δ = e^{2 m(x₀)} δ` with `m s = a s`. -/
def tiltProfile (a : ℝ) (s : ℝ) : ℝ := a * s

lemma contDiff_tiltProfile (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (tiltProfile a) :=
  contDiff_const.mul contDiff_id

/-- The height cometric of `tiltProfile a` is the conformal cometric of `tilt a`. -/
lemma heightCometric_tiltProfile (a : ℝ) :
    SemigeodesicGauge3D.heightCometric (tiltProfile a) = conformalCometric (tilt a) := rfl

lemma tilt_cometric_eq (a : ℝ) (x : E3) :
    conformalCometric (tilt a) x = Real.exp (-2 * (a * x 0)) • ContinuousLinearMap.id ℝ E3 := rfl

lemma fderiv_fderiv_tilt (a : ℝ) (x : E3) : fderiv ℝ (fderiv ℝ (tilt a)) x = 0 := by
  have : fderiv ℝ (tilt a) = fun _ => fderiv ℝ (tilt a) 0 := by
    funext y; ext v
    rw [fderiv_tilt, fderiv_tilt]
  rw [this]; simp

/-- `e^{2a x₀} δ` has `K ≤ 0` in the no-conjugate-point convention (`curvForm ≥ 0`), for all
`X, Y` (it is affine). Equality holds on `(∂₀, ∂₁)`. -/
theorem curvForm_tilt_nonneg (a : ℝ) (x X Y : E3) :
    0 ≤ ConformalNoConjugateSmall3D.curvForm (tilt a) x X Y :=
  ConformalNoConjugateSmall3D.curvForm_nonneg_of_hessian_zero (fderiv_fderiv_tilt a x) X Y

lemma abs_tilt_le {a : ℝ} (ha : 0 ≤ a) (x : E3) : |a * x 0| ≤ a * ‖x‖ := by
  rw [abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (abs_apply_le_norm x) ha

/-- `e^{-2a z₀} ≥ 1/4` and `≤ 4` for `a ‖z‖ ≤ 1/6`. -/
lemma exp_tilt_bounds {a : ℝ} (ha : 0 ≤ a) {z : E3} (hz : a * ‖z‖ ≤ 1 / 6) :
    1 / 4 ≤ Real.exp (-2 * (a * z 0)) ∧ Real.exp (-2 * (a * z 0)) ≤ 4 ∧
      1 / 4 ≤ Real.exp (2 * (a * z 0)) ∧ Real.exp (2 * (a * z 0)) ≤ 4 := by
  have h := abs_le.1 ((abs_tilt_le ha z).trans hz)
  have hu : ∀ y : ℝ, |y| ≤ 1 / 3 → 1 / 4 ≤ Real.exp y ∧ Real.exp y ≤ 4 := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := abs_le.1 hy
    refine ⟨?_, ?_⟩
    · have := Real.add_one_le_exp y; linarith
    · have h1 : Real.exp y ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
      have := Real.exp_one_lt_d9; linarith
  have h1 := hu (-2 * (a * z 0)) (by rw [abs_le]; constructor <;> linarith)
  have h2 := hu (2 * (a * z 0)) (by rw [abs_le]; constructor <;> linarith)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-! ## Convexity and non-trapping -/

section Simple

variable {R : ℝ} (hR : 0 < R) {a : ℝ} (ha : 0 ≤ a) (haR : a * (R + 1) ≤ 1 / 6)

local notation "G₀" => conformalCometric (tilt a)
local notation "hG₀" => isCometric_conformal (contDiff_tilt a)

include ha haR in
lemma tilt_rad_pos {z : E3} (hz : ‖z‖ ≤ R) : 0 < 1 + fderiv ℝ (tilt a) z z := by
  rw [fderiv_tilt]
  have h := abs_le.1 (abs_tilt_le ha z)
  have : a * ‖z‖ ≤ a * R := mul_le_mul_of_nonneg_left hz ha
  nlinarith

include ha haR in
/-- **Spheres of radius `r ≤ R` are touch-free for `g₀`.** -/
theorem isMetricTouchFree_tilt_ball {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    IsMetricTouchFree hG₀ hR (ball (0 : E3) r) :=
  isMetricTouchFree_conformal_ball (contDiff_tilt a) hR hr hrR
    (isStrictlyConvexBoundary_ball R r fun x hx => by
      have hx' : ‖x‖ = r := by
        have := norm_nonneg x
        nlinarith [sq_nonneg (‖x‖ - r), sq_nonneg (‖x‖ + r)]
      linarith [tilt_rad_pos ha haR (z := x) (by rw [hx']; exact hrR.le)])

include ha haR in
/-- **Exact convexity of spheres for `G`** equal to `G₀` off a closed `K ⊆ ball 0 r`. -/
theorem isMetricTouchFree_near_tilt {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {K : Set E3}
    (hK : IsClosed K) {r : ℝ} (hr : 0 < r) (hrR : r < R) (hKr : K ⊆ ball 0 r)
    (hGK : ∀ z ∉ K, G z = G₀ z) : IsMetricTouchFree hG hR (ball (0 : E3) r) :=
  isMetricTouchFree_of_eqOn hG hR hG₀ hK.isOpen_compl
    (fun z hz hzK => by
      rw [frontier_ball 0 hr.ne', mem_sphere_zero_iff_norm] at hz
      have := mem_ball_zero_iff.1 (hKr hzK)
      linarith)
    (fun z hz => hGK z hz) (isMetricTouchFree_tilt_ball hR ha haR hr hrR)

include ha haR in
/-- **Geodesic convexity of `ball 0 r` for `G`** (`G = G₀` off a closed `K ⊆ ball 0 r`). -/
theorem isMetricPolarConvexOn_near_tilt {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G)
    {K : Set E3} (hK : IsClosed K) {r : ℝ} (hr : 0 < r) (hrR : r < R) (hKr : K ⊆ ball 0 r)
    (hGK : ∀ z ∉ K, G z = G₀ z) : IsMetricPolarConvexOn hG hR (ball (0 : E3) r) :=
  isMetricPolarConvexOn_of_touchFree hG hR isOpen_ball
    (isMetricTouchFree_near_tilt hR ha haR hG hK hr hrR hKr hGK)

omit haR in
include ha in
/-- **Pointwise bounds on the unit shell near `G₀`.** For `a ≤ 1/6`, `‖z‖ < 1/2`,
`‖G z - G₀ z‖ ≤ δ`, `‖D(G - G₀)(z)‖ ≤ δ`, `δ ≤ 1/16` and `⟨ξ, G z ξ⟩ = 1`: `|ξ| ≤ 3` and the rate
`1 - ⟨∂ₓH_G(z, ξ), z⟩` is at least `1/3`. -/
theorem unit_bounds_near_tilt (ha6 : a ≤ 1 / 6) {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G)
    {δ : ℝ} (hδ : δ ≤ 1 / 16) {z : E3} (hz : ‖z‖ < 1 / 2) (h0 : ‖G z - G₀ z‖ ≤ δ)
    (h1 : ‖fderiv ℝ (fun y => G y - G₀ y) z‖ ≤ δ) {ξ : E3} (hξ : ⟪ξ, G z ξ⟫ = 1) :
    ‖ξ‖ ≤ 3 ∧ 1 / 3 ≤ 1 - ⟪posGrad (metricHam G) (z, ξ), z⟫ := by
  have haz : a * ‖z‖ ≤ 1 / 12 := by
    have := mul_le_mul_of_nonneg_left hz.le ha; nlinarith
  obtain ⟨he1, -, -, -⟩ := exp_tilt_bounds ha (z := z) (by linarith)
  have hza := abs_le.1 ((abs_tilt_le ha z).trans haz)
  set A := ⟪ξ, G₀ z ξ⟫ with hAdef
  have hA : A = Real.exp (-2 * (a * z 0)) * ‖ξ‖ ^ 2 := by
    rw [hAdef, tilt_cometric_eq]
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  set D := ⟪ξ, (G z - G₀ z) ξ⟫ with hDdef
  have hAD : 1 = A + D := by
    rw [← hξ, hAdef, hDdef, sub_apply, inner_sub_right]; ring
  have hD : |D| ≤ δ * ‖ξ‖ ^ 2 := by
    calc |D| ≤ ‖ξ‖ * ‖(G z - G₀ z) ξ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖G z - G₀ z‖ * ‖ξ‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖ξ‖ * (δ * ‖ξ‖) := by gcongr
      _ = δ * ‖ξ‖ ^ 2 := by ring
  have hξ2 : ‖ξ‖ ^ 2 ≤ 16 / 3 := by
    have := neg_abs_le D
    have : (1 / 4 : ℝ) * ‖ξ‖ ^ 2 ≤ A := by rw [hA]; gcongr
    nlinarith [sq_nonneg ‖ξ‖]
  have hξ3 : ‖ξ‖ ≤ 3 := by nlinarith [norm_nonneg ξ]
  refine ⟨hξ3, ?_⟩
  have hP0 : ⟪posGrad (metricHam G₀) (z, ξ), z⟫ = -(A * (a * z 0)) := by
    rw [posGrad_conformal (contDiff_tilt a), real_inner_smul_left, inner_gradient, fderiv_tilt,
      hA]
    simp only [tilt]; ring
  have hA43 : A ≤ 4 / 3 := by
    have : -D ≤ δ * ‖ξ‖ ^ 2 := by linarith [neg_abs_le D]
    nlinarith
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hP0b : -(A * (a * z 0)) ≤ 1 / 9 := by nlinarith
  have hP1 : |1 / 2 * ⟪ξ, fderiv ℝ (fun y => G y - G₀ y) z z ξ⟫| ≤ 1 / 12 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : |⟪ξ, fderiv ℝ (fun y => G y - G₀ y) z z ξ⟫| ≤ δ * ‖z‖ * ‖ξ‖ ^ 2 := by
      calc _ ≤ ‖ξ‖ * ‖fderiv ℝ (fun y => G y - G₀ y) z z ξ‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖ξ‖ * (‖fderiv ℝ (fun y => G y - G₀ y) z z‖ * ‖ξ‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖ξ‖ * ((‖fderiv ℝ (fun y => G y - G₀ y) z‖ * ‖z‖) * ‖ξ‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖ξ‖ * ((δ * ‖z‖) * ‖ξ‖) := by gcongr
        _ = δ * ‖z‖ * ‖ξ‖ ^ 2 := by ring
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h0
    have hb : δ * ‖z‖ * ‖ξ‖ ^ 2 ≤ 1 / 16 * (1 / 2) * (16 / 3) := by
      gcongr
    linarith
  have hsplit := inner_posGrad_eq_add hG hG₀ (z, ξ) z
  have := le_abs_self (1 / 2 * ⟪ξ, fderiv ℝ (fun y => G y - G₀ y) z z ξ⟫)
  simp only at hsplit
  linarith

omit haR in
include ha in
/-- **Non-trapping near `G₀`.** If `‖G - G₀‖ ≤ δ` and `‖D(G - G₀)‖ ≤ δ` on `ball 0 ρ'`,
`δ ≤ 1/16`, `a ≤ 1/6`, `ρ' < 1/2`, `ρ' ≤ R`, every unit `G`-geodesic from the ball leaves it by
time `10`. -/
theorem isMetricNonTrappingOn_near_tilt (ha6 : a ≤ 1 / 6) {G : E3 → E3 →L[ℝ] E3}
    (hG : IsCometric G) {δ : ℝ} (hδ : δ ≤ 1 / 16) {ρ' : ℝ} (hρ'2 : ρ' < 1 / 2) (hρ'R : ρ' ≤ R)
    (h0 : ∀ z ∈ ball (0 : E3) ρ', ‖G z - G₀ z‖ ≤ δ)
    (h1 : ∀ z ∈ ball (0 : E3) ρ', ‖fderiv ℝ (fun y => G y - G₀ y) z‖ ≤ δ) :
    IsMetricNonTrappingOn hG hR (ball (0 : E3) ρ') 10 := by
  intro p hp θ hθ
  by_contra hno
  push Not at hno
  have hsmall : ∀ z ∈ ball (0 : E3) ρ', ‖z‖ < 1 / 2 := fun z hz => by
    have := mem_ball_zero_iff.1 hz; linarith
  have h := time_le_of_rate hG hR (S := ball (0 : E3) ρ') (M := ρ') (B := 3) (c := 1 / 3)
    (fun z hz => (mem_ball_zero_iff.1 hz).le) hρ'R
    (fun z hz ξ hξ => (unit_bounds_near_tilt ha ha6 hG hδ (hsmall z hz) (h0 z hz) (h1 z hz) hξ).1)
    (fun z hz ξ hξ => (unit_bounds_near_tilt ha ha6 hG hδ (hsmall z hz) (h0 z hz) (h1 z hz) hξ).2)
    hθ (T := 10) (by norm_num) (fun t ht => by
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, metricFlow_zero]; exact hp
      · exact hno t ⟨h, ht.2⟩)
  linarith

include hR ha haR in
lemma a_le_sixth : a ≤ 1 / 6 := by nlinarith

include ha haR in
/-- **The bundle from no conjugate points**, tilt background. -/
theorem simpleBallHyps_of_noConjugatePoints_tilt {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G)
    {δ r ρ' : ℝ} (hr : 0 < r) (hrρ' : r < ρ') (hρ'2 : ρ' < 1 / 2) (hρ'R : ρ' < R)
    (hδ : δ ≤ 1 / 16) (hGK : ∀ z ∉ closedBall (0 : E3) r, G z = G₀ z)
    (h0 : ∀ z ∈ ball (0 : E3) ρ', ‖G z - G₀ z‖ ≤ δ)
    (h1 : ∀ z ∈ ball (0 : E3) ρ', ‖fderiv ℝ (fun y => G y - G₀ y) z‖ ≤ δ)
    (hconj : MetricNoConjugatePointsOn hG hR (ball (0 : E3) ρ')) :
    SimpleBallHyps hG hR r ρ' := by
  have htf : ∀ s, r < s → s ≤ ρ' → IsMetricTouchFree hG hR (ball (0 : E3) s) :=
    fun s hs hsρ => isMetricTouchFree_near_tilt hR ha haR hG isClosed_closedBall (hr.trans hs)
      (hsρ.trans_lt hρ'R) (closedBall_subset_ball hs) hGK
  have hcv : ∀ s, r < s → s ≤ ρ' → IsMetricPolarConvexOn hG hR (ball (0 : E3) s) :=
    fun s hs hsρ => isMetricPolarConvexOn_of_touchFree hG hR isOpen_ball (htf s hs hsρ)
  have hNT := isMetricNonTrappingOn_near_tilt hR ha (a_le_sixth hR ha haR) hG hδ hρ'2 hρ'R.le h0 h1
  exact ⟨isMetricSimpleOn_of_noConjugatePoints_of_convex hG hR isOpen_ball
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hρ'R.le)) (convex_ball 0 ρ')
    ⟨0, mem_ball_self (hr.trans hrρ')⟩ hconj (hcv ρ' hrρ' le_rfl) hNT, hNT, htf, hcv⟩

end Simple

/-! ## No conjugate points near `G₀` -/

section NoConj

variable {R : ℝ} (hR : 0 < R) {a : ℝ} (ha : 0 ≤ a)

local notation "G₀" => conformalCometric (tilt a)
local notation "hG₀" => isCometric_conformal (contDiff_tilt a)

include ha in
/-- **The `G₀` Jacobi field grows linearly** (`K ≤ 0` suffices). Along a `G₀`-unit trajectory
from `(p, θ)` in `ball 0 R ∩ ball 0 (1/2)` on `[0, N]`, `a ≤ 1/6`, the Jacobi field with data
`(0, c)` has `t ‖c‖ ≤ 4 ‖J_x(t)‖`. -/
theorem metricJacobi_tilt_lower (ha6 : a ≤ 1 / 6) {p θ c : E3}
    (hθ : metricHam G₀ (p, θ) = 1 / 2) {N : ℝ} (hN : 0 < N)
    (hlt : ∀ s ∈ Icc 0 N, ‖(metricFlow hG₀ hR s (p, θ)).1‖ < R)
    (hhalf : ∀ s ∈ Icc 0 N, ‖(metricFlow hG₀ hR s (p, θ)).1‖ < 1 / 2) :
    ∀ t ∈ Icc 0 N, t * ‖c‖ ≤ 4 * ‖(metricJacobi hG₀ hR p θ c t).1‖ := by
  intro t ht
  have h := metricJacobi_conformal_sq_lower (contDiff_tilt a) hR (c := c) hθ hN hlt
    (fun s _ X Y => curvForm_tilt_nonneg a _ X Y) t ht
  set x := (metricFlow hG₀ hR t (p, θ)).1
  set J := (metricJacobi hG₀ hR p θ c t).1
  have hsix : ∀ z : E3, ‖z‖ < 1 / 2 → a * ‖z‖ ≤ 1 / 6 := fun z hz => by
    have := mul_le_mul_of_nonneg_left hz.le ha; nlinarith
  have hp : ‖p‖ < 1 / 2 := by
    have := hhalf 0 ⟨le_rfl, hN.le⟩; rwa [metricFlow_zero] at this
  obtain ⟨hp1, -, -, -⟩ := exp_tilt_bounds ha (hsix p hp)
  obtain ⟨-, -, -, hx4⟩ := exp_tilt_bounds ha (hsix x (hhalf t ht))
  have hEp : Real.exp (-2 * tilt a p) = Real.exp (-2 * (a * p 0)) := rfl
  have hEx : Real.exp (2 * tilt a x) = Real.exp (2 * (a * x 0)) := rfl
  rw [hEp, hEx] at h
  have hc0 : 0 ≤ ‖c‖ ^ 2 * t ^ 2 := by positivity
  have hJ0 : 0 ≤ ‖J‖ ^ 2 := sq_nonneg _
  have h3 : (t * ‖c‖ / 4) ^ 2 ≤ ‖J‖ ^ 2 := by
    have e1 : 1 / 4 * (‖c‖ ^ 2 * t ^ 2) ≤ Real.exp (-2 * (a * p 0)) * ‖c‖ ^ 2 * t ^ 2 := by
      have := mul_le_mul_of_nonneg_right hp1 hc0; linarith
    have e2 : Real.exp (2 * (a * x 0)) * ‖J‖ ^ 2 ≤ 4 * ‖J‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hx4 hJ0
    nlinarith
  have := pow_le_pow_iff_left₀ (by have := ht.1; positivity) (norm_nonneg J) two_ne_zero |>.1 h3
  linarith

include hR ha in
/-- **D3 for the tilt, pointwise.** As `eq_zero_of_metricJacobi_near_hyp`, with `G₀` the tilted
background. -/
theorem eq_zero_of_metricJacobi_near_tilt (ha6 : a ≤ 1 / 6) {G : E3 → E3 →L[ℝ] E3}
    (hG : IsCometric G)
    {δ K₁ K₂ g ρ' : ℝ} {K₀ : ℝ≥0} (hK₀ : LipschitzWith K₀ (hamCutoffField (metricHam G₀) hR))
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hB1 : ∀ q : Phase 3, ‖q‖ ≤ R + 4 → ‖fderiv ℝ (hamField (metricHam G₀)) q‖ ≤ K₁)
    (hB2 : ∀ q q' : Phase 3, ‖q‖ ≤ R + 4 → ‖q'‖ ≤ R + 4 →
      ‖fderiv ℝ (hamField (metricHam G₀)) q - fderiv ℝ (hamField (metricHam G₀)) q'‖ ≤
        K₂ * ‖q - q'‖)
    (hδ : δ ≤ 1 / 36) (hg1 : g ≤ 1 / 2) (hgR : ρ' + g < R) (hg2 : ρ' + g < 1 / 2)
    (hgap : 174 * δ * Real.exp (10 * K₀) ≤ g)
    (hsmall : 8 * ((16 + K₂ * (174 * Real.exp (10 * K₀))) * δ) *
      Real.exp ((2 * K₁ + 1) * 10) ≤ 1)
    (h0 : ∀ x, ‖G x - G₀ x‖ ≤ δ) (h1 : ∀ x, ‖fderiv ℝ (fun y => G y - G₀ y) x‖ ≤ δ)
    (h2 : ∀ x a e w, ‖fderiv ℝ (fderiv ℝ (fun y => G y - G₀ y)) x a e w‖ ≤
      δ * ‖a‖ * ‖e‖ * ‖w‖)
    {p θ c : E3} (hθ : metricHam G (p, θ) = 1 / 2) {N : ℝ} (hN : 0 < N) (hN10 : N ≤ 10)
    (htraj : ∀ t ∈ Icc 0 N, ‖(metricFlow hG hR t (p, θ)).1‖ < ρ')
    (hJ : (metricJacobi hG hR p θ c N).1 = 0) : c = 0 := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (h0 0)
  have hK₀0 : (0 : ℝ) ≤ K₀ := K₀.2
  have he0 : 1 ≤ Real.exp (10 * K₀) := Real.one_le_exp (by positivity)
  have hg0 : 0 ≤ g := le_trans (by positivity) hgap
  set q : ℝ → Phase 3 := fun t => metricFlow hG hR t (p, θ)
  have hunit : ∀ t, ⟪(q t).2, G (q t).1 (q t).2⟫ = 1 := fun t => by
    rw [real_inner_comm]; exact metricFlow_unitSpeed hG hR hθ t
  have hx : ∀ t ∈ Icc 0 N, ‖(q t).1‖ < 1 / 2 := fun t ht => by
    have := htraj t ht; linarith
  have hξ3 : ∀ t ∈ Icc 0 N, ‖(q t).2‖ ≤ 3 := fun t ht =>
    (unit_bounds_near_tilt ha ha6 hG (by linarith) (hx t ht) (h0 _) (h1 _) (hunit t)).1
  have hquad : ∀ x ξ : E3, ‖ξ‖ ≤ 3 → |⟪ξ, (G x - G₀ x) ξ⟫| ≤ 9 * δ := by
    intro x ξ hξ
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h := (G x - G₀ x).le_opNorm ξ
    have hn := norm_nonneg ξ
    calc ‖ξ‖ * ‖(G x - G₀ x) ξ‖ ≤ ‖ξ‖ * (δ * ‖ξ‖) := by
          gcongr; exact h.trans (by gcongr; exact h0 x)
      _ = δ * ‖ξ‖ ^ 2 := by ring
      _ ≤ δ * 3 ^ 2 := by gcongr
      _ = 9 * δ := by ring
  have hband0 : ∀ t ∈ Icc 0 N, metricHam G₀ (q t) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    intro t ht
    have h := hquad (q t).1 (q t).2 (hξ3 t ht)
    have he : ⟪(q t).2, G₀ (q t).1 (q t).2⟫ =
        1 - ⟪(q t).2, (G (q t).1 - G₀ (q t).1) (q t).2⟫ := by
      rw [sub_apply, inner_sub_right, hunit]; ring
    obtain ⟨ha', hb⟩ := abs_le.1 h
    simp only [metricHam]
    rw [he]
    constructor <;> nlinarith
  have hbandG : metricHam G (p, θ) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by rw [hθ]; norm_num
  have hε : ∀ t ∈ Icc 0 N, ‖hamField (metricHam G) (q t) - hamField (metricHam G₀) (q t)‖ ≤
      12 * δ := by
    intro t ht
    refine (norm_hamField_sub_le hG hG₀ (q t) (h0 _) (h1 _)).trans ?_
    have h3 := hξ3 t ht
    have hn := norm_nonneg (q t).2
    have a1 : δ * ‖(q t).2‖ ≤ δ * 3 := mul_le_mul_of_nonneg_left h3 hδ0
    have a2 : ‖(q t).2‖ ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ hn h3 2
    have a3 : δ * ‖(q t).2‖ ^ 2 ≤ δ * 3 ^ 2 := mul_le_mul_of_nonneg_left a2 hδ0
    linarith
  have hθne : θ ≠ 0 := by
    rintro rfl; simp [metricHam] at hθ
  set θ₀ := metricDir G₀ p θ
  have hθ₀ : metricHam G₀ (p, θ₀) = 1 / 2 := metricHam_metricDir hG₀ hθne
  have hθθ₀ : ‖θ - θ₀‖ ≤ 54 * δ := by
    have h1' : ⟪θ, G p θ⟫ = 1 := by simp only [metricHam] at hθ; linarith
    have h3 := hξ3 0 ⟨le_rfl, hN.le⟩
    simp only [q, metricFlow_zero] at h3
    exact norm_sub_metricDir_le h1' h3 (h0 p) hδ
  set q₀ : ℝ → Phase 3 := fun t => metricFlow hG₀ hR t (p, θ₀)
  have hρ'R : ρ' < R := by linarith
  have hball : ∀ t ∈ Icc 0 N, ‖(q t).1‖ ≤ R := fun t ht => ((htraj t ht).trans hρ'R).le
  have hA := dist_metricFlow_le hG hG₀ hR hK₀ (q' := (p, θ₀)) hbandG hball hband0 hε
  have hgapt : ∀ t ∈ Icc 0 N, ‖q t - q₀ t‖ ≤ 174 * δ * Real.exp (10 * K₀) := by
    intro t ht
    rw [← dist_eq_norm]
    refine (hA t ht).trans ((gronwallBound_le_exp hK₀0 (by positivity)).trans ?_)
    have hd : dist ((p, θ) : Phase 3) (p, θ₀) = ‖θ - θ₀‖ := by
      rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]
    rw [hd]
    have hexp : Real.exp (K₀ * t) ≤ Real.exp (10 * K₀) :=
      Real.exp_le_exp.2 (by nlinarith [ht.2, ht.1])
    have hlin : ‖θ - θ₀‖ + 12 * δ * t ≤ 174 * δ := by nlinarith [ht.2, ht.1]
    exact mul_le_mul hlin hexp (Real.exp_pos _).le (by positivity)
  have hfst : ∀ t ∈ Icc 0 N, ‖(q t).1 - (q₀ t).1‖ ≤ g := fun t ht =>
    (norm_fst_le (q t - q₀ t)).trans ((hgapt t ht).trans hgap)
  have hsnd : ∀ t ∈ Icc 0 N, ‖(q t).2 - (q₀ t).2‖ ≤ g := fun t ht =>
    (norm_snd_le (q t - q₀ t)).trans ((hgapt t ht).trans hgap)
  have hx₀ : ∀ t ∈ Icc 0 N, ‖(q₀ t).1‖ < ρ' + g := fun t ht => by
    have h := norm_sub_norm_le (q₀ t).1 (q t).1
    rw [norm_sub_rev] at h
    linarith [hfst t ht, htraj t ht]
  have hξ₀ : ∀ t ∈ Icc 0 N, ‖(q₀ t).2‖ ≤ 4 := fun t ht => by
    have h := norm_sub_norm_le (q₀ t).2 (q t).2
    rw [norm_sub_rev] at h
    linarith [hsnd t ht, hξ3 t ht]
  have hq₀S : ∀ t ∈ Icc 0 N, ‖q₀ t‖ ≤ R + 4 := fun t ht =>
    norm_prod_le_iff.2 ⟨by linarith [hx₀ t ht], by linarith [hξ₀ t ht]⟩
  have hqS : ∀ t ∈ Icc 0 N, ‖q t‖ ≤ R + 4 := fun t ht =>
    norm_prod_le_iff.2 ⟨by linarith [hball t ht], by linarith [hξ3 t ht]⟩
  set ηc := (16 + K₂ * (174 * Real.exp (10 * K₀))) * δ
  have hηc0 : 0 ≤ ηc := by positivity
  have hAd : ∀ t ∈ Icc 0 N, ‖fderiv ℝ (hamField (metricHam G)) (q t) -
      fderiv ℝ (hamField (metricHam G₀)) (q₀ t)‖ ≤ ηc := by
    intro t ht
    have e1 := norm_fderiv_hamField_sub_le hG hG₀ (q t) (h0 _) (h1 _) (h2 _)
    have e2 := hB2 (q t) (q₀ t) (hqS t ht) (hq₀S t ht)
    have e3 : δ * (1 + ‖(q t).2‖) ^ 2 ≤ 16 * δ := by
      have := hξ3 t ht; have := norm_nonneg (q t).2
      have : (1 + ‖(q t).2‖) ^ 2 ≤ 16 := by nlinarith
      nlinarith
    have e4 : K₂ * ‖q t - q₀ t‖ ≤ K₂ * (174 * δ * Real.exp (10 * K₀)) :=
      mul_le_mul_of_nonneg_left (hgapt t ht) hK₂
    calc _ = ‖(fderiv ℝ (hamField (metricHam G)) (q t) -
            fderiv ℝ (hamField (metricHam G₀)) (q t)) +
          (fderiv ℝ (hamField (metricHam G₀)) (q t) -
            fderiv ℝ (hamField (metricHam G₀)) (q₀ t))‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ ηc := by simp only [ηc]; nlinarith
  have hball₀ : ∀ t ∈ Icc 0 N, ‖(q₀ t).1‖ ≤ R := fun t ht => by linarith [hx₀ t ht]
  have hB := norm_metricJacobi_sub_le hG hG₀ hR (c := c) hbandG (by rw [hθ₀]; norm_num) hK₁ hηc0
    hball hball₀ (fun t ht => hB1 _ (hq₀S t ht)) hAd N ⟨hN.le, le_rfl⟩
  have hC := metricJacobi_tilt_lower hR ha ha6 (c := c) hθ₀ hN
    (fun s hs => by linarith [hx₀ s hs]) (fun s hs => by linarith [hx₀ s hs]) N ⟨hN.le, le_rfl⟩
  have hfst0 : (metricJacobi hG₀ hR p θ₀ c N).1 =
      (metricJacobi hG₀ hR p θ₀ c N - metricJacobi hG hR p θ c N).1 := by
    rw [Prod.fst_sub, hJ, sub_zero]
  rw [hfst0] at hC
  have hC2 := hC.trans (mul_le_mul_of_nonneg_left
    ((norm_fst_le _).trans (by rw [norm_sub_rev])) (by norm_num : (0 : ℝ) ≤ 4))
  have hexp : Real.exp ((2 * K₁ + ηc) * N) ≤ Real.exp ((2 * K₁ + 1) * 10) := by
    apply Real.exp_le_exp.2
    have hηc1 : ηc ≤ 1 := by
      have : 1 ≤ Real.exp ((2 * K₁ + 1) * 10) := Real.one_le_exp (by positivity)
      nlinarith
    nlinarith
  have hcn := norm_nonneg c
  have hfin : N * ‖c‖ ≤ 1 / 2 * (N * ‖c‖) := by
    have h := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 4 * (ηc * ‖c‖ * N))
    have : 4 * (ηc * ‖c‖ * N) * Real.exp ((2 * K₁ + 1) * 10) ≤ 1 / 2 * (N * ‖c‖) := by
      have hNc : 0 ≤ N * ‖c‖ := by positivity
      calc 4 * (ηc * ‖c‖ * N) * Real.exp ((2 * K₁ + 1) * 10) =
          (8 * ηc * Real.exp ((2 * K₁ + 1) * 10)) * (1 / 2 * (N * ‖c‖)) := by ring
        _ ≤ 1 * (1 / 2 * (N * ‖c‖)) := by gcongr
        _ = _ := one_mul _
    nlinarith
  have : N * ‖c‖ ≤ 0 := by linarith
  have : ‖c‖ ≤ 0 := by
    by_contra hc; push Not at hc; have := mul_pos hN hc; linarith
  exact norm_eq_zero.1 (le_antisymm this hcn)

include hR ha in
/-- **No conjugate points near the tilted background.** For `0 ≤ a ≤ 1/6`, `ρ' < 1/2`, `ρ' < R`
there is `δ > 0` such that every cometric `G` with `‖D^k (G - G₀)‖ ≤ δ` (`k ≤ 2`, everywhere) has
no conjugate points on `ball 0 ρ'`. -/
theorem metricNoConjugatePointsOn_near_tilt (ha6 : a ≤ 1 / 6) {ρ' : ℝ} (hρ'2 : ρ' < 1 / 2)
    (hρ'R : ρ' < R) :
    ∃ δ > 0, ∀ (G : E3 → E3 →L[ℝ] E3) (hG : IsCometric G),
      (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - G₀ y) x‖ ≤ δ) →
      MetricNoConjugatePointsOn hG hR (ball (0 : E3) ρ') := by
  obtain ⟨-, K₀, -, hK₀⟩ := hamCutoffField_bounds (contDiff_metricHam (hG₀).smooth) hR
    (isCoerciveOn_metricHam (hG₀) R)
  obtain ⟨K₁, K₂, hK₁, hK₂, hB1, hB2⟩ := exists_fderiv_hamField_bounds (hG₀) (R + 4)
  set g := min (1 / 4) ((min R (1 / 2) - ρ') / 2)
  have hlt : ρ' < min R (1 / 2) := lt_min hρ'R hρ'2
  have hg : 0 < g := lt_min (by norm_num) (by linarith)
  have hg' : g ≤ (min R (1 / 2) - ρ') / 2 := min_le_right _ _
  have hgR : ρ' + g < R := by have := min_le_left R (1 / 2); linarith
  have hg2 : ρ' + g < 1 / 2 := by have := min_le_right R (1 / 2); linarith
  have hg1 : g ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  set E₀ := Real.exp (10 * (K₀ : ℝ))
  set E₁ := Real.exp ((2 * K₁ + 1) * 10)
  set C₃ := 16 + K₂ * (174 * E₀)
  have hE₀ : 0 < E₀ := Real.exp_pos _
  have hE₁ : 0 < E₁ := Real.exp_pos _
  have hC₃ : 0 < C₃ := by positivity
  set δ := min (1 / 36) (min (g / (174 * E₀)) (1 / (8 * C₃ * E₁)))
  have hδpos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ36 : δ ≤ 1 / 36 := min_le_left _ _
  have hδg : δ ≤ g / (174 * E₀) := (min_le_right _ _).trans (min_le_left _ _)
  have hδs : δ ≤ 1 / (8 * C₃ * E₁) := (min_le_right _ _).trans (min_le_right _ _)
  have hgap : 174 * δ * E₀ ≤ g := by
    have := mul_le_mul_of_nonneg_left hδg (by positivity : (0 : ℝ) ≤ 174 * E₀)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  have hsmall : 8 * (C₃ * δ) * E₁ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hδs (by positivity : (0 : ℝ) ≤ 8 * C₃ * E₁)
    rw [mul_one_div_cancel (by positivity)] at this
    linarith
  refine ⟨δ, hδpos, fun G hG hk => ?_⟩
  have h0 : ∀ x, ‖G x - G₀ x‖ ≤ δ := fun x => by
    simpa [norm_iteratedFDeriv_zero] using hk 0 (by norm_num) x
  have h1 : ∀ x, ‖fderiv ℝ (fun y => G y - G₀ y) x‖ ≤ δ := fun x => by
    simpa [norm_iteratedFDeriv_one] using hk 1 (by norm_num) x
  have h2 : ∀ x a e w, ‖fderiv ℝ (fderiv ℝ (fun y => G y - G₀ y)) x a e w‖ ≤
      δ * ‖a‖ * ‖e‖ * ‖w‖ := by
    intro x a e w
    set F : E3 → E3 →L[ℝ] E3 := fun y => G y - G₀ y
    have hF2 : fderiv ℝ (fderiv ℝ F) x a e = iteratedFDeriv ℝ 2 F x ![a, e] := by
      rw [iteratedFDeriv_two_apply]; rfl
    have hm := (iteratedFDeriv ℝ 2 F x).le_opNorm ![a, e]
    rw [Fin.prod_univ_two] at hm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm
    have hδ' := hk 2 (by norm_num) x
    calc ‖fderiv ℝ (fderiv ℝ F) x a e w‖ ≤ ‖fderiv ℝ (fderiv ℝ F) x a e‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 F x ![a, e]‖ * ‖w‖ := by rw [hF2]
      _ ≤ (‖iteratedFDeriv ℝ 2 F x‖ * (‖a‖ * ‖e‖)) * ‖w‖ := by gcongr
      _ ≤ (δ * (‖a‖ * ‖e‖)) * ‖w‖ := by gcongr
      _ = δ * ‖a‖ * ‖e‖ * ‖w‖ := by ring
  have hNT := isMetricNonTrappingOn_near_tilt hR ha ha6 hG (by linarith : δ ≤ 1 / 16) hρ'2
    hρ'R.le (fun z _ => h0 z) (fun z _ => h1 z)
  intro p hp ξ hξ
  suffices hinj : Injective (fderiv ℝ (metricExp hG hR p) ξ) from
    LinearMap.injective_iff_surjective.1 (by exact hinj)
  have hξ0 : ξ ≠ 0 := hξ.1
  set N := metricNorm G p ξ with hNdef
  set θ := metricDir G p ξ with hθdef
  have hN : 0 < N := metricNorm_pos hG hξ0
  have hN10 : N ≤ 10 := (metricNorm_lt_of_nonTrapping hG hR hNT hp hξ).le
  have hθu : metricHam G (p, θ) = 1 / 2 := metricHam_metricDir hG hξ0
  have hin : ∀ t ∈ Icc 0 N, (metricFlow hG hR t (p, θ)).1 ∈ ball (0 : E3) ρ' := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, metricFlow_zero]; exact hp
    · have hs : t / N ∈ Ioc (0 : ℝ) 1 := ⟨div_pos h hN, (div_le_one hN).2 ht.2⟩
      have := hξ.2 _ hs
      rwa [metricExp_smul hG hR p ξ hs.1, div_mul_cancel₀ _ hN.ne'] at this
  have htraj : ∀ t ∈ Icc 0 N, ‖(metricFlow hG hR t (p, θ)).1‖ < ρ' := fun t ht =>
    mem_ball_zero_iff.1 (hin t ht)
  have hball : ∀ t ∈ Icc 0 N, ‖(metricFlow hG hR t (p, θ)).1‖ ≤ R := fun t ht =>
    ((htraj t ht).trans hρ'R).le
  refine (injective_iff_map_eq_zero (fderiv ℝ (metricExp hG hR p) ξ)).2 fun b hb => ?_
  have hgauss := inner_fderiv_metricExp hG hR hξ0 hball b
  rw [hb, inner_zero_right] at hgauss
  have hD := NearFlatNoConjugate3D.fderiv_metricExp_apply hG hR hξ0 hball b
  rw [hb, ← hgauss, zero_smul, add_zero] at hD
  have hc := eq_zero_of_metricJacobi_near_tilt hR ha ha6 hG hK₀ hK₁ hK₂ hB1 hB2 hδ36 hg1 hgR hg2
    hgap hsmall h0 h1 h2 hθu hN hN10 htraj hD.symm
  have hpol := NearFlatNoConjugate3D.polar_fderiv_identity hG (p := p) hξ0 b
  rw [hc, ← hgauss, smul_zero, zero_smul, add_zero] at hpol
  exact hpol.symm

include hR ha in
/-- **No conjugate points near the tilt, in the shape of `NoConjugateNearHyp`** (the hypothesis
`G = G₀` off `closedBall 0 r` is not needed). -/
theorem noConjugateNearTilt (ha6 : a ≤ 1 / 6) (r : ℝ) {ρ' : ℝ} (hρ'2 : ρ' < 1 / 2)
    (hρ'R : ρ' < R) :
    ∃ δ > 0, ∀ (G : E3 → E3 →L[ℝ] E3) (hG : IsCometric G),
      (∀ z ∉ closedBall (0 : E3) r, G z = G₀ z) →
      (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - G₀ y) x‖ ≤ δ) →
      MetricNoConjugatePointsOn hG hR (ball (0 : E3) ρ') := by
  obtain ⟨δ, hδ, h⟩ := metricNoConjugatePointsOn_near_tilt hR ha ha6 hρ'2 hρ'R
  exact ⟨δ, hδ, fun G hG _ hk => h G hG hk⟩

variable (haR : a * (R + 1) ≤ 1 / 6)

include hR ha haR in
/-- **The simplicity bundle near the tilt, with no named hypothesis.** For `0 < r < ρ' < 1/2`,
`ρ' < R`, there is `δ > 0` such that every `G` equal to `G₀` off `closedBall 0 r` with
`‖D^k(G - G₀)‖ ≤ δ` (`k ≤ 2`) satisfies `SimpleBallHyps` on `(r, ρ')`. -/
theorem simpleBallHyps_near_tilt {r ρ' : ℝ} (hr : 0 < r) (hrρ' : r < ρ') (hρ'2 : ρ' < 1 / 2)
    (hρ'R : ρ' < R) :
    ∃ δ > 0, ∀ (G : E3 → E3 →L[ℝ] E3) (hG : IsCometric G),
      (∀ z ∉ closedBall (0 : E3) r, G z = G₀ z) →
      (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - G₀ y) x‖ ≤ δ) →
      SimpleBallHyps hG hR r ρ' := by
  obtain ⟨δ, hδ, h⟩ := metricNoConjugatePointsOn_near_tilt hR ha (a_le_sixth hR ha haR) hρ'2 hρ'R
  refine ⟨min δ (1 / 16), lt_min hδ (by norm_num), fun G hG hGK hk => ?_⟩
  have hk' : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - G₀ y) x‖ ≤ δ :=
    fun k hk2 x => (hk k hk2 x).trans (min_le_left _ _)
  exact simpleBallHyps_of_noConjugatePoints_tilt hR ha haR hG hr hrρ' hρ'2 hρ'R
    (min_le_right δ (1 / 16)) hGK
    (fun z _ => by simpa [norm_iteratedFDeriv_zero] using hk 0 (by norm_num) z)
    (fun z _ => by simpa [norm_iteratedFDeriv_one] using hk 1 (by norm_num) z) (h G hG hk')

include hR ha haR in
/-- **Non-vacuity: the bundle holds for `g₀ = e^{2a x₀}δ` itself.** -/
theorem simpleBallHyps_tilt {r ρ' : ℝ} (hr : 0 < r) (hrρ' : r < ρ') (hρ'2 : ρ' < 1 / 2)
    (hρ'R : ρ' < R) : SimpleBallHyps hG₀ hR r ρ' := by
  refine simpleBallHyps_of_noConjugatePoints_tilt hR ha haR hG₀ (δ := 0)
    hr hrρ' hρ'2 hρ'R (by norm_num) (fun _ _ => rfl) (fun _ _ => by simp)
    (fun z _ => by
      have : fderiv ℝ (fun y => G₀ y - G₀ y) z = 0 := by simp
      rw [this]; exact (norm_zero (E := E3 →L[ℝ] E3 →L[ℝ] E3)).le) ?_
  exact CurvedTomographyVolumeRigidity3D.metricNoConjugatePointsOn_conformal (contDiff_tilt a) hR
    (ConformalNoConjugateSmall3D.noConjugatePointsOn_of_curvForm_nonneg _ hR
      (ball_subset_ball hρ'R.le) fun x _ X Y => curvForm_tilt_nonneg a x X Y)

end NoConj

/-! ## The vertical lens step for the tilt -/

section Lens

open SemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
  (exists_nonTrappingOn_of_strictlyConvexOver strictlyConvexOver_tilt)

variable {R : ℝ} (hR : 0 < R) {a : ℝ} (ha : 0 ≤ a) (haR : a * (R + 1) ≤ 1 / 6)

local notation "G₀" => conformalCometric (tilt a)
local notation "hG₀" => isCometric_conformal (contDiff_tilt a)

include ha haR in
/-- **The tilted ball is simple in the general-metric sense** on `ball 0 ρ'`, `0 < ρ' ≤ R`. -/
theorem isMetricSimpleOn_tilt_ball {ρ' : ℝ} (hρ' : 0 < ρ') (hρ'R : ρ' ≤ R) :
    IsMetricSimpleOn (isCometric_height (contDiff_tiltProfile a)) hR (ball (0 : E3) ρ') := by
  have hconj : NoConjugatePointsOn (contDiff_tilt a) hR (ball (0 : E3) ρ') :=
    ConformalNoConjugateSmall3D.noConjugatePointsOn_of_curvForm_nonneg _ hR
      (ball_subset_ball hρ'R) fun x _ X Y => curvForm_tilt_nonneg a x X Y
  have hsub : ball (0 : E3) ρ' ⊆ closedBall 0 R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hρ'R)
  have hbdry : IsStrictlyConvexBoundary (tilt a) R (fun x : E3 => ‖x‖ ^ 2 - ρ' ^ 2) :=
    isStrictlyConvexBoundary_ball R ρ' fun x hx => by
      have hx' : ‖x‖ = ρ' := by
        have := norm_nonneg x
        nlinarith [sq_nonneg (‖x‖ - ρ'), sq_nonneg (‖x‖ + ρ')]
      linarith [tilt_rad_pos ha haR (z := x) (by rw [hx']; exact hρ'R)]
  have hballeq : ball (0 : E3) ρ' = {x | ‖x‖ ^ 2 - ρ' ^ 2 < 0} := by
    ext x
    simp only [mem_ball_zero_iff, mem_ofPred_eq]
    constructor <;> intro h <;> nlinarith [norm_nonneg x]
  have hconv := isPolarConvexOn_of_strictlyConvex (contDiff_tilt a) hR
    ((contDiff_norm_sq ℝ).sub contDiff_const) hballeq hsub hbdry
  obtain ⟨T, -, hNT⟩ := exists_nonTrappingOn_of_strictlyConvexOver (contDiff_tilt a) hR
    (contDiff_ballDefining ρ') (ball_eq_ballDefining hρ') isBounded_ball
    (by rw [closure_ball 0 hρ'.ne']; exact strictlyConvexOver_tilt hR ha haR hρ'R)
  have hNT' : IsNonTrappingOn (contDiff_tilt a) hR (ball (0 : E3) ρ') T := fun p hp θ hθ => by
    obtain ⟨t, ht, hout⟩ := hNT (p, θ) (subset_closure hp) (by rw [hθ]; constructor <;> norm_num)
    refine ⟨t, ⟨ht.1.lt_of_ne fun h0 => ?_, ht.2⟩, fun hin => hout (subset_closure hin)⟩
    rw [← h0, conformalGeodesicFlow_zero] at hout
    exact hout (subset_closure hp)
  exact CurvedTomographyVolumeRigidity3D.isMetricSimpleOn_conformal_ball (contDiff_tilt a) hR hρ'
    hρ'R hconj hconv hNT'

include ha haR in
/-- **Ball convexity on the tilted background**: for every `G` equal to `g₀⁻¹` off
`closedBall 0 r`, every `closedBall 0 ρ`, `r ≤ ρ`, is geodesically convex for `G`. -/
theorem isMetricBallConvex_tilt_of_eqOn {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {r ρ : ℝ}
    (hrρ : r ≤ ρ) (hGK : ∀ z : E3, r < ‖z‖ → G z = heightCometric (tiltProfile a) z) :
    IsMetricBallConvex hG hR ρ :=
  isMetricBallConvex_of_eqOn hG hR (contDiff_tilt a) hrρ (fun z hz => hGK z hz)
    (fun z _ hzR => tilt_rad_pos ha haR hzR)

include ha haR in
/-- **The semigeodesic gauge is the identity off the perturbation, tilted ball** (the instance of
`gaugeMap_eq_self_ball` for `m = tiltProfile a`). `Ω = ball 0 ρ`, `0 ≤ r < ρ < ρ' ≤ R`. If
`g = G⁻¹` is simple on `ball 0 ρ'`, equal to `g₀` off `closedBall 0 r`, and has the boundary
distances of `g₀` on `∂Ω`, then for `c ≤ -ρ`, `ρ ≤ b` the gauge with start height `c` fixes every
`x ∉ closedBall 0 r` with `c ≤ x₀ ≤ b` whose vertical line stays in `closedBall 0 R`. -/
theorem gaugeMap_eq_self_tilt_ball {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G)
    {r ρ ρ' c b : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (hρρ' : ρ < ρ') (hρ'R : ρ' ≤ R)
    (hc : c ≤ -ρ) (hb : ρ ≤ b) {g : AnisoMatR 3}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (hU : IsMetricSimpleOn hG hR (ball (0 : E3) ρ'))
    (hGK : ∀ z ∉ closedBall (0 : E3) r, G z = heightCometric (tiltProfile a) z)
    (hdist : ∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
      riemDist (closure (ball (0 : E3) ρ)) g p p' =
        riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric (tilt a)) p p')
    {x : E3} (hxK : x ∉ closedBall (0 : E3) r) (hcx : c ≤ x 0) (hxb : x 0 ≤ b)
    (hball : ∀ s ∈ Icc c b, ‖linePoint c x s‖ ≤ R) :
    gaugeMap hG hR (tiltProfile a) c x = x := by
  have hρ : 0 < ρ := lt_of_le_of_lt hr hrρ
  have hGK' : ∀ z : E3, r < ‖z‖ → G z = heightCometric (tiltProfile a) z := fun z hz =>
    hGK z (by rw [mem_closedBall_zero_iff, not_le]; exact hz)
  have hdist' : ∀ p : E3, ‖p‖ = ρ → ∀ p' : E3, ‖p'‖ = ρ →
      riemDist (closedBall (0 : E3) ρ) g p p' =
        riemDist (closedBall (0 : E3) ρ) (expConformalMetric (tilt a)) p p' := by
    intro p hp p' hp'
    have h := hdist p (by rw [frontier_ball 0 hρ.ne', mem_sphere_zero_iff_norm]; exact hp)
      p' (by rw [frontier_ball 0 hρ.ne', mem_sphere_zero_iff_norm]; exact hp')
    rwa [closure_ball 0 hρ.ne'] at h
  exact gaugeMap_eq_self_ball hG hR (contDiff_tiltProfile a) hr hrρ hc hb hg
    (fun x v => CurvedTomographyVolumeRigidity3D.expConformalMetric_mulVec_conformalCometric
      (tilt a) x v)
    hU (isMetricSimpleOn_tilt_ball hR ha haR (by linarith) hρ'R) (closedBall_subset_ball hρρ')
    (isMetricBallConvex_tilt_of_eqOn hR ha haR hG hrρ.le hGK')
    (isMetricBallConvex_tilt_of_eqOn hR ha haR (isCometric_height (contDiff_tiltProfile a))
      (r := 0) (by linarith) fun _ _ => rfl)
    hGK' hdist' (by rw [mem_closedBall_zero_iff, not_le] at hxK; exact hxK) hcx hxb hball

end Lens

end MathlibExt.Analysis.Scattering.NearTiltSimple3D

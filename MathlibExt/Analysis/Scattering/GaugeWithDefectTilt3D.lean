/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaugeWithDefect3D
public import MathlibExt.Analysis.Scattering.LensDefectTilt3D

/-!
# The gauge with a defect near the tilt `e^{2a x₀} δ` (BR-LOCAL-STAB-3D, rung G3c)

Background `g₀ = e^{2a x₀} δ` (`μ = tilt a`, `m = tiltProfile a`), `0 ≤ a ≤ 1/18`, flow radius
`R = 2` (so `a (R + 1) ≤ 1/6`, the constraint of `NearTiltSimple3D`). Same radii as the hyperbolic
proof (`GaugeWithDefect3D`): `Ω = ball 0 ρ`, `0 < r < ρ ≤ 1/4`, `a' = (3/8 - ρ)/12`, start plane
`x₀ = -3/8`, cut-off gauge `Φ' = id + χ (ψ - id)`.

* `exists_gaugeMap_sub_id_small_tilt`: `ψ - id` is `O(δ)` to order `k` on `ball 0 r_b` (the proof of
  `CutGaugeBounds3D.exists_gaugeMap_sub_id_small`, which is generic in the profile, with
  `m = tiltProfile a`).
* `GaugeWithDefectTilt`: the twin of `HolderBoundaryStabilityHyp3D.GaugeWithDefectHyp` with
  `hypProfile, hypMu` replaced by `tiltProfile a, tilt a` (the input of the assembly rung G5).
* `gaugeWithDefectTilt_of_distanceDefect`: `GaugeWithDefectTilt` with `β = 1/8` from the named
  input `DistanceDefectTilt a r ρ (ρ + 8a') 1`; `gaugeWithDefectTilt_tilt` discharges it with
  `LensDefectTilt3D.distanceDefectTilt_tilt`, so it has no named hypothesis.

The only step that used the hyperbolic formulas is `|f| ≤ e^{2μ}/3`, from `e^{2μ} ≥ 64/121` on
`ball 0 (3/8)`; for the tilt `e^{2a x₀} ≥ 23/24` there (`exp_two_tilt_ge`).

No novelty is claimed for the mathematics. This is the gauge step of a special case, in weaker
form, of Stefanov–Uhlmann (JAMS 2005, Theorem 5): one background `e^{2a x₀} δ`, compactly supported
perturbations, and a gauge that is the identity outside a slightly larger ball instead of fixing the
boundary (see `HolderBoundaryStabilityTilt3D` for the full list). A first formalization only.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.GaugeWithDefectTilt3D

open Real Metric Set Filter Function
open scoped _root_.Topology RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (tilt contDiff_tilt)
open MathlibExt.Analysis.Scattering.NearTiltSimple3D
open MathlibExt.Analysis.Scattering.LensDefectTilt3D
open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D (pullbackMetric_apply_eq_inner
  mem_iff_of_injective_of_eq_self gaugeBase_linePoint matrix_eq_one_of_mulVec clmToMat_id)
open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBall3D (flow_eq_gaugeMap_linePoint_gen
  norm_linePoint_le_one sq_le_of_mem_Icc)
open MathlibExt.Analysis.Scattering.NearHypSimple3D (SimpleBallHyps)
open MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D (perturbedMetric)
open MathlibExt.Analysis.Scattering.PullbackJetSmall3D
open MathlibExt.Analysis.Scattering.CutGaugeBounds3D
open MathlibExt.Analysis.Scattering.GaugeWithDefect3D (landauL landauL_nonneg annulus_jet_bounds
  norm_fderiv_fderiv_eq norm_fderiv3_eq)

local notation "E3" => Ed 3

local instance instNACGEnd3 : NormedAddCommGroup (E3 →L[ℝ] E3) := inferInstance
local instance instNSEnd3 : NormedSpace ℝ (E3 →L[ℝ] E3) := inferInstance

/-! ## The gauged tensor `Φ^* g - g₀` for the tilt -/

section Tensor

variable {aT : ℝ}

def gaugedTensorT (aT : ℝ) (Φ : E3 → E3) (g : AnisoMatR 3) (i j : Fin 3) (x : E3) : ℝ :=
  pullbackMetric Φ g x i j - if i = j then Real.exp (2 * (tilt aT) x) else 0

lemma perturbedMetric_gaugedTensorT (Φ : E3 → E3) (g : AnisoMatR 3) :
    perturbedMetric (tilt aT) (gaugedTensorT aT Φ g) = pullbackMetric Φ g := by
  funext x; ext i j
  simp only [perturbedMetric, gaugedTensorT, Matrix.of_apply]
  ring

lemma gaugedTensorT_symm (Φ : E3 → E3) {g : AnisoMatR 3} (hg : ∀ x, (g x).IsSymm) (i j : Fin 3)
    (x : E3) : gaugedTensorT aT Φ g i j x = gaugedTensorT aT Φ g j i x := by
  have h := pullbackMetric_isSymm Φ hg x
  simp only [gaugedTensorT]
  rw [← Matrix.IsSymm.apply h i j]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij]


/-- **The gauged tensor vanishes off `K₀`**: there `Φ` is the identity near `x` and
`g = e^{2μ} δ`. -/
lemma gaugedTensorT_eq_zero {Φ : E3 → E3} {g : AnisoMatR 3} {x : E3}
    (hgx : g x = Real.exp (2 * (tilt aT) x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (hΦ : Φ =ᶠ[𝓝 x] id)
    (i j : Fin 3) : gaugedTensorT aT Φ g i j x = 0 := by
  have hΦx : Φ x = x := hΦ.eq_of_nhds
  simp only [gaugedTensorT, pullbackMetric, hΦ.fderiv_eq, fderiv_id, clmToMat_id, hΦx, hgx,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> simp

lemma contDiff_gaugedTensorT {Φ : E3 → E3} {g : AnisoMatR 3} {n : ℕ}
    (hΦ : ContDiff ℝ (n + 1 : ℕ) Φ) (hg : ∀ k l, ContDiff ℝ n (fun x => g x k l)) (i j : Fin 3) :
    ContDiff ℝ n (gaugedTensorT aT Φ g i j) := by
  have h1 : ContDiff ℝ n (fderiv ℝ Φ) := hΦ.fderiv_right (by push_cast; exact le_rfl)
  have hJ : ∀ a b : Fin 3, ContDiff ℝ n (fun x => clmToMat (fderiv ℝ Φ x) a b) := fun a b =>
    (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff.comp (h1.clm_apply contDiff_const)
  have hgΦ : ∀ k l, ContDiff ℝ n (fun x => g (Φ x) k l) := fun k l =>
    (hg k l).comp (hΦ.of_le (by exact_mod_cast Nat.le_succ n))
  have hexp : ContDiff ℝ n fun x : E3 => if i = j then Real.exp (2 * (tilt aT) x) else 0 := by
    split_ifs
    · exact (contDiff_const.mul ((contDiff_tilt aT).of_le (by exact_mod_cast le_top))).exp
    · exact contDiff_const
  unfold gaugedTensorT pullbackMetric
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine ContDiff.sub ?_ hexp
  exact ContDiff.sum fun l _ =>
    (ContDiff.sum fun k _ => (hJ k i).mul (hgΦ k l)).mul (hJ l j)

end Tensor

/-! ## Small lemmas -/

section Small

variable {aT : ℝ}

local notation "G₀" => heightCometric (tiltProfile aT)

lemma heightCometric_tilt_apply (x : E3) :
    G₀ x = Real.exp (-2 * tilt aT x) • ContinuousLinearMap.id ℝ E3 := rfl


/-- Where `G = G₀`, its inverse `gL` is `g₀ = e^{2μ} id`. -/
lemma gL_eq_metric0_tilt {G gL : E3 → E3 →L[ℝ] E3} (hgG : ∀ x, (gL x).comp (G x) =
    ContinuousLinearMap.id ℝ E3) {z : E3} (hz : G z = G₀ z) :
    gL z = metric0 (tiltProfile aT) z := by
  set a := Real.exp (2 * (tiltProfile aT) (z 0))
  have h1 : (G z).comp (a • ContinuousLinearMap.id ℝ E3) = ContinuousLinearMap.id ℝ E3 := by
    rw [hz, heightCometric_tilt_apply]
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, tilt, tiltProfile, a]
    rw [← Real.exp_add, show -2 * (aT * z 0) + 2 * (aT * z 0) = 0 by ring,
      Real.exp_zero, one_smul]
  calc gL z = (gL z).comp ((G z).comp (a • ContinuousLinearMap.id ℝ E3)) := by
        rw [h1, ContinuousLinearMap.comp_id]
    _ = ((gL z).comp (G z)).comp (a • ContinuousLinearMap.id ℝ E3) := by
        rw [ContinuousLinearMap.comp_assoc]
    _ = metric0 (tiltProfile aT) z := by rw [hgG z, ContinuousLinearMap.id_comp]; rfl

/-- `G₀` and `g₀` are inverse. -/
lemma metric0_comp_G₀_tilt (x : E3) :
    (metric0 (tiltProfile aT) x).comp (G₀ x) = ContinuousLinearMap.id ℝ E3 := by
  rw [heightCometric_tilt_apply, metric0]
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul, tilt, tiltProfile]
  rw [← Real.exp_add, show 2 * (aT * x 0) + -2 * (aT * x 0) = 0 by ring,
    Real.exp_zero, one_smul]

/-- The gauged tensor is the pulled-back tensor (indices swapped). -/
lemma gaugedTensorT_eq_pullTensor {Φ : E3 → E3} {g : AnisoMatR 3} {gL : E3 → E3 →L[ℝ] E3}
    (hlink : ∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) (i j : Fin 3) (y : E3) :
    gaugedTensorT aT Φ g i j y = pullTensor (tiltProfile aT) gL Φ j i y := by
  simp only [gaugedTensorT, pullTensor, pullbackMetric_apply_eq_inner hlink, ev, tilt, tiltProfile]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Where `Φ` agrees with the gauge near `y`, the gauged tensor is the gauge tensor. -/
lemma gaugedTensorT_eq_gaugeTensor {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ}
    (hR : 0 < R) {c : ℝ} {Φ : E3 → E3} {g : AnisoMatR 3} {gL : E3 → E3 →L[ℝ] E3}
    (hlink : ∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) {y : E3}
    (hΦ : Φ =ᶠ[nhds y] gaugeMap hG hR (tiltProfile aT) c) (i j : Fin 3) :
    gaugedTensorT aT Φ g i j y = gaugeTensor hG hR gL (tiltProfile aT) c j i y := by
  rw [gaugedTensorT_eq_pullTensor hlink]
  simp only [pullTensor, gaugeTensor, gaugePullback, hΦ.fderiv_eq, hΦ.eq_of_nhds]


/-- `e^{2a x₀} ≥ 23/24 ≥ 64/121` on `ball 0 (3/8)`, `0 ≤ a ≤ 1/18`. -/
lemma exp_two_tilt_ge (haT : 0 ≤ aT) (haT18 : aT ≤ 1 / 18) {x : E3} (hx : ‖x‖ < 3 / 8) :
    64 / 121 ≤ Real.exp (2 * tilt aT x) := by
  have h0 : |x 0| ≤ ‖x‖ := by
    have := PiLp.norm_apply_le x 0; rwa [Real.norm_eq_abs] at this
  have hx0 : -(3 / 8) ≤ x 0 := by linarith [neg_abs_le (x 0)]
  have ht : -(1 / 48) ≤ tilt aT x := by
    simp only [tilt]
    nlinarith
  have := Real.add_one_le_exp (2 * tilt aT x)
  linarith

/-- **`ψ - id` is `O(δ)` to order `k` on `ball 0 r_b`** (hyperbolic background, start plane
`x₀ = c ≤ -r_b`, `2|c| + 3 r_b ≤ R`), when `G` is `δ`-close to `G₀` to order `k + 1`. -/
theorem exists_gaugeMap_sub_id_small_tilt (aT : ℝ) {R : ℝ} (hR : 0 < R) {c rb : ℝ} (hrb : 0 < rb)
    (hcr : c ≤ -rb) (hRr : 2 * |c| + 3 * rb ≤ R) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C δ₁ : ℝ, 0 ≤ C ∧ 0 < δ₁ ∧ ∀ (G : E3 → E3 →L[ℝ] E3) (hG : IsCometric G) (δ : ℝ),
      δ ≤ δ₁ →
      (∀ j ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ j
        (fun y => G y - heightCometric (tiltProfile aT) y) x‖ ≤ δ) →
      ∀ j ≤ k, ∀ x ∈ ball (0 : E3) rb, ‖iteratedFDeriv ℝ j
        (fun y => gaugeMap hG hR (tiltProfile aT) c y - y) x‖ ≤ C * δ := by
  set m := (tiltProfile aT)
  have hm : ContDiff ℝ (⊤ : ℕ∞) m := (contDiff_tiltProfile aT)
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


/-! ## Confinement of the gauge geodesics -/

/-- **The gauge geodesics stay in `closedBall 0 R`** when `ψ` moves every point of the vertical
segment below `x` by at most `1`. -/
theorem gauge_confined_defect_tilt {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)
    (hR2 : 2 ≤ R) {x : E3} (hx : ‖x‖ < 3 / 8)
    (hψ : ∀ s ∈ Icc (-(3 / 8) : ℝ) (x 0),
      ‖gaugeMap hG hR (tiltProfile aT) (-(3 / 8)) (linePoint (-(3 / 8)) x s) -
        linePoint (-(3 / 8)) x s‖ ≤ 1) :
    ∀ t ∈ Icc 0 (gaugeTime (tiltProfile aT) (-(3 / 8)) (x 0)),
      ‖(metricFlow hG hR t (gaugeDatum (tiltProfile aT) (-(3 / 8)) x)).1‖ ≤ R := by
  intro t ht
  have h0 : |x 0| ≤ ‖x‖ := by
    have := PiLp.norm_apply_le x 0; rwa [Real.norm_eq_abs] at this
  have hcx : -(3 / 8) ≤ x 0 := by linarith [neg_abs_le (x 0)]
  have hm := (contDiff_tiltProfile aT).continuous
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ Icc (-(3 / 8) : ℝ) (x 0),
      gaugeTime (tiltProfile aT) (-(3 / 8)) s = t := by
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
  calc ‖gaugeMap hG hR (tiltProfile aT) (-(3 / 8)) (linePoint (-(3 / 8)) x s)‖
      = ‖(gaugeMap hG hR (tiltProfile aT) (-(3 / 8)) (linePoint (-(3 / 8)) x s) -
          linePoint (-(3 / 8)) x s) + linePoint (-(3 / 8)) x s‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ R := by linarith

/-! ## The assembly (S3b-5) -/

end Small

/-! ## The gauge-with-defect input for the tilt -/

/-- **The gauge with a defect (named input, rung S3).** For every `ε > 0` there are `δ > 0` and
`C_g ≥ 0` such that every metric `g` of the `δ`-class of `LocalBoundaryRigidityHypBallFinal3D`
(`g = g₀` off `closedBall 0 r`, `G = g⁻¹` `δ`-close to `G₀` up to order 18) whose distances on
`∂(ball 0 ρ)` are within `η ≤ 1` of the `g₀`-distances has a diffeomorphism `Φ`, the identity off
`ball 0 ρΩ`, with `Φ^* g = g₀ + f`, where `f` is `C¹⁶`, symmetric, supported in `K`,
`|D¹⁶ f| ≤ ε`, `|f| ≤ e^{2μ}/3`, the `e₀` row of `f` is at most `C_g η^β` in `C¹`, and the
`(g₀ + f)`-distances on `∂(ball 0 ρΩ)` are within `C_g η^β` of the `g₀`-distances. -/
def GaugeWithDefectTilt (aT r ρ ρΩ : ℝ) (K : Set E3) (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ Cg : ℝ, 0 ≤ Cg ∧
    ∀ (G : E3 → E3 →L[ℝ] E3) (_hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3) (g : AnisoMatR 3),
      (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) → (∀ x, (g x).IsSymm) →
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) →
      (∀ z ∉ closedBall (0 : E3) r, G z = heightCometric (tiltProfile aT) z) →
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric (tiltProfile aT) y) x‖ ≤ δ) →
      ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      (∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
        |riemDist (closure (ball (0 : E3) ρ)) g p p' -
          riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric (tilt aT)) p p'| ≤ η) →
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ ball (0 : E3) ρΩ, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∃ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ x, pullbackMetric Φ g x = perturbedMetric (tilt aT) f x) ∧
          (∀ i j, ContDiff ℝ 16 (f i j)) ∧ (∀ i j x, f i j x = f j i x) ∧
          (∀ i j x, f i j x ≠ 0 → x ∈ K) ∧ (∀ i j x, ‖iteratedFDeriv ℝ 16 (f i j) x‖ ≤ ε) ∧
          (∀ i j x, |f i j x| ≤ Real.exp (2 * (tilt aT) x) / 3) ∧
          (∀ j, ∀ m : ℕ, m ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ m (f 0 j) x‖ ≤ Cg * η ^ β) ∧
          ∀ p ∈ frontier (ball (0 : E3) ρΩ), ∀ p' ∈ frontier (ball (0 : E3) ρΩ),
            |riemDist (closure (ball (0 : E3) ρΩ)) (perturbedMetric (tilt aT) f) p p' -
              riemDist (closure (ball (0 : E3) ρΩ)) (expConformalMetric (tilt aT)) p p'| ≤
                Cg * η ^ β

/-! ## The assembly -/

section Assembly

variable {aT : ℝ}

local notation "G₀" => heightCometric (tiltProfile aT)

/-- The `C¹` form of `simpleBallHyps_of_noConjugatePoints_tilt`. -/
theorem simpleBallHyps_of_noConjugatePoints_iter_tilt {R : ℝ} (hR : 0 < R) (haT : 0 ≤ aT)
    (haTR : aT * (R + 1) ≤ 1 / 6) {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G)
    {δ r ρ' : ℝ} (hr : 0 < r) (hrρ' : r < ρ') (hρ'2 : ρ' < 1 / 2) (hρ'R : ρ' < R)
    (hδ : δ ≤ 1 / 16) (hGK : ∀ z ∉ closedBall (0 : E3) r, G z = G₀ z)
    (hk : ∀ k ≤ 1, ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - G₀ y) x‖ ≤ δ)
    (hconj : MetricNoConjugatePointsOn hG hR (ball (0 : E3) ρ')) :
    SimpleBallHyps hG hR r ρ' :=
  simpleBallHyps_of_noConjugatePoints_tilt hR haT haTR hG hr hrρ' hρ'2 hρ'R hδ hGK
    (fun z _ => by have h := hk 0 (by norm_num) z; rw [norm_iteratedFDeriv_zero] at h; exact h)
    (fun z _ => by have h := hk 1 le_rfl z; rw [norm_iteratedFDeriv_one] at h; exact h) hconj


set_option maxHeartbeats 4000000 in
-- one long assembly proof, split into many `have`s
/-- **The gauge with a defect** (S3b-1 to S3b-3, S3b-5), from the named input S3b-4
`DistanceDefectTilt aT r ρ (ρ + 8a) 1`. `0 < r < ρ ≤ 1/4`, `a = (3/8 - ρ)/12`, `β = 1/8`,
`K = closedBall 0 (ρ + 7a)`, `ρΩ = ρ + 8a`. -/
theorem gaugeWithDefectTilt_of_distanceDefect (haT : 0 ≤ aT) (haT18 : aT ≤ 1 / 18) {r ρ a : ℝ}
    (hr : 0 < r) (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) (ha_def : a = (3 / 8 - ρ) / 12)
    (hdd : DistanceDefectTilt aT r ρ (ρ + 8 * a) 1) :
    GaugeWithDefectTilt aT r ρ (ρ + 8 * a) (closedBall 0 (ρ + 7 * a)) (1 / 8) := by
  intro ε hε
  have ha : 0 < a := by rw [ha_def]; linarith
  have h12 : ρ + 12 * a = 3 / 8 := by rw [ha_def]; ring
  have hρ0 : 0 < ρ := hr.trans hrρ
  have hR : (0 : ℝ) < 2 := by norm_num
  have haTR : aT * (2 + 1) ≤ 1 / 6 := by linarith
  have haT6 : aT ≤ 1 / 6 := by linarith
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
  obtain ⟨Cψ, δψ, hCψ, hδψ, hψsm⟩ := exists_gaugeMap_sub_id_small_tilt aT hR (c := -(3 / 8))
    (rb := 3 / 8) (by norm_num) (by norm_num)
    (by rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)]; norm_num) 17 (by norm_num)
  obtain ⟨K16, δ16, hK16, hδ16, hpull16⟩ :=
    exists_pullTensor_small (tiltProfile aT) (contDiff_tiltProfile aT) one_pos (N := 16) le_rfl
  obtain ⟨K1, δ1, hK1, hδ1, hpull1⟩ :=
    exists_pullTensor_small (tiltProfile aT) (contDiff_tiltProfile aT) one_pos (N := 1)
      (by norm_num)
  obtain ⟨C0, η₀, δ₀, hC0, hη₀, hδ₀, hlens⟩ := exists_norm_gaugeMap_sub_le_tilt hR haT haTR (r := r)
    (ρ := ρ) (ρ' := 3 / 8) (c := -(3 / 8)) (b := 3 / 8) hr.le hrρ (by linarith) (by norm_num)
    (by norm_num) (by linarith) (by linarith)
  obtain ⟨δnc, hδnc, hnc⟩ := noConjugateNearTilt hR haT haT6 r (ρ' := 3 / 8) (by norm_num)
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
      g x = Real.exp (2 * (tilt aT) x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    fun x hx => matrix_eq_exp_of_mulVec_tilt hg (hGK x hx)
  have hnotK : ∀ z : E3, r < ‖z‖ → z ∉ closedBall (0 : E3) r := fun z hz h => by
    rw [mem_closedBall_zero_iff] at h; linarith
  -- simplicity on `ball 0 (3/8)`
  have hconj := hnc G hG hGK fun k hk x => (hGb k (by omega) x).trans hδnc'
  have hsimple := simpleBallHyps_of_noConjugatePoints_iter_tilt hR haT haTR hG hr (by linarith)
    (by norm_num) (by norm_num) (δ := 1 / 16) le_rfl hGK
    (fun k hk x => (hGb k (by omega) x).trans hδ16'') hconj
  -- the gauge and its smallness
  set ψ := gaugeMap hG hR (tiltProfile aT) (-(3 / 8)) with hψ_def
  have hψc : ∀ n : ℕ, ContDiff ℝ n ψ := fun n =>
    contDiff_gaugeMap hG hR (contDiff_tiltProfile aT) _ n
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
  set f := gaugedTensorT aT Φ g with hf_def
  have hfpt : ∀ i j y, f i j y = pullTensor (tiltProfile aT) gL Φ' j i y := fun i j y => by
    rw [hf_def, hΦ]; exact gaugedTensorT_eq_pullTensor hlink i j y
  have hf0near : ∀ i j x, ρ + 7 * a < ‖x‖ → f i j =ᶠ[nhds x] fun _ => 0 := fun i j x hx => by
    filter_upwards [(hopenOut (ρ + 7 * a)).mem_nhds hx] with z hz
    have hz' : ρ + 7 * a < ‖z‖ := hz
    exact gaugedTensorT_eq_zero (hgK z (hnotK z (by linarith)))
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
    · have hfeq : f i j = pullTensor (tiltProfile aT) gL Φ' j i := funext (hfpt i j)
      rw [hfeq]; exact (hP16 x hx n hn j i).trans hKe
    · rw [hzeroD _ n x (hf0near i j x (by linarith))]; exact he.le
  have hfs : ∀ i j x, f i j x = f j i x := gaugedTensorT_symm Φ hgs
  have hfc : ∀ i j, ContDiff ℝ 16 (f i j) := fun i j => by
    have hc := contDiff_gaugedTensorT (aT := aT) (n := 16) (g := g) (Φ := (Φ : E3 → E3))
      (by rw [hΦ]; exact hΦ'c 17) (fun k l => hgsm k l 16) i j
    exact_mod_cast hc
  have hfK : ∀ i j x, f i j x ≠ 0 → x ∈ closedBall (0 : E3) (ρ + 7 * a) := fun i j x h => by
    by_contra hx
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact h (hf0near i j x hx).eq_of_nhds
  have hfexp : ∀ i j x, |f i j x| ≤ Real.exp (2 * (tilt aT) x) / 3 := by
    intro i j x
    by_cases hx : ‖x‖ ≤ ρ + 7 * a
    · have h1 := hfD 0 (by norm_num) i j x
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
      have h2 := exp_two_tilt_ge haT haT18 (x := x) (by linarith)
      linarith
    · rw [(hf0near i j x (by linarith)).eq_of_nhds, abs_zero]; positivity
  -- the plane `x₀ = -3/8` is outside `closedBall 0 r`
  have hGc : ∀ z : E3, z 0 = -(3 / 8) →
      G z = Real.exp (-2 * (tiltProfile aT) (-(3 / 8))) • ContinuousLinearMap.id ℝ E3 := by
    intro z hz
    have hzK : z ∉ closedBall (0 : E3) r := fun hzK => by
      have h1 : ‖z‖ ≤ r := by rwa [mem_closedBall_zero_iff] at hzK
      have h2 := habs z
      rw [hz, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)] at h2
      linarith
    rw [hGK z hzK, heightCometric_tilt_apply, tilt, tiltProfile, hz]
  -- the lens bound (S3a-4b)
  have hdata : ∀ p : E3, ‖p‖ = ρ → ∀ p' : E3, ‖p'‖ = ρ →
      |riemDist (closedBall (0 : E3) ρ) g p p' -
        riemDist (closedBall (0 : E3) ρ) (expConformalMetric (tilt aT)) p p'| ≤ η := by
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
        rw [hfs 0 j y, hf_def, gaugedTensorT_eq_gaugeTensor hG hR hlink (hΦψ y hyn) j 0]
        refine gaugeTensor_zero_left hG hR hgG (contDiff_tiltProfile aT).continuous hGc
          (by linarith [neg_abs_le (y 0), habs y])
          (gauge_confined_defect_tilt hG hR le_rfl hy38 fun s hs => ?_) j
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
    have hP1 := hpull1 G₀ (metric0 (tiltProfile aT)) 0 θr hδ1.le
      (isCometric_height (contDiff_tiltProfile aT)).smooth metric0_comp_G₀_tilt
      (fun j hj x => by
        simp only [sub_self]
        rw [show (fun _ : E3 => (0 : E3 →L[ℝ] E3)) = 0 from rfl, iteratedFDeriv_zero]
        simp)
      Φr hΦrc hθr (fun k hk y => hcutr k (by omega) y) x (by linarith) m hm j 0
    have hloc : f 0 j =ᶠ[nhds x] pullTensor (tiltProfile aT) (metric0 (tiltProfile aT)) Φr j 0 := by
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
      have hgLm : gL (Φ' y) = metric0 (tiltProfile aT) (Φ' y) :=
        gL_eq_metric0_tilt hgG (hGK _ (hnotK _ hΦ'yn))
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
      |riemDist (closure (ball (0 : E3) (ρ + 8 * a))) (perturbedMetric (tilt aT) f) p p' -
        riemDist (closure (ball (0 : E3) (ρ + 8 * a))) (expConformalMetric (tilt aT)) p p'| ≤
          Cg * η ^ (1 / 8 : ℝ) := by
    intro p hp p' hp'
    have hne : ρ + 8 * a ≠ 0 := by positivity
    have hpn : p ∉ ball (0 : E3) (ρ + 8 * a) := by
      rw [frontier_ball 0 hne, mem_sphere_zero_iff_norm] at hp
      rw [mem_ball_zero_iff]; linarith
    have hpn' : p' ∉ ball (0 : E3) (ρ + 8 * a) := by
      rw [frontier_ball 0 hne, mem_sphere_zero_iff_norm] at hp'
      rw [mem_ball_zero_iff]; linarith
    rw [hf_def, perturbedMetric_gaugedTensorT,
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
    fun x => (congrFun (perturbedMetric_gaugedTensorT Φ g) x).symm, hfc, hfs, hfK,
    fun i j x => (hfD 16 le_rfl i j x).trans heε, hfexp, hrow, hdΦ⟩


/-- **The gauge with a defect holds near the tilt** (G3 discharged, using
`distanceDefectTilt_tilt`): `GaugeWithDefectTilt a r ρ (ρ + 8a') (closedBall 0 (ρ + 7a')) (1/8)`
for `0 ≤ a ≤ 1/18`, `0 < r < ρ ≤ 1/4`, `a' = (3/8 - ρ)/12`. No named hypothesis. -/
theorem gaugeWithDefectTilt_tilt (haT : 0 ≤ aT) (haT18 : aT ≤ 1 / 18) {r ρ : ℝ} (hr : 0 < r)
    (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) :
    GaugeWithDefectTilt aT r ρ (ρ + 8 * ((3 / 8 - ρ) / 12))
      (closedBall 0 (ρ + 7 * ((3 / 8 - ρ) / 12))) (1 / 8) :=
  gaugeWithDefectTilt_of_distanceDefect haT haT18 hr hrρ hρ4 rfl
    (distanceDefectTilt_tilt (R := 2) (by norm_num) haT (by linarith) hr hrρ (by linarith)
      (by linarith) (by linarith))

end Assembly

end MathlibExt.Analysis.Scattering.GaugeWithDefectTilt3D

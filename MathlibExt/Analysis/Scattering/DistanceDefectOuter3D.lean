/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBallFinal3D
public import MathlibExt.Analysis.Scattering.VerticalLensBall3D
public import MathlibExt.Analysis.Scattering.MetricFirstVariationBall3D
public import MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov
public import MathlibExt.Analysis.Scattering.NearHypSimple3D

/-!
# The distance defect on a larger sphere (BR-STAB-3D, rung S3b-4)

If two metrics agree outside `ball 0 ρ` and their distances on the sphere `‖q‖ = ρ` (measured in
`closedBall 0 ρ`) differ by at most `η`, then their distances on every larger sphere
`‖p‖ = ρΩ` (measured in `closedBall 0 ρΩ`) also differ by at most `η`, provided each metric
satisfies the "inner ball is convex" property: a curve in `closedBall 0 ρΩ` joining two points of
`closedBall 0 ρ` is at least as long as their distance in `closedBall 0 ρ`.

* `riemDist_outer_le_add`: the abstract one-sided comparison (split a competitor at its first and
  last hit of `closedBall 0 ρ`; the outer pieces have the same length for both metrics).
* `riemDist_inner_le_riemCurveLen`: the convexity property for a metric that is simple on
  `U ⊇ closedBall 0 ρΩ` with `closedBall 0 ρ` geodesically convex (calibration).
* `abs_riemDist_outer_sub_le_hyp`: the hyperbolic instance, `g = g₀ = e^{2 hypMu} δ` off
  `closedBall 0 r`, `g` simple on `ball 0 ρ'`.
* `distanceDefectHyp_hyp`: the named input `DistanceDefectHyp r ρ ρΩ 1` of the cut-off gauge
  rung (S3b-5), for `0 < r < ρ ≤ 1/4`, `ρ < ρΩ < 3/8`: on the `δ`-class of
  `LocalBoundaryRigidityHypBallFinal3D` the defect on `∂(ball 0 ρΩ)` is at most `η`.

No novelty is claimed: this is the standard "data on a sphere determine data on a larger sphere
when the metrics agree in between" step.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.DistanceDefectOuter3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.HyperbolicBackground3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D (heightCometric isCometric_height)

variable {d : ℕ}

/-! ## Curve pieces -/

section Pieces

/-- The piece of `c` on `[a, b]`, reparametrised by `[0, 1]`. -/
def piece (c : ℝ → Ed d) (a b : ℝ) (t : ℝ) : Ed d := c (a + t * (b - a))

lemma contDiff_piece {c : ℝ → Ed d} (hc : ContDiff ℝ 1 c) (a b : ℝ) :
    ContDiff ℝ 1 (piece c a b) :=
  hc.comp (contDiff_const.add (contDiff_id.mul contDiff_const))

lemma riemSpeed_smul_of_nonneg (g : AnisoMatR d) (x v : Ed d) {c : ℝ} (hc : 0 ≤ c) :
    riemSpeed g x (c • v) = c * riemSpeed g x v := by
  unfold riemSpeed
  have hquad : dotProduct (c • v).ofLp ((g x).mulVec (c • v).ofLp) =
      c ^ 2 * dotProduct v.ofLp ((g x).mulVec v.ofLp) := by
    have h1 : (c • v).ofLp = c • v.ofLp := rfl
    rw [h1, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  rw [hquad, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

lemma deriv_piece {c : ℝ → Ed d} (hc : ContDiff ℝ 1 c) (a b t : ℝ) :
    deriv (piece c a b) t = (b - a) • deriv c (a + t * (b - a)) := by
  have hin : HasDerivAt (fun t : ℝ => a + t * (b - a)) (b - a) t := by
    simpa using ((hasDerivAt_id t).mul_const (b - a)).const_add a
  have hcd : HasDerivAt c (deriv c (a + t * (b - a))) (a + t * (b - a)) :=
    (hc.differentiable one_ne_zero _).hasDerivAt
  exact (hcd.scomp t hin).deriv

/-- The length of a piece is the length of `c` over `[a, b]`. -/
lemma riemCurveLen_piece {g : AnisoMatR d} {c : ℝ → Ed d} (hc : ContDiff ℝ 1 c) {a b : ℝ}
    (hab : a ≤ b) : riemCurveLen g (piece c a b) 0 1 = riemCurveLen g c a b := by
  unfold riemCurveLen
  have h1 : ∀ t, riemSpeed g (piece c a b t) (deriv (piece c a b) t) =
      (b - a) * riemSpeed g (c (a + (b - a) * t)) (deriv c (a + (b - a) * t)) := fun t => by
    rw [deriv_piece hc, riemSpeed_smul_of_nonneg _ _ _ (sub_nonneg.2 hab), piece, mul_comm t]
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul]
  have h2 := intervalIntegral.smul_integral_comp_add_mul
    (fun s => riemSpeed g (c s) (deriv c s)) (b - a) a (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at h2
  exact h2

lemma continuous_riemSpeed_along {g : AnisoMatR d} (hg : Continuous g)
    {γ : ℝ → Ed d} (hγ : ContDiff ℝ 1 γ) :
    Continuous (fun t : ℝ => riemSpeed g (γ t) (deriv γ t)) := by
  unfold riemSpeed
  refine Real.continuous_sqrt.comp ?_
  have hγc : Continuous γ := hγ.continuous
  have hdγc : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hγ).2
  have hgc : Continuous (fun t => g (γ t)) := hg.comp hγc
  have hdot : (fun t : ℝ => dotProduct (deriv γ t).ofLp ((g (γ t)).mulVec (deriv γ t).ofLp)) =
      fun t => ∑ i : Fin d, ∑ j : Fin d,
        (deriv γ t i) * (g (γ t) i j * (deriv γ t j)) := by
    ext t
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hdot]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have hci : Continuous (fun t => deriv γ t i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hdγc
  have hcj : Continuous (fun t => deriv γ t j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hdγc
  have hcij : Continuous (fun t => g (γ t) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hgc)
  exact hci.mul (hcij.mul hcj)

/-- Lengths add over adjacent intervals. -/
lemma riemCurveLen_add {g : AnisoMatR d} (hg : Continuous g) {c : ℝ → Ed d}
    (hc : ContDiff ℝ 1 c) (a b e : ℝ) :
    riemCurveLen g c a b + riemCurveLen g c b e = riemCurveLen g c a e := by
  unfold riemCurveLen
  have hi : ∀ a b, IntervalIntegrable (fun t => riemSpeed g (c t) (deriv c t))
      MeasureTheory.volume a b := fun a b => (continuous_riemSpeed_along hg hc).intervalIntegrable a b
  exact intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b e)

/-- Two metrics that agree along `c([a, b])` give `c` the same length over `[a, b]`. -/
lemma riemCurveLen_congr {g₁ g₂ : AnisoMatR d} {c : ℝ → Ed d} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, g₁ (c t) = g₂ (c t)) :
    riemCurveLen g₁ c a b = riemCurveLen g₂ c a b := by
  unfold riemCurveLen riemSpeed
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hab] at ht
  simp only [h t ht]

/-- The straight segment between two points of a convex set is admissible. -/
lemma admissible_segment {Ω : Set (Ed d)} (hΩ : Convex ℝ Ω) {p q : Ed d} (hp : p ∈ Ω)
    (hq : q ∈ Ω) : AdmissibleCurve Ω p q (fun t => p + t • (q - p)) := by
  refine ⟨by simp, by simp, fun t ht => ?_, by fun_prop⟩
  have := hΩ hp hq (sub_nonneg.2 ht.2) ht.1 (by ring)
  convert this using 1
  dsimp only
  rw [smul_sub, sub_smul, one_smul]; abel

/-- The distance only decreases when the domain grows. -/
lemma riemDist_mono {Ω Ω' : Set (Ed d)} (h : Ω ⊆ Ω') (g : AnisoMatR d) {p q : Ed d}
    (hne : ∃ γ, AdmissibleCurve Ω p q γ) : riemDist Ω' g p q ≤ riemDist Ω g p q := by
  obtain ⟨γ₀, hγ₀⟩ := hne
  refine le_csInf ⟨_, ⟨γ₀, hγ₀, rfl⟩⟩ ?_
  rintro _ ⟨γ, ⟨h0, h1, hm, hc⟩, rfl⟩
  exact riemDist_le_riemCurveLen ⟨h0, h1, fun t ht => h (hm t ht), hc⟩

end Pieces

/-! ## The abstract comparison -/

section Abstract

/-- **One-sided comparison on the larger sphere.** Let `ρ < ρΩ`, `g₁` continuous, `g₂` continuous, `g₁ = g₂`
on `‖x‖ ≥ ρ`, and suppose `g₂` has the inner-convexity property: every admissible curve in
`closedBall 0 ρΩ` between two points of the sphere `‖q‖ = ρ` is at least as `g₂`-long as their
`g₂`-distance in `closedBall 0 ρ`. If on that sphere `d₁ ≤ d₂ + η` (distances in
`closedBall 0 ρ`), then on the sphere `‖p‖ = ρΩ`, `d₁ ≤ d₂ + η` (distances in
`closedBall 0 ρΩ`). -/
theorem riemDist_outer_le_add {ρ ρΩ η : ℝ} (hρρΩ : ρ < ρΩ) (hη : 0 ≤ η)
    {g₁ g₂ : AnisoMatR d} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hagree : ∀ x : Ed d, ρ ≤ ‖x‖ → g₁ x = g₂ x)
    (hconv₂ : ∀ q q' : Ed d, ‖q‖ = ρ → ‖q'‖ = ρ → ∀ c,
      AdmissibleCurve (closedBall (0 : Ed d) ρΩ) q q' c →
      riemDist (closedBall (0 : Ed d) ρ) g₂ q q' ≤ riemCurveLen g₂ c 0 1)
    (hdata : ∀ q q' : Ed d, ‖q‖ = ρ → ‖q'‖ = ρ →
      riemDist (closedBall (0 : Ed d) ρ) g₁ q q' ≤ riemDist (closedBall (0 : Ed d) ρ) g₂ q q' + η)
    {p p' : Ed d} (hp : ‖p‖ = ρΩ) (hp' : ‖p'‖ = ρΩ) :
    riemDist (closedBall (0 : Ed d) ρΩ) g₁ p p' ≤
      riemDist (closedBall (0 : Ed d) ρΩ) g₂ p p' + η := by
  set Ω := closedBall (0 : Ed d) ρΩ with hΩ
  set B := closedBall (0 : Ed d) ρ with hB
  have hΩc : Convex ℝ Ω := convex_closedBall _ _
  have hBc : Convex ℝ B := convex_closedBall _ _
  have hBΩ : B ⊆ Ω := closedBall_subset_closedBall hρρΩ.le
  have hpΩ : p ∈ Ω := by rw [hΩ, mem_closedBall_zero_iff, hp]
  have hp'Ω : p' ∈ Ω := by rw [hΩ, mem_closedBall_zero_iff, hp']
  have hadmΩ : ∀ x ∈ Ω, ∀ y ∈ Ω, ∃ γ, AdmissibleCurve Ω x y γ := fun x hx y hy =>
    ⟨_, admissible_segment hΩc hx hy⟩
  suffices H : ∀ c, AdmissibleCurve Ω p p' c →
      riemDist Ω g₁ p p' - η ≤ riemCurveLen g₂ c 0 1 by
    have : riemDist Ω g₁ p p' - η ≤ riemDist Ω g₂ p p' := le_csInf
      ⟨_, Set.mem_image_of_mem _ (Set.mem_ofPred.2 (admissible_segment hΩc hpΩ hp'Ω))⟩
      (by rintro _ ⟨c, hc, rfl⟩; exact H c hc)
    linarith
  intro c hcadm
  obtain ⟨hc0, hc1, hcΩ, hcC⟩ := hcadm
  have hcont : Continuous c := hcC.continuous
  set S := {t | t ∈ Icc (0 : ℝ) 1 ∧ ‖c t‖ ≤ ρ} with hS
  by_cases hSne : S.Nonempty
  swap
  · -- the curve never enters `closedBall 0 ρ`
    have hout : ∀ t ∈ Icc (0 : ℝ) 1, g₁ (c t) = g₂ (c t) := fun t ht => by
      refine hagree _ (le_of_lt (not_le.1 fun h => hSne ⟨t, ht, h⟩))
    have hlen := riemCurveLen_congr zero_le_one hout
    have := riemDist_le_riemCurveLen (g := g₁) ⟨hc0, hc1, hcΩ, hcC⟩
    linarith
  -- first and last hit
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le (continuous_norm.comp hcont)
    continuous_const)
  have hSb : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hSa : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  set t₁ := sInf S with ht₁
  set t₂ := sSup S with ht₂
  have ht₁S : t₁ ∈ S := hSc.csInf_mem hSne hSb
  have ht₂S : t₂ ∈ S := hSc.csSup_mem hSne hSa
  have ht₁₂ : t₁ ≤ t₂ := csInf_le hSb ht₂S
  have hnorm0 : ‖c 0‖ = ρΩ := by rw [hc0, hp]
  have hnorm1 : ‖c 1‖ = ρΩ := by rw [hc1, hp']
  -- the curve is outside `ball 0 ρ` on `[0, t₁]` and on `[t₂, 1]`
  have hfirst : ∀ t ∈ Icc (0 : ℝ) t₁, ρ ≤ ‖c t‖ := by
    intro t ht
    by_contra hlt0
    have hlt := not_le.1 hlt0
    have hcon : ContinuousOn (fun s => ‖c s‖) (Icc 0 t) :=
      (continuous_norm.comp hcont).continuousOn
    obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc' ht.1 hcon
      ⟨hlt.le, by rw [hnorm0]; exact hρρΩ.le⟩
    have hsS : s ∈ S := ⟨⟨hs.1, hs.2.trans (ht.2.trans ht₁S.1.2)⟩, hseq.le⟩
    have : t₁ ≤ s := csInf_le hSb hsS
    have hst : s = t := le_antisymm hs.2 (ht.2.trans this)
    rw [hst] at hseq
    exact absurd hseq hlt.ne
  have hlast : ∀ t ∈ Icc t₂ 1, ρ ≤ ‖c t‖ := by
    intro t ht
    by_contra hlt0
    have hlt := not_le.1 hlt0
    have hcon : ContinuousOn (fun s => ‖c s‖) (Icc t 1) :=
      (continuous_norm.comp hcont).continuousOn
    obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc ht.2 hcon
      ⟨hlt.le, by rw [hnorm1]; exact hρρΩ.le⟩
    have hsS : s ∈ S := ⟨⟨(ht₂S.1.1.trans ht.1).trans hs.1, hs.2⟩, hseq.le⟩
    have : s ≤ t₂ := le_csSup hSa hsS
    have hst : s = t := le_antisymm (this.trans ht.1) hs.1
    rw [hst] at hseq
    exact absurd hseq hlt.ne
  have hq : ‖c t₁‖ = ρ := le_antisymm ht₁S.2 (hfirst t₁ ⟨ht₁S.1.1, le_rfl⟩)
  have hq' : ‖c t₂‖ = ρ := le_antisymm ht₂S.2 (hlast t₂ ⟨le_rfl, ht₂S.1.2⟩)
  have hqB : c t₁ ∈ B := by rw [hB, mem_closedBall_zero_iff, hq]
  have hq'B : c t₂ ∈ B := by rw [hB, mem_closedBall_zero_iff, hq']
  have ht₁0 : 0 ≤ t₁ := ht₁S.1.1
  have ht₂1 : t₂ ≤ 1 := ht₂S.1.2
  -- the three pieces are admissible in `Ω`
  have hpieceΩ : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1, piece c a b t ∈ Ω :=
    fun a b ha hab hb t ht => hcΩ _ ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hadm : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → AdmissibleCurve Ω (c a) (c b) (piece c a b) :=
    fun a b ha hab hb => ⟨by simp [piece], by simp [piece], hpieceΩ a b ha hab hb,
      contDiff_piece hcC a b⟩
  have h1 := hadm 0 t₁ le_rfl ht₁0 (ht₁₂.trans ht₂1)
  have h2 := hadm t₁ t₂ ht₁0 ht₁₂ ht₂1
  have h3 := hadm t₂ 1 (ht₁0.trans ht₁₂) ht₂1 le_rfl
  rw [hc0] at h1
  rw [hc1] at h3
  -- lengths
  have hL1 : riemCurveLen g₁ (piece c 0 t₁) 0 1 = riemCurveLen g₂ c 0 t₁ := by
    rw [riemCurveLen_piece hcC ht₁0]
    exact riemCurveLen_congr ht₁0 fun t ht => hagree _ (hfirst t ht)
  have hL3 : riemCurveLen g₁ (piece c t₂ 1) 0 1 = riemCurveLen g₂ c t₂ 1 := by
    rw [riemCurveLen_piece hcC ht₂1]
    exact riemCurveLen_congr ht₂1 fun t ht => hagree _ (hlast t ht)
  have hL2 : riemDist B g₂ (c t₁) (c t₂) ≤ riemCurveLen g₂ c t₁ t₂ := by
    rw [← riemCurveLen_piece hcC ht₁₂]
    exact hconv₂ _ _ hq hq' _ h2
  have hmid : riemDist Ω g₁ (c t₁) (c t₂) ≤ riemDist B g₁ (c t₁) (c t₂) :=
    riemDist_mono hBΩ g₁ ⟨_, admissible_segment hBc hqB hq'B⟩
  have hdq := hdata _ _ hq hq'
  -- triangle inequality, twice
  have htri1 := MichelBoundaryRigidityBuragoIvanov.riemDist_triangle hg₁ ⟨_, h1⟩
    (hadmΩ _ (hBΩ hqB) _ hp'Ω)
  have htri2 := MichelBoundaryRigidityBuragoIvanov.riemDist_triangle (r := p') hg₁ ⟨_, h2⟩ ⟨_, h3⟩
  have hd1 : riemDist Ω g₁ p (c t₁) ≤ riemCurveLen g₁ (piece c 0 t₁) 0 1 :=
    riemDist_le_riemCurveLen h1
  have hd3 : riemDist Ω g₁ (c t₂) p' ≤ riemCurveLen g₁ (piece c t₂ 1) 0 1 :=
    riemDist_le_riemCurveLen h3
  have hadd1 := riemCurveLen_add hg₂ hcC 0 t₁ t₂
  have hadd2 := riemCurveLen_add hg₂ hcC 0 t₂ 1
  linarith

end Abstract

/-! ## Inner-ball convexity from simplicity -/

section Convexity

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **Inner-ball convexity (calibration).** If `G` is simple on `U ⊇ closedBall 0 ρΩ` and
`closedBall 0 ρ`, `ρ ≤ ρΩ`, is geodesically convex, then every admissible curve in
`closedBall 0 ρΩ` between two points of `closedBall 0 ρ` is at least as long as their distance in
`closedBall 0 ρ`. -/
theorem riemDist_inner_le_riemCurveLen {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {ρ ρΩ : ℝ} (hΩU : closedBall (0 : Ed d) ρΩ ⊆ U) (hρρΩ : ρ ≤ ρΩ)
    (hconv : IsMetricBallConvex hG hR ρ) {g : AnisoMatR d}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) {q q' : Ed d}
    (hq : q ∈ closedBall (0 : Ed d) ρ) (hq' : q' ∈ closedBall (0 : Ed d) ρ) {c : ℝ → Ed d}
    (hc : AdmissibleCurve (closedBall (0 : Ed d) ρΩ) q q' c) :
    riemDist (closedBall (0 : Ed d) ρ) g q q' ≤ riemCurveLen g c 0 1 := by
  have hBU : closedBall (0 : Ed d) ρ ⊆ U := (closedBall_subset_closedBall hρρΩ).trans hΩU
  by_cases hqq : q = q'
  · subst hqq
    rw [MichelBoundaryRigidityBuragoIvanov.riemDist_self g hq]
    exact riemCurveLen_nonneg g c
  · rw [riemDist_eq_metricPolarCalib_ball hG hR hU hBU hconv hg hq hq' hqq]
    exact metricPolarCalib_le_riemCurveLen hG hR
      (MetricBoundaryDetermination3D.continuous_of_cometric hG hg) hg hU hΩU (hBU hq') hqq hc

end Convexity

/-! ## The hyperbolic instance -/

section Hyperbolic

local notation "E3" => Ed 3
local notation "G₀" => heightCometric hypProfile

lemma expConformalMetric_mulVec_heightCometric (x v : E3) :
    (expConformalMetric hypMu x).mulVec (G₀ x v).ofLp = v.ofLp := by
  have h : G₀ x v = Real.exp (-2 * hypMu x) • v := rfl
  rw [h]
  simp only [expConformalMetric, WithLp.ofLp_smul, Matrix.mulVec_smul, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, ← Real.exp_add]
  rw [show -2 * hypMu x + 2 * hypMu x = 0 by ring, Real.exp_zero, one_smul]

/-- **The distance defect on a larger sphere, hyperbolic background.** `0 ≤ r < ρ < ρΩ < ρ' < 1/2`,
`ρ' ≤ R`. If the cometric `G` is simple on `ball 0 ρ'` and equals `g₀⁻¹` off `closedBall 0 r`, and
`|d_g - d_{g₀}| ≤ η` on `∂(ball 0 ρ)` (distances in its closure), then `|d_g - d_{g₀}| ≤ η` on
`∂(ball 0 ρΩ)` (distances in its closure). -/
theorem abs_riemDist_outer_sub_le_hyp {r ρ ρΩ ρ' R η : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (hrρ : r < ρ) (hρρΩ : ρ < ρΩ) (hρΩρ' : ρΩ < ρ') (hρ'2 : ρ' < 1 / 2) (hρ'R : ρ' ≤ R)
    {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {g : AnisoMatR 3}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (hU : IsMetricSimpleOn hG hR (ball (0 : E3) ρ'))
    (hGK : ∀ z ∉ closedBall (0 : E3) r, G z = G₀ z) (hη : 0 ≤ η)
    (hdist : ∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
      |riemDist (closure (ball (0 : E3) ρ)) g p p' -
        riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p'| ≤ η) :
    ∀ p ∈ frontier (ball (0 : E3) ρΩ), ∀ p' ∈ frontier (ball (0 : E3) ρΩ),
      |riemDist (closure (ball (0 : E3) ρΩ)) g p p' -
        riemDist (closure (ball (0 : E3) ρΩ)) (expConformalMetric hypMu) p p'| ≤ η := by
  have hρ : 0 < ρ := lt_of_le_of_lt hr hrρ
  have hρΩ : 0 < ρΩ := hρ.trans hρρΩ
  have hρ' : 0 < ρ' := hρΩ.trans hρΩρ'
  set g₀ := expConformalMetric hypMu with hg₀def
  have hG₀ : IsCometric G₀ := isCometric_height contDiff_hypProfile
  have hg₀ : ∀ x v, (g₀ x).mulVec (G₀ x v).ofLp = v.ofLp :=
    expConformalMetric_mulVec_heightCometric
  have hgc := MetricBoundaryDetermination3D.continuous_of_cometric hG hg
  have hg₀c := MetricBoundaryDetermination3D.continuous_of_cometric hG₀ hg₀
  have hU₀ : IsMetricSimpleOn hG₀ hR (ball (0 : E3) ρ') :=
    SemigeodesicGauge3D.isMetricSimpleOn_hyp_ball hR hρ' hρ'2 hρ'R
  have hconv : IsMetricBallConvex hG hR ρ :=
    SemigeodesicGauge3D.isMetricBallConvex_hyp_of_eqOn hG hR hrρ.le fun z hz =>
      hGK z (by rw [mem_closedBall_zero_iff, not_le]; exact hz)
  have hconv₀ : IsMetricBallConvex hG₀ hR ρ :=
    SemigeodesicGauge3D.isMetricBallConvex_hyp_of_eqOn hG₀ hR (r := 0) hρ.le fun _ _ => rfl
  have hΩU : closedBall (0 : E3) ρΩ ⊆ ball (0 : E3) ρ' := closedBall_subset_ball hρΩρ'
  have hmem : ∀ q : E3, ‖q‖ = ρ → q ∈ closedBall (0 : E3) ρ := fun q hq => by
    rw [mem_closedBall_zero_iff, hq]
  have hagree : ∀ x : E3, ρ ≤ ‖x‖ → g x = g₀ x := fun x hx =>
    LocalBoundaryRigidityHypBall3D.matrix_eq_exp_of_mulVec hg
      (hGK x (by rw [mem_closedBall_zero_iff, not_le]; exact hrρ.trans_le hx))
  have hdist' : ∀ q q' : E3, ‖q‖ = ρ → ‖q'‖ = ρ →
      |riemDist (closedBall (0 : E3) ρ) g q q' - riemDist (closedBall (0 : E3) ρ) g₀ q q'| ≤ η := by
    intro q q' hq hq'
    have h := hdist q (by rw [frontier_ball 0 hρ.ne', mem_sphere_zero_iff_norm]; exact hq)
      q' (by rw [frontier_ball 0 hρ.ne', mem_sphere_zero_iff_norm]; exact hq')
    rwa [closure_ball 0 hρ.ne'] at h
  intro p hp p' hp'
  rw [frontier_ball 0 hρΩ.ne', mem_sphere_zero_iff_norm] at hp hp'
  rw [closure_ball 0 hρΩ.ne']
  have h₁ := riemDist_outer_le_add hρρΩ hη hgc hg₀c hagree
    (fun q q' hq hq' c hc => riemDist_inner_le_riemCurveLen hG₀ hR hU₀ hΩU hρρΩ.le hconv₀ hg₀
      (hmem q hq) (hmem q' hq') hc)
    (fun q q' hq hq' => by linarith [(abs_sub_le_iff.1 (hdist' q q' hq hq')).1]) hp hp'
  have h₂ := riemDist_outer_le_add hρρΩ hη hg₀c hgc (fun x hx => (hagree x hx).symm)
    (fun q q' hq hq' c hc => riemDist_inner_le_riemCurveLen hG hR hU hΩU hρρΩ.le hconv hg
      (hmem q hq) (hmem q' hq') hc)
    (fun q q' hq hq' => by linarith [(abs_sub_le_iff.1 (hdist' q q' hq hq')).2]) hp hp'
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- **The distance-defect input of the cut-off gauge (S3b-4), named.** Same hypotheses as
`GaugeWithDefectHyp` (the `δ`-class of `LocalBoundaryRigidityHypBallFinal3D`, data within `η ≤ 1`
on `∂(ball 0 ρ)`); conclusion: the `g`-distances on `∂(ball 0 ρΩ)` are within `C η^γ` of the
`g₀`-distances. -/
def DistanceDefectHyp (r ρ ρΩ γ : ℝ) : Prop :=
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
      ∀ p ∈ frontier (ball (0 : E3) ρΩ), ∀ p' ∈ frontier (ball (0 : E3) ρΩ),
        |riemDist (closure (ball (0 : E3) ρΩ)) g p p' -
          riemDist (closure (ball (0 : E3) ρΩ)) (expConformalMetric hypMu) p p'| ≤ C * η ^ γ

/-- **S3b-4 holds, `γ = 1`, `C = 1`**: for `0 < r < ρ` and `ρ < ρΩ < 3/8`, on the `δ`-class
the distance defect on `∂(ball 0 ρΩ)` is at most the defect `η` on `∂(ball 0 ρ)`. Simplicity on
`ball 0 (3/8)` comes from the `δ`-class as in R7-final (`noConjugateNearHyp`,
`simpleBallHyps_of_noConjugatePoints_iter`). -/
theorem distanceDefectHyp_hyp {r ρ ρΩ : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (hρρΩ : ρ < ρΩ) (hρΩ : ρΩ < 3 / 8) : DistanceDefectHyp r ρ ρΩ 1 := by
  have hR : (0 : ℝ) < 2 := by norm_num
  have hρ'2 : (3 / 8 : ℝ) < 1 / 2 := by norm_num
  have hρ'R : (3 / 8 : ℝ) < 2 := by norm_num
  have hrρ' : r < 3 / 8 := by linarith
  obtain ⟨δ₁, hδ₁, hnc⟩ := NearHypNoConjugate3D.noConjugateNearHyp hR r hρ'2 hρ'R
  refine ⟨min δ₁ (1 / 16), lt_min hδ₁ (by norm_num), 1, zero_le_one,
    fun G hG gL g hgG hlink _ _ hGK hGδ η hη _ hdist => ?_⟩
  have hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp := fun x v => by
    rw [← hlink]
    have := congrArg (fun T : E3 →L[ℝ] E3 => T v) (hgG x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rw [this]
  have hconj := hnc G hG hGK fun k hk x => (hGδ k (by omega) x).trans (min_le_left _ _)
  have hsimple := NearHypSimple3D.simpleBallHyps_of_noConjugatePoints_iter hR hG hr hrρ' hρ'2
    hρ'R (δ := 1 / 16) le_rfl hGK (fun k hk x => (hGδ k (by omega) x).trans (min_le_right _ _))
    hconj
  intro p hp p' hp'
  rw [Real.rpow_one, one_mul]
  exact abs_riemDist_outer_sub_le_hyp hR hr.le hrρ hρρΩ hρΩ hρ'2 hρ'R.le hG hg hsimple.simple
    hGK hη hdist p hp p' hp'

end Hyperbolic

end MathlibExt.Analysis.Scattering.DistanceDefectOuter3D

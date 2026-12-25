/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LensStabilityGaugeHyp3D
public import MathlibExt.Analysis.Scattering.DistanceDefectOuter3D
public import MathlibExt.Analysis.Scattering.NearTiltSimple3D

/-!
# Quantitative lens gauge and distance defect on the tilted background (BR-LOCAL-STAB-3D, rung G3b)

Background `g₀ = e^{2a x₀} δ`
(`G₀ = heightCometric (tiltProfile aT) = conformalCometric (tilt aT)`),
`0 ≤ a`, `a (R + 1) ≤ 1/6`. Tilt instances of the hyperbolic files `LensStabilityGaugeHyp3D` and
`DistanceDefectOuter3D`:

* `exists_norm_gaugeMap_sub_le_tilt`: there are `C, η₀, δ₀ > 0` such that for every cometric `G`
  simple on `ball 0 ρ'`, equal to `g₀⁻¹` off `closedBall 0 r` and `δ₀`-close to it in `C²`, and
  every
  `η ≤ η₀` with `|d_g - d_{g₀}| ≤ η` on the sphere `‖p‖ = ρ`, the semigeodesic gauge moves every
  `x` with `‖x‖ ≥ ρ`, `c ≤ x₀ ≤ b` by at most `C √η` (proof of `exists_norm_gaugeMap_sub_le_hyp`
  with the tilt inputs of `NearTiltSimple3D`; the profile bounds come from compactness, so nothing
  else changes).
* `matrix_eq_exp_of_mulVec_tilt`, `abs_riemDist_outer_sub_le_tilt`: the defect `η` on `∂(ball 0 ρ)`
  bounds the defect on every larger `∂(ball 0 ρΩ)`, `ρΩ < ρ' < 1/2`, `ρ' ≤ R`.
* `DistanceDefectTilt`, `distanceDefectTilt_tilt`: the named distance-defect input of the cut-off
  gauge (S3b-4) for the tilt, proved with `γ = 1`, `C = 1` (simplicity from
  `simpleBallHyps_near_tilt`).

No novelty is claimed for the mathematics (the lens step of Stefanov–Uhlmann, JAMS 2005); this is a
first formalization for `e^{2a x₀} δ`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LensDefectTilt3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (tilt contDiff_tilt)
open MathlibExt.Analysis.Scattering.NearTiltSimple3D

local notation "E3" => Ed 3
local notation "P3" => Phase 3

section Lens

variable {R : ℝ} (hR : 0 < R) {aT : ℝ} (haT : 0 ≤ aT) (haTR : aT * (R + 1) ≤ 1 / 6)

local notation "G₀" => heightCometric (tiltProfile aT)

set_option maxHeartbeats 1000000 in
-- the copied proof of `exists_norm_gaugeMap_sub_le_hyp` needs the same budget as the original
include hR haT haTR in
/-- **The gauge is `O(√η)`-close to the identity off the ball** (S3a-4b, tilted instance).
There are `C, η₀, δ₀` such that for every cometric `G` (metric `g = G⁻¹`) simple on `ball 0 ρ'`,
equal to `g₀⁻¹` off `closedBall 0 r` and `δ₀`-close to `g₀⁻¹` in `C²`, if the boundary distances
on the sphere `‖p‖ = ρ` are `η`-close to those of `g₀`, `η ≤ η₀`, then the semigeodesic gauge
(start height `c`) moves every `x` with `‖x‖ ≥ ρ`, `c ≤ x₀ ≤ b` by at most `C √η`. -/
theorem exists_norm_gaugeMap_sub_le_tilt {r ρ ρ' c b : ℝ} (hr : 0 ≤ r)
    (hrρ : r < ρ) (hρρ' : ρ < ρ') (hρ'2 : ρ' < 1 / 2) (hρ'R : ρ' ≤ R) (hc : c ≤ -ρ)
    (hb : ρ ≤ b) :
    ∃ C η₀ δ₀ : ℝ, 0 ≤ C ∧ 0 < η₀ ∧ 0 < δ₀ ∧
      ∀ (G : E3 → E3 →L[ℝ] E3) (hG : IsCometric G) (g : AnisoMatR 3),
      (∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) →
      IsMetricSimpleOn hG hR (ball (0 : E3) ρ') →
      (∀ z : E3, r < ‖z‖ → G z = G₀ z) →
      (∀ z : E3, r < ‖z‖ → g z = expConformalMetric (tilt aT) z) →
      (∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j (fun y => G y - G₀ y) x‖ ≤ δ₀) →
      ∀ η : ℝ, 0 ≤ η → η ≤ η₀ →
      (∀ p : E3, ‖p‖ = ρ → ∀ p' : E3, ‖p'‖ = ρ →
        |riemDist (closedBall (0 : E3) ρ) g p p' -
          riemDist (closedBall (0 : E3) ρ) (expConformalMetric (tilt aT)) p p'| ≤ η) →
      ∀ x : E3, ρ ≤ ‖x‖ → c ≤ x 0 → x 0 ≤ b → (∀ s ∈ Icc c b, ‖linePoint c x s‖ ≤ R) →
        ‖gaugeMap hG hR (tiltProfile aT) c x - x‖ ≤ C * Real.sqrt η := by
  have hρ : 0 < ρ := lt_of_le_of_lt hr hrρ
  have hm := contDiff_tiltProfile aT
  have hG₀ := isCometric_height hm
  set U := ball (0 : E3) ρ' with hUdef
  have hBU : closedBall (0 : E3) ρ ⊆ U := closedBall_subset_ball hρρ'
  have hU₀ : IsMetricSimpleOn hG₀ hR U := isMetricSimpleOn_tilt_ball hR haT haTR (by linarith) hρ'R
  have hconv₀ : IsMetricBallConvex hG₀ hR ρ :=
    isMetricBallConvex_tilt_of_eqOn hR haT haTR hG₀ (r := 0) hρ.le fun _ _ => rfl
  have hg₀ : ∀ x v, (expConformalMetric (tilt aT) x).mulVec (G₀ x v).ofLp = v.ofLp := fun x v =>
    CurvedTomographyVolumeRigidity3D.expConformalMetric_mulVec_conformalCometric (tilt aT) x v
  have hfv₀ := hasSphereFirstVariation_of_simple hG₀ hR hU₀ hBU hconv₀ hg₀
  have hmono := (gaugeTime_strictMono hm.continuous c).monotone
  -- bounds of the profile and of the background cometric
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -ρ) (b := ρ)).exists_bound_of_continuousOn
    hm.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by linarith, hρ.le⟩)
  obtain ⟨S, hS⟩ := (isCompact_closedBall (0 : E3) ρ).exists_bound_of_continuousOn
    hG₀.smooth.continuous.continuousOn
  set S₁ := max S 0 + 1 with hS₁def
  have hS₁ : 0 < S₁ := by positivity
  have hSb : ∀ z ∈ closedBall (0 : E3) ρ, ‖G₀ z‖ ≤ S₁ := fun z hz =>
    (hS z hz).trans (by rw [hS₁def]; linarith [le_max_left S 0])
  -- geometry of the lines through `closedBall 0 r`
  set hmin := Real.sqrt (ρ ^ 2 - r ^ 2) with hhmin
  have hrρ2 : r ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ hrρ hr two_ne_zero
  have hhmin0 : 0 < hmin := Real.sqrt_pos.2 (by linarith)
  set s₀ := 2 * hmin with hs₀def
  have hs₀ : 0 < s₀ := by positivity
  set Tmax := gaugeTime (tiltProfile aT) c ρ - gaugeTime (tiltProfile aT) c (-ρ) with hTmax
  have hTmax0 : 0 ≤ Tmax := sub_nonneg.2 (hmono (by linarith))
  -- S3a-3: the upper Taylor bound, uniform over the neighbourhood
  obtain ⟨A, h₀u, hA, hh₀u, Hup⟩ := MetricSemiconcave3D.exists_riemDist_upper_sphere (d := 3)
    ((contDiff_tilt aT).of_le (by simp)) hρ hrρ hs₀ (Gmax := S₁ + 1) (Ξ := 3) (Nmax := Tmax + 1)
    (by linarith) (by norm_num) (by linarith)
  -- S3a-2: the two-sided Taylor bound for the background
  set Kp := {w : E3 × E3 | ‖w.1‖ = ρ ∧ ‖w.2‖ = ρ ∧ s₀ ≤ ‖w.2 - w.1‖} with hKp
  obtain ⟨A₀, h₀l, hA₀, hh₀l, Hlow⟩ := exists_riemDist_taylor2_sphere hG₀ hR hU₀ hBU hconv₀ hg₀
    (isCompact_sphere_pairs ρ s₀) (K := Kp) fun w hw => ⟨hw.1, hw.2.1, fun he => by
      have := hw.2.2; rw [he, sub_self, norm_zero] at this; linarith⟩
  -- S3a-4: the join constant
  obtain ⟨B, δj, hB, hδj, Hjoin⟩ := exists_metricFlow_join hG₀ hR
  -- the constants
  set A' := A + 1 with hA'def
  set h₀ := min h₀u h₀l with hh₀def
  have hh₀ : 0 < h₀ := lt_min hh₀u hh₀l
  have hAA : 0 < A' + A₀ := by rw [hA'def]; linarith
  set mlo := Real.exp (-M) * hmin with hmlo
  have hmlo0 : 0 < mlo := by positivity
  set K := Real.exp M with hKdef
  set κ := 2 * Real.sqrt (2 * (A' + A₀)) / ρ with hκdef
  have hκ : 0 < κ := by positivity
  set L := 1 + 2 * ρ * S₁ * (2 * K + 1) / mlo with hLdef
  have hL : 0 ≤ L := by positivity
  set t₀ := min (min 1 (1 / κ)) (mlo / (2 * S₁ * ρ * κ)) with ht₀def
  have ht₀ : 0 < t₀ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  set δ₀ := min δj (1 / 16) with hδ₀def
  set C := (L * κ * Real.exp (B * Tmax) + B + L * κ) *
    Real.exp (B * (gaugeTime (tiltProfile aT) c b - gaugeTime (tiltProfile aT) c 0)) with hCdef
  refine ⟨C, min (min 1 ((A' + A₀) * h₀ ^ 2 / 2)) (t₀ ^ 2), δ₀, by positivity,
    lt_min (lt_min one_pos (by positivity)) (by positivity), lt_min hδj (by norm_num), ?_⟩
  intro G hG g hg hU hGK hgK hclose2 η hη hηη₀ hclose x hxρ hcx hxb hball
  have hGK' : ∀ z ∉ closedBall (0 : E3) r, G =ᶠ[𝓝 z] G₀ := fun z hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
      using hGK w hw
  have hconv : IsMetricBallConvex hG hR ρ :=
    isMetricBallConvex_tilt_of_eqOn hR haT haTR hG hrρ.le hGK
  have hfv := hasSphereFirstVariation_of_simple hG hR hU hBU hconv hg
  have hGs : ∀ z : E3, ‖z‖ = ρ → G z = G₀ z := fun z hz => hGK z (by rw [hz]; exact hrρ)
  have hC0 : 0 ≤ C := by positivity
  -- the square-root scale
  have hsη : Real.sqrt η ≤ t₀ := by
    calc Real.sqrt η ≤ Real.sqrt (t₀ ^ 2) := Real.sqrt_le_sqrt (hηη₀.trans (min_le_right _ _))
      _ = t₀ := Real.sqrt_sq ht₀.le
  have hη1 : η ≤ 1 := hηη₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsη1 : Real.sqrt η ≤ 1 := hsη.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηs : η ≤ Real.sqrt η :=
    calc η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt hη).symm
      _ ≤ Real.sqrt η * 1 := mul_le_mul_of_nonneg_left hsη1 (Real.sqrt_nonneg _)
      _ = Real.sqrt η := mul_one _
  -- if the line avoids `closedBall 0 r` up to `x₀`, the gauge fixes `x`
  set σ := ‖x‖ ^ 2 - x 0 ^ 2 with hσ
  have hfix : (∀ s ∈ Icc c (x 0), r < ‖linePoint c x s‖) →
      gaugeMap hG hR (tiltProfile aT) c x = x := by
    intro hout
    have h := metricFlow_lineDatum hG hR hm hcx (fun s hs => hGK' _ (by
      rw [mem_closedBall_zero_iff, not_le]; exact hout s hs))
      (fun s hs => hball s ⟨hs.1, hs.2.trans hxb⟩)
    rw [gaugeTime_self, sub_zero, lineDatum_start] at h
    rw [gaugeMap, h]; exact linePoint_self c x
  have hr_of : ∀ s, r ^ 2 < σ + s ^ 2 → r < ‖linePoint c x s‖ := fun s hs => by
    have h2 : r ^ 2 < ‖linePoint c x s‖ ^ 2 := by rw [norm_linePoint_sq]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h2
  have hσx : ρ ^ 2 ≤ σ + x 0 ^ 2 := by
    have := pow_le_pow_left₀ hρ.le hxρ 2; rw [hσ]; linarith
  by_cases hmiss : r ^ 2 < σ
  · rw [hfix fun s _ => hr_of s (by linarith [sq_nonneg s]), sub_self, norm_zero]
    positivity
  push Not at hmiss
  -- entry and exit heights `∓h`
  set h := Real.sqrt (ρ ^ 2 - σ) with hh
  have hσ0 : 0 ≤ σ := sub_nonneg.2 (sq_apply_le_norm_sq x)
  have hpos : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hh2 : h ^ 2 = ρ ^ 2 - σ := Real.sq_sqrt (by linarith)
  have hhρ : h ≤ ρ :=
    calc h ≤ Real.sqrt (ρ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = ρ := Real.sqrt_sq hρ.le
  have hhmin : hmin ≤ h := Real.sqrt_le_sqrt (by linarith)
  by_cases hbelow : x 0 < h
  · -- then `x₀ ≤ -h` and the line below `x` avoids the ball
    have hx0 : x 0 ≤ -h := by
      by_contra hcon; push Not at hcon
      have : x 0 ^ 2 < h ^ 2 := sq_lt_sq' (by linarith) hbelow
      linarith
    rw [hfix fun s hs => hr_of s (by
      have := sq_le_sq_of_out hpos.le (Or.inl (hs.2.trans hx0)); linarith), sub_self, norm_zero]
    positivity
  push Not at hbelow
  -- the chord across the ball
  have hcs : c ≤ -h := by linarith
  have hsb : h ≤ b := by linarith
  have hin_seg : ∀ s ∈ Icc (-h) h, linePoint c x s ∈ closedBall (0 : E3) ρ := fun s hs => by
    rw [mem_closedBall_zero_iff]
    have h2 : ‖linePoint c x s‖ ^ 2 ≤ ρ ^ 2 := by
      rw [norm_linePoint_sq]; have := sq_le_sq_of_mem hs.1 hs.2; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero).1 h2
  have hsph : ∀ s, s ^ 2 = h ^ 2 → ‖linePoint c x s‖ = ρ := fun s hs => by
    have h2 : ‖linePoint c x s‖ ^ 2 = ρ ^ 2 := by rw [norm_linePoint_sq, hs]; linarith
    exact (pow_left_inj₀ (norm_nonneg _) hρ.le two_ne_zero).1 h2
  set T := gaugeTime (tiltProfile aT) c h - gaugeTime (tiltProfile aT) c (-h) with hTdef
  have hT : 0 < T := sub_pos.2 (gaugeTime_strictMono hm.continuous c (by linarith))
  have hTT : T ≤ Tmax := by
    rw [hTdef, hTmax]; linarith [hmono hhρ, hmono (show -ρ ≤ -h by linarith)]
  have hline₀ : ∀ s ∈ Icc (-h) h, metricFlow hG₀ hR
      (gaugeTime (tiltProfile aT) c s - gaugeTime (tiltProfile aT) c (-h))
        (lineDatum (tiltProfile aT) c x (-h)) =
      lineDatum (tiltProfile aT) c x s := fun s hs =>
    metricFlow_lineDatum hG₀ hR hm hs.1 (fun _ _ => EventuallyEq.rfl)
      (fun t ht => hball t ⟨by linarith [ht.1], ht.2.trans (hs.2.trans hsb)⟩)
  have hcont := continuous_gaugeTime hm.continuous c
  have hpar : ∀ t ∈ Icc 0 T, ∃ s ∈ Icc (-h) h,
      t = gaugeTime (tiltProfile aT) c s - gaugeTime (tiltProfile aT) c (-h) := fun t ht => by
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc (by linarith : -h ≤ h) hcont.continuousOn
      (show t + gaugeTime (tiltProfile aT) c (-h) ∈
          Icc (gaugeTime (tiltProfile aT) c (-h)) (gaugeTime (tiltProfile aT) c h) from
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact ⟨s, hs, by linarith⟩
  set a := linePoint c x (-h) with hadef
  set θ := Real.exp ((tiltProfile aT) (-h)) • e0 with hθdef
  set a' := linePoint c x h with ha'def
  set θ' := Real.exp ((tiltProfile aT) h) • e0 with hθ'def
  have hendT : metricFlow hG₀ hR T (a, θ) = (a', θ') := hline₀ h ⟨by linarith, le_rfl⟩
  have hθH : metricHam G₀ (a, θ) = 1 / 2 := metricHam_lineDatum rfl
  have hin : ∀ t ∈ Ioc 0 T, (metricFlow hG₀ hR t (a, θ)).1 ∈ U := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := hpar t ⟨ht.1.le, ht.2⟩
    have := hline₀ s hs
    change (metricFlow hG₀ hR _ (lineDatum (tiltProfile aT) c x (-h))).1 ∈ U
    rw [this]
    exact hBU (hin_seg s hs)
  have ha : ‖a‖ = ρ := hsph _ (by ring)
  have ha' : ‖a'‖ = ρ := hsph _ rfl
  have haB : a ∈ closedBall (0 : E3) ρ := by rw [mem_closedBall_zero_iff, ha]
  have ha'B : a' ∈ closedBall (0 : E3) ρ := by rw [mem_closedBall_zero_iff, ha']
  have hsep : ‖a' - a‖ = 2 * h := by
    rw [ha'def, hadef, norm_linePoint_sub, show h - -h = 2 * h by ring, abs_of_pos (by linarith)]
  have hsep' : ‖a - a'‖ = 2 * h := by rw [norm_sub_rev]; exact hsep
  have hne : a' ≠ a := fun he => by rw [he, sub_self, norm_zero] at hsep; linarith
  have hsepK : s₀ ≤ 2 * h := by rw [hs₀def]; linarith
  -- the background lengths of the two chords
  have hθ0 : θ ≠ 0 := by
    rw [hθdef]; exact smul_ne_zero (Real.exp_pos _).ne' (by
      intro h0; have := norm_e0; rw [h0, norm_zero] at this; norm_num at this)
  have hN2 : metricNorm G₀ a (T • θ) = T := by
    rw [metricNorm_smul _ _ hT.le, metricNorm_eq_one hθH, mul_one]
  have hD2 : metricDir G₀ a (T • θ) = θ := by
    rw [metricDir_smul hG₀ _ _ hT, metricDir_eq_self hθH]
  have hζ₂ : T • θ ∈ metricPolarDomain hG₀ hR a U := by
    refine ⟨smul_ne_zero hT.ne' hθ0, fun s hs => ?_⟩
    rw [metricExp_smul hG₀ hR _ _ hs.1, hN2, hD2]
    exact hin _ ⟨mul_pos hs.1 hT, mul_le_of_le_one_left hT.le hs.2⟩
  have he₂ : metricExp hG₀ hR a (T • θ) = a' := by rw [metricExp, hN2, hD2, hendT]
  have hd₀ : riemDist (closedBall (0 : E3) ρ) (expConformalMetric (tilt aT)) a' a = T := by
    obtain ⟨hN, -, -⟩ := hfv₀ a haB (T • θ) hζ₂ (by rw [he₂, ha']) (by rw [he₂]; exact hne)
    rw [he₂, hN2] at hN; exact hN.symm
  have hin₂ : ∀ u ∈ Ico 0 T, (metricFlow hG₀ hR u (a, θ)).1 ∈ U := fun u hu => by
    rcases hu.1.eq_or_lt with h' | h'
    · rw [← h', metricFlow_zero]; exact hBU haB
    · exact hin u ⟨h', hu.2.le⟩
  have hP₂ := reverse_mem_metricPolarDomain hR hG₀ hθH hT hin₂
  obtain ⟨hNr₂, -, her₂, -⟩ := metricExp_reverse hG₀ hR hθH hT
  rw [hendT] at hP₂ hNr₂ her₂
  simp only at hP₂ hNr₂ her₂
  have hd₀' : riemDist (closedBall (0 : E3) ρ) (expConformalMetric (tilt aT)) a a' = T := by
    obtain ⟨hN, -, -⟩ := hfv₀ a' ha'B (T • -θ') hP₂ (by rw [her₂, ha])
      (by rw [her₂]; exact hne.symm)
    rw [her₂, hNr₂] at hN; exact hN.symm
  -- the hypotheses of S3a-3 for `G`
  have hgout : ∀ z : E3, r < ‖z‖ → ∀ v, riemSpeed g z v = Real.exp ((tilt aT) z) * ‖v‖ :=
    fun z hz v => by rw [← riemSpeed_expConformalMetric, riemSpeed, riemSpeed, hgK z hz]
  have hδ₀1 : δ₀ ≤ 1 / 16 := min_le_right _ _
  have hGb : ∀ z ∈ closedBall (0 : E3) ρ, ‖G z‖ ≤ S₁ + 1 := fun z hz => by
    have h0 := hclose2 0 (by norm_num) z
    rw [norm_iteratedFDeriv_zero] at h0
    calc ‖G z‖ = ‖(G z - G₀ z) + G₀ z‖ := by rw [sub_add_cancel]
      _ ≤ ‖G z - G₀ z‖ + ‖G₀ z‖ := norm_add_le _ _
      _ ≤ 1 + S₁ := add_le_add (h0.trans (by linarith)) (hSb z hz)
      _ = S₁ + 1 := by ring
  have hΞb : ∀ z ∈ closedBall (0 : E3) ρ, ∀ ξ : E3, ⟪ξ, G z ξ⟫ = 1 → ‖ξ‖ ≤ 3 := fun z hz ξ hξ => by
    have hz' : ‖z‖ < 1 / 2 := by rw [mem_closedBall_zero_iff] at hz; linarith
    have h0 := hclose2 0 (by norm_num) z
    rw [norm_iteratedFDeriv_zero] at h0
    have h1 := hclose2 1 (by norm_num) z
    rw [norm_iteratedFDeriv_one] at h1
    exact (unit_bounds_near_tilt haT (a_le_sixth hR haT haTR) hG hδ₀1 hz' h0 h1 hξ).1
  have hNle : ∀ y x' : E3, ‖y‖ = ρ → ‖x'‖ = ρ → x' ≠ y →
      riemDist (closedBall (0 : E3) ρ) (expConformalMetric (tilt aT)) x' y = T →
      ∀ ζ ∈ metricPolarDomain hG hR y U, metricExp hG hR y ζ = x' →
        metricNorm G y ζ ≤ Tmax + 1 := by
    intro y x' hy hx' hxy hdT ζ hζ he
    obtain ⟨hN, -, -⟩ := hfv y (by rw [mem_closedBall_zero_iff, hy]) ζ hζ (by rw [he, hx'])
      (by rw [he]; exact hxy)
    rw [hN, he]
    have := (abs_le.1 (hclose x' hx' y hy)).2
    linarith
  have hup : ∀ y x' : E3, ‖y‖ = ρ → ‖x'‖ = ρ → s₀ ≤ ‖x' - y‖ → x' ≠ y →
      riemDist (closedBall (0 : E3) ρ) (expConformalMetric (tilt aT)) x' y = T →
      SphereUpperPair hG hR U g ρ A' h₀ y x' := by
    intro y x' hy hx' hs hxy hdT ζ hζ he w hw hwn t ht
    have := Hup G hG R hR U g hU hBU hconv hg hgout hGb hΞb y x' hy hx' hs ζ hζ he
      (hNle y x' hy hx' hxy hdT ζ hζ he) w hw hwn t (ht.trans (min_le_left _ _))
    have e : A' * t ^ 2 = A * t ^ 2 + t ^ 2 := by rw [hA'def]; ring
    have := sq_nonneg t
    linarith
  have hlow : ∀ y x' : E3, ‖y‖ = ρ → ‖x'‖ = ρ → s₀ ≤ ‖x' - y‖ →
      SphereTwoSidedPair hG₀ hR U (expConformalMetric (tilt aT)) ρ A₀ h₀ y x' := by
    intro y x' hy hx' hs ζ hζ he w hw hwn t ht
    exact Hlow (y, x') ⟨hy, hx', hs⟩ ζ hζ he w hw hwn t (ht.trans (min_le_right _ _))
  -- margins
  have hMb : ∀ s ∈ Icc (-ρ) ρ, |(tiltProfile aT) s| ≤ M := fun s hs => by
    have := hM s hs; rwa [Real.norm_eq_abs] at this
  have hmarg : ∀ s ∈ Icc (-ρ) ρ,
      mlo ≤ Real.exp (-2 * (tiltProfile aT) s) * Real.exp ((tiltProfile aT) s) * h := by
    intro s hs
    rw [← Real.exp_add,
      show -2 * (tiltProfile aT) s + (tiltProfile aT) s = -(tiltProfile aT) s by ring, hmlo]
    have h1 : Real.exp (-M) ≤ Real.exp (-(tiltProfile aT) s) :=
      Real.exp_le_exp.2 (by linarith [(abs_le.1 (hMb s hs)).2])
    exact mul_le_mul h1 hhmin hhmin0.le (Real.exp_pos _).le
  have hstart : ⟪a, G₀ a θ⟫ ≤ -mlo := by
    have := inner_heightCometric_lineDatum (tiltProfile aT) c x (-h)
    change ⟪a, G₀ a θ⟫ = _ at this
    rw [this]
    have := hmarg (-h) ⟨by linarith, by linarith⟩
    have e : Real.exp (-2 * (tiltProfile aT) (-h)) * Real.exp ((tiltProfile aT) (-h)) * -h =
      -(Real.exp (-2 * (tiltProfile aT) (-h)) * Real.exp ((tiltProfile aT) (-h)) * h) := by ring
    rw [e]; linarith
  have hout : mlo ≤ ⟪a', G₀ a' θ'⟫ := by
    have := inner_heightCometric_lineDatum (tiltProfile aT) c x h
    change ⟪a', G₀ a' θ'⟫ = _ at this
    rw [this]
    exact hmarg h ⟨by linarith, hhρ⟩
  have hKb : ∀ s ∈ Icc (-ρ) ρ, ‖Real.exp ((tiltProfile aT) s) • e0‖ ≤ K := fun s hs => by
    rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hKdef]
    exact Real.exp_le_exp.2 (le_of_abs_le (hMb s hs))
  -- the scale
  set ε := 2 * Real.sqrt (2 * (A' + A₀) * η) / ρ with hεdef
  have hεeq : ε = κ * Real.sqrt η := by
    rw [hεdef, hκdef, Real.sqrt_mul (by positivity) η]; ring
  have hε1 : ε ≤ 1 := by
    rw [hεeq]
    calc κ * Real.sqrt η ≤ κ * (1 / κ) :=
          mul_le_mul_of_nonneg_left (hsη.trans ((min_le_left _ _).trans (min_le_right _ _))) hκ.le
      _ = 1 := by field_simp
  have hsmall : S₁ * ρ * ε ≤ mlo / 2 := by
    rw [hεeq]
    calc S₁ * ρ * (κ * Real.sqrt η) ≤ S₁ * ρ * (κ * (mlo / (2 * S₁ * ρ * κ))) := by
          gcongr; exact hsη.trans (min_le_right _ _)
      _ = mlo / 2 := by field_simp
  have hηh : 2 * η ≤ (A' + A₀) * h₀ ^ 2 := by
    have := hηη₀.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  -- the chord
  have hjoin := Hjoin G hG δ₀ (min_le_left _ _) hclose2
  have hch := norm_metricFlow_sub_le_of_boundaryDist_close hG hG₀ hR hU hρ hfv hfv₀ hGs hη
    hclose (a := a) (θ := θ) ha (hBU haB) hθH hT hin (by rw [hendT]; exact ha')
    (by rw [hendT]; exact hne)
    (A := A') (A₀ := A₀) (h₀ := h₀) (m := mlo) (K := K) (S := S₁) (B := B)
    (by rw [hendT]; exact hup a a' ha ha' (by rw [hsep]; exact hsepK) hne hd₀)
    (by rw [hendT]; exact hup a' a ha' ha (by rw [hsep']; exact hsepK) hne.symm hd₀')
    (by rw [hendT]; exact hlow a a' ha ha' (by rw [hsep]; exact hsepK))
    (by rw [hendT]; exact hlow a' a ha' ha (by rw [hsep']; exact hsepK))
    hmlo0 hstart (by rw [hendT]; exact hout) (hKb (-h) ⟨by linarith, by linarith⟩)
    (by rw [hendT]; exact hKb h ⟨by linarith, hhρ⟩) (hSb a haB) (by rw [hendT]; exact hSb a' ha'B)
    hAA hh₀ hηh hε1 hsmall hjoin
  rw [hendT] at hch
  -- the gauge above the exit
  have hloc : ∀ s, (s ≤ -h ∨ h ≤ s) → G =ᶠ[𝓝 (linePoint c x s)] G₀ := fun s hs =>
    hGK' _ (by
      rw [mem_closedBall_zero_iff, not_le]
      exact hr_of s (by have := sq_le_sq_of_out hpos.le hs; linarith))
  have hg := norm_gaugeMap_sub_le_of_chord hG hR hm hcs hpos.le hbelow hxb
    (fun s hs => hloc s (Or.inl hs.2)) (fun s hs => hloc s (Or.inr hs.1)) hball
    (fun p p₀ s hs => norm_metricFlow_sub_le_of_join hG hR hjoin p p₀ hs) hch
  refine hg.trans ?_
  have hE : L * ε * Real.exp (B * T) + B * η + L * ε ≤
      (L * κ * Real.exp (B * Tmax) + B + L * κ) * Real.sqrt η := by
    rw [hεeq]
    have h1 : Real.exp (B * T) ≤ Real.exp (B * Tmax) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hTT hB)
    have h2 : B * η ≤ B * Real.sqrt η := mul_le_mul_of_nonneg_left hηs hB
    have h3 : L * (κ * Real.sqrt η) * Real.exp (B * T) ≤
        L * (κ * Real.sqrt η) * Real.exp (B * Tmax) := by gcongr
    have e : (L * κ * Real.exp (B * Tmax) + B + L * κ) * Real.sqrt η =
      L * (κ * Real.sqrt η) * Real.exp (B * Tmax) + B * Real.sqrt η + L * (κ * Real.sqrt η) := by
      ring
    rw [e]; linarith
  have hX : Real.exp (B * (gaugeTime (tiltProfile aT) c (x 0) - gaugeTime (tiltProfile aT) c h)) ≤
      Real.exp (B * (gaugeTime (tiltProfile aT) c b - gaugeTime (tiltProfile aT) c 0)) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hB)
    linarith [hmono hxb, hmono hpos.le]
  calc (L * ε * Real.exp (B * T) + B * η + L * ε) *
        Real.exp (B * (gaugeTime (tiltProfile aT) c (x 0) - gaugeTime (tiltProfile aT) c h))
      ≤ ((L * κ * Real.exp (B * Tmax) + B + L * κ) * Real.sqrt η) *
          Real.exp (B * (gaugeTime (tiltProfile aT) c b - gaugeTime (tiltProfile aT) c 0)) := by
        gcongr
    _ = C * Real.sqrt η := by rw [hCdef]; ring

end Lens

/-! ## The distance defect on a larger sphere -/

section Defect

open MathlibExt.Analysis.Scattering.DistanceDefectOuter3D

variable {aT : ℝ}

local notation "G₀" => heightCometric (tiltProfile aT)

lemma expConformalMetric_mulVec_heightCometric_tilt (x v : E3) :
    (expConformalMetric (tilt aT) x).mulVec (G₀ x v).ofLp = v.ofLp :=
  CurvedTomographyVolumeRigidity3D.expConformalMetric_mulVec_conformalCometric (tilt aT) x v

/-- Where `G = G₀`, the metric matrix is `e^{2a x₀} I`. -/
lemma matrix_eq_exp_of_mulVec_tilt {G : E3 → E3 →L[ℝ] E3} {g : AnisoMatR 3}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) {x : E3} (hx : G x = G₀ x) :
    g x = expConformalMetric (tilt aT) x := by
  have h1 : Real.exp (-2 * tilt aT x) • g x = 1 :=
    LocalBoundaryRigidityFlat3D.matrix_eq_one_of_mulVec fun v => by
      have := hg x v
      rw [hx, show G₀ x = Real.exp (-2 * tilt aT x) • ContinuousLinearMap.id ℝ E3 from rfl,
        smul_apply, ContinuousLinearMap.id_apply, WithLp.ofLp_smul,
        Matrix.mulVec_smul] at this
      rw [Matrix.smul_mulVec]; exact this
  have h2 : g x = Real.exp (2 * tilt aT x) • (Real.exp (-2 * tilt aT x) • g x) := by
    rw [smul_smul, ← Real.exp_add, show 2 * tilt aT x + -2 * tilt aT x = 0 by ring,
      Real.exp_zero, one_smul]
  rw [h2, h1]; rfl

variable {R : ℝ} (hR : 0 < R) (haT : 0 ≤ aT) (haTR : aT * (R + 1) ≤ 1 / 6)

include hR haT haTR in
/-- **The distance defect on a larger sphere, tilted background.** `0 ≤ r < ρ < ρΩ < ρ' ≤ R`.
If `G` is simple on `ball 0 ρ'` and equals `g₀⁻¹` off `closedBall 0 r`, and `|d_g - d_{g₀}| ≤ η`
on `∂(ball 0 ρ)`, then `|d_g - d_{g₀}| ≤ η` on `∂(ball 0 ρΩ)`. -/
theorem abs_riemDist_outer_sub_le_tilt {r ρ ρΩ ρ' η : ℝ} (hr : 0 ≤ r)
    (hrρ : r < ρ) (hρρΩ : ρ < ρΩ) (hρΩρ' : ρΩ < ρ') (hρ'R : ρ' ≤ R)
    {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {g : AnisoMatR 3}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (hU : IsMetricSimpleOn hG hR (ball (0 : E3) ρ'))
    (hGK : ∀ z ∉ closedBall (0 : E3) r, G z = G₀ z) (hη : 0 ≤ η)
    (hdist : ∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
      |riemDist (closure (ball (0 : E3) ρ)) g p p' -
        riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric (tilt aT)) p p'| ≤ η) :
    ∀ p ∈ frontier (ball (0 : E3) ρΩ), ∀ p' ∈ frontier (ball (0 : E3) ρΩ),
      |riemDist (closure (ball (0 : E3) ρΩ)) g p p' -
        riemDist (closure (ball (0 : E3) ρΩ)) (expConformalMetric (tilt aT)) p p'| ≤ η := by
  have hρ : 0 < ρ := lt_of_le_of_lt hr hrρ
  have hρΩ : 0 < ρΩ := hρ.trans hρρΩ
  have hρ' : 0 < ρ' := hρΩ.trans hρΩρ'
  set g₀ := expConformalMetric (tilt aT) with hg₀def
  have hG₀ : IsCometric G₀ := isCometric_height (contDiff_tiltProfile aT)
  have hg₀ : ∀ x v, (g₀ x).mulVec (G₀ x v).ofLp = v.ofLp :=
    expConformalMetric_mulVec_heightCometric_tilt
  have hgc := MetricBoundaryDetermination3D.continuous_of_cometric hG hg
  have hg₀c := MetricBoundaryDetermination3D.continuous_of_cometric hG₀ hg₀
  have hU₀ : IsMetricSimpleOn hG₀ hR (ball (0 : E3) ρ') :=
    isMetricSimpleOn_tilt_ball hR haT haTR hρ' hρ'R
  have hconv : IsMetricBallConvex hG hR ρ :=
    isMetricBallConvex_tilt_of_eqOn hR haT haTR hG hrρ.le fun z hz =>
      hGK z (by rw [mem_closedBall_zero_iff, not_le]; exact hz)
  have hconv₀ : IsMetricBallConvex hG₀ hR ρ :=
    isMetricBallConvex_tilt_of_eqOn hR haT haTR hG₀ (r := 0) hρ.le fun _ _ => rfl
  have hΩU : closedBall (0 : E3) ρΩ ⊆ ball (0 : E3) ρ' := closedBall_subset_ball hρΩρ'
  have hmem : ∀ q : E3, ‖q‖ = ρ → q ∈ closedBall (0 : E3) ρ := fun q hq => by
    rw [mem_closedBall_zero_iff, hq]
  have hagree : ∀ x : E3, ρ ≤ ‖x‖ → g x = g₀ x := fun x hx =>
    matrix_eq_exp_of_mulVec_tilt hg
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

end Defect

/-! ## The named distance-defect input, tilt form -/

section DefectInput

/-- **The distance-defect input of the cut-off gauge, tilted background** (the tilt twin of
`DistanceDefectOuter3D.DistanceDefectHyp`, with `hypProfile` replaced by `tiltProfile aT`). -/
def DistanceDefectTilt (aT r ρ ρΩ γ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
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
      ∀ p ∈ frontier (ball (0 : E3) ρΩ), ∀ p' ∈ frontier (ball (0 : E3) ρΩ),
        |riemDist (closure (ball (0 : E3) ρΩ)) g p p' -
          riemDist (closure (ball (0 : E3) ρΩ)) (expConformalMetric (tilt aT)) p p'| ≤ C * η ^ γ

/-- **The distance-defect input holds for the tilt, `γ = 1`, `C = 1`**: for `0 ≤ aT`,
`aT (R + 1) ≤ 1/6`, `0 < r < ρ < ρΩ`, `ρΩ < R`, `ρΩ < 1/2`. Simplicity on a ball
`ball 0 ρ'`, `ρΩ < ρ' < min R (1/2)`, comes from the `δ`-class (`simpleBallHyps_near_tilt`). -/
theorem distanceDefectTilt_tilt {R aT : ℝ} (hR : 0 < R) (haT : 0 ≤ aT)
    (haTR : aT * (R + 1) ≤ 1 / 6) {r ρ ρΩ : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hρρΩ : ρ < ρΩ)
    (hρΩR : ρΩ < R) (hρΩ : ρΩ < 1 / 2) : DistanceDefectTilt aT r ρ ρΩ 1 := by
  set ρ' := (ρΩ + min R (1 / 2)) / 2 with hρ'def
  have hm1 := min_le_left R (1 / 2)
  have hm2 := min_le_right R (1 / 2)
  have hlt : ρΩ < min R (1 / 2) := lt_min hρΩR hρΩ
  have hρΩρ' : ρΩ < ρ' := by rw [hρ'def]; linarith
  have hρ'R : ρ' < R := by rw [hρ'def]; linarith
  have hρ'2 : ρ' < 1 / 2 := by rw [hρ'def]; linarith
  have hrρ' : r < ρ' := by linarith
  obtain ⟨δ₁, hδ₁, hsb⟩ := simpleBallHyps_near_tilt hR haT haTR hr hrρ' hρ'2 hρ'R
  refine ⟨δ₁, hδ₁, 1, zero_le_one,
    fun G hG gL g hgG hlink _ _ hGK hGδ η hη _ hdist => ?_⟩
  have hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp := fun x v => by
    rw [← hlink]
    have := congrArg (fun T : E3 →L[ℝ] E3 => T v) (hgG x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rw [this]
  have hsimple := hsb G hG hGK fun k hk x => hGδ k (by omega) x
  intro p hp p' hp'
  rw [Real.rpow_one, one_mul]
  exact abs_riemDist_outer_sub_le_tilt hR haT haTR hr.le hrρ hρρΩ hρΩρ' hρ'R.le hG hg
    hsimple.simple hGK hη hdist p hp p' hp'

end DefectInput

end MathlibExt.Analysis.Scattering.LensDefectTilt3D

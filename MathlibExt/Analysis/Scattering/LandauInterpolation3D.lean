/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Landau interpolation for the first derivative (BR-STAB-3D, S3a-5)

A `C²` map that is uniformly small, with a bounded second derivative, has a small first
derivative wherever segments of a fixed length fit in its domain. For the cut-off gauge of
boundary-rigidity stability this turns `|Φ - id| ≤ C √η` and a `C²` bound into
`‖D(Φ - id)‖ ≤ C η^{1/4}` on an annulus.

* `norm_sub_sub_fderiv_le_of_segment`: first-order Taylor along a segment in `O`,
  `‖f (x + v) - f x - Df(x) v‖ ≤ M ‖v‖²` when `‖D²f‖ ≤ M` on `O` (constant `M`, not `M/2`).
* `norm_fderiv_le_landau`: if `‖f‖ ≤ e` and `‖D²f‖ ≤ M` on `O` and every segment
  `[x, x + t v]`, `0 ≤ t ≤ s₀`, `‖v‖ = 1`, lies in `O`, then `‖Df(x)‖ ≤ 2e/s + M s`
  for every `0 < s ≤ s₀`.
* `le_two_sqrt_add_of_forall`: the real optimisation `a ≤ 2 √(2 e M) + 4 e / s₀`.
* `norm_fderiv_le_landau_sqrt`, `norm_fderiv_le_landau_sqrt_of_le`: the two resulting bounds.
* `norm_fderiv_le_landau_annulus`: the annulus form, `O ⊇ {ρ < ‖z‖ < R}`, `ρ₁ ≤ ‖x‖ ≤ ρ₂`,
  `s₀ < ρ₁ - ρ`, `ρ₂ + s₀ < R`.
* `norm_fderiv_le_landau_eta`: with `e = C₁ √η`, `M = C₂`, `0 ≤ η ≤ 1`,
  `‖Df(x)‖ ≤ (2 √(2 C₁ C₂) + 4 C₁ / s₀) η^{1/4}`.

Known on paper (Landau 1913, Kolmogorov-type interpolation); no novelty is claimed.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LandauInterpolation3D

open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma norm_sub_le_of_mem_segment' {x v z : E} (hz : z ∈ segment ℝ x (x + v)) :
    ‖z - x‖ ≤ ‖v‖ := by
  rw [segment_eq_image'] at hz
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz
  rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ0]
  nlinarith [norm_nonneg v]

/-- First-order Taylor bound along a segment inside an open set where `‖D²f‖ ≤ M`. -/
theorem norm_sub_sub_fderiv_le_of_segment {f : E → F} {O : Set E} (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 f O) {M : ℝ} (hM : ∀ z ∈ O, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M)
    {x v : E} (hseg : segment ℝ x (x + v) ⊆ O) :
    ‖f (x + v) - f x - fderiv ℝ f x v‖ ≤ M * ‖v‖ ^ 2 := by
  have hxO : x ∈ O := hseg (left_mem_segment ℝ x (x + v))
  have hM0 : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans (hM x hxO)
  have hF1 : ContDiffOn ℝ 1 (fun y => fderiv ℝ f y) O := hf.fderiv_of_isOpen hO (by norm_num)
  have hdf : ∀ z ∈ O, DifferentiableAt ℝ f z := fun z hz =>
    ((hf z hz).contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
  have hddf : ∀ z ∈ O, DifferentiableAt ℝ (fderiv ℝ f) z := fun z hz =>
    ((hF1 z hz).contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
  -- `Df` moves by at most `M ‖v‖` along the segment
  have hlip : ∀ z ∈ segment ℝ x (x + v), ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ M * ‖v‖ := by
    intro z hz
    have h1 := (convex_segment x (x + v)).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => hddf w (hseg hw)) (fun w hw => hM w (hseg hw))
      (left_mem_segment ℝ x (x + v)) hz
    exact h1.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment' hz) hM0)
  have key := (convex_segment x (x + v)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f) (f' := fun z => fderiv ℝ f z) (φ := fderiv ℝ f x)
    (fun z hz => (hdf z (hseg hz)).hasFDerivAt.hasFDerivWithinAt) hlip
    (left_mem_segment ℝ x (x + v)) (right_mem_segment ℝ x (x + v))
  rw [add_sub_cancel_left] at key
  calc _ ≤ M * ‖v‖ * ‖v‖ := key
    _ = M * ‖v‖ ^ 2 := by ring

/-- **Landau interpolation.** If `‖f‖ ≤ e` and `‖D²f‖ ≤ M` on an open `O`, and every unit
segment `[x, x + t v]`, `0 ≤ t ≤ s₀`, lies in `O`, then `‖Df(x)‖ ≤ 2e/s + M s` for every
`0 < s ≤ s₀`. -/
theorem norm_fderiv_le_landau {f : E → F} {O : Set E} (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 f O) {e M s₀ : ℝ} (he : ∀ z ∈ O, ‖f z‖ ≤ e)
    (hM : ∀ z ∈ O, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M) {x : E} (hx : x ∈ O)
    (hseg : ∀ u : E, ‖u‖ = 1 → ∀ t ∈ Icc (0 : ℝ) s₀, x + t • u ∈ O)
    {s : ℝ} (hs : 0 < s) (hss : s ≤ s₀) :
    ‖fderiv ℝ f x‖ ≤ 2 * e / s + M * s := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans (he x hx)
  have hM0 : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans (hM x hx)
  set C := 2 * e / s + M * s with hC
  have hC0 : 0 ≤ C := by positivity
  -- the bound on unit vectors
  have hunit : ∀ u : E, ‖u‖ = 1 → ‖fderiv ℝ f x u‖ ≤ C := by
    intro u hu
    have hsegO : segment ℝ x (x + s • u) ⊆ O := by
      intro z hz
      rw [segment_eq_image'] at hz
      obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz
      change x + θ • (x + s • u - x) ∈ O
      rw [add_sub_cancel_left, smul_smul]
      exact hseg u hu (θ * s) ⟨by positivity, by nlinarith⟩
    have hT := norm_sub_sub_fderiv_le_of_segment hO hf hM hsegO
    have hxs : x + s • u ∈ O := hsegO (right_mem_segment ℝ x (x + s • u))
    have hnsu : ‖s • u‖ = s := by rw [norm_smul, hu, Real.norm_eq_abs, abs_of_pos hs, mul_one]
    rw [hnsu] at hT
    have hsD : s * ‖fderiv ℝ f x u‖ ≤ 2 * e + M * s ^ 2 := by
      have : fderiv ℝ f x (s • u) =
          -(f (x + s • u) - f x - fderiv ℝ f x (s • u)) + f (x + s • u) - f x := by abel
      have h2 : ‖fderiv ℝ f x (s • u)‖ ≤ M * s ^ 2 + e + e := by
        rw [this]
        calc _ ≤ ‖-(f (x + s • u) - f x - fderiv ℝ f x (s • u)) + f (x + s • u)‖ + ‖f x‖ :=
              norm_sub_le _ _
          _ ≤ ‖f (x + s • u) - f x - fderiv ℝ f x (s • u)‖ + ‖f (x + s • u)‖ + ‖f x‖ := by
              gcongr; exact (norm_add_le _ _).trans (by rw [norm_neg])
          _ ≤ M * s ^ 2 + e + e := by gcongr <;> [exact he _ hxs; exact he _ hx]
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h2
      linarith
    rw [hC, div_add' _ _ _ hs.ne', le_div_iff₀ hs]
    nlinarith
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 (fun w => ?_)
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hu : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
    have h := hunit _ hu
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hw0] at h
    linarith

/-- The real optimisation behind Landau's inequality: from `a ≤ 2e/s + M s` for every
`0 < s ≤ s₀`, `a ≤ 2 √(2 e M) + 4 e / s₀` (case `e, M > 0`). -/
lemma le_two_sqrt_add_of_forall_pos {a e M s₀ : ℝ} (he : 0 < e) (hM : 0 < M) (hs₀ : 0 < s₀)
    (h : ∀ s, 0 < s → s ≤ s₀ → a ≤ 2 * e / s + M * s) :
    a ≤ 2 * Real.sqrt (2 * e * M) + 4 * e / s₀ := by
  set r := Real.sqrt (2 * e * M) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = 2 * e * M := Real.sq_sqrt (by positivity)
  have h4 : 0 ≤ 4 * e / s₀ := by positivity
  by_cases hcase : 2 * e ≤ M * s₀ ^ 2
  · -- optimal `s = r / M`
    have hsle : r / M ≤ s₀ := by
      rw [div_le_iff₀ hM]
      have : r ≤ Real.sqrt ((s₀ * M) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (by positivity)] at this
    have := h (r / M) (by positivity) hsle
    have hval : 2 * e / (r / M) + M * (r / M) = 2 * r := by
      field_simp
      nlinarith
    linarith
  · -- `s = s₀`: then `M s₀ < 2 e / s₀`
    push Not at hcase
    have := h s₀ hs₀ le_rfl
    have hMs : M * s₀ ≤ 2 * e / s₀ := by
      rw [le_div_iff₀ hs₀]; nlinarith
    have : 2 * e / s₀ + 2 * e / s₀ = 4 * e / s₀ := by ring
    linarith

/-- The real optimisation with `e, M ≥ 0` (the degenerate cases by a limit). -/
lemma le_two_sqrt_add_of_forall {a e M s₀ : ℝ} (he : 0 ≤ e) (hM : 0 ≤ M) (hs₀ : 0 < s₀)
    (h : ∀ s, 0 < s → s ≤ s₀ → a ≤ 2 * e / s + M * s) :
    a ≤ 2 * Real.sqrt (2 * e * M) + 4 * e / s₀ := by
  have hδ : ∀ δ : ℝ, 0 < δ →
      a ≤ 2 * Real.sqrt (2 * (e + δ) * (M + δ)) + 4 * (e + δ) / s₀ := by
    intro δ hδ
    refine le_two_sqrt_add_of_forall_pos (by linarith) (by linarith) hs₀ (fun s hs hss => ?_)
    refine (h s hs hss).trans ?_
    have : 2 * e / s ≤ 2 * (e + δ) / s := by gcongr; linarith
    nlinarith
  have hcont : Continuous fun δ : ℝ =>
      2 * Real.sqrt (2 * (e + δ) * (M + δ)) + 4 * (e + δ) / s₀ := by fun_prop
  have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [add_zero] at ht
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun δ hδ' => hδ δ hδ')

/-- **Landau, optimised.** `‖Df(x)‖ ≤ 2 √(2 e M) + 4 e / s₀`. -/
theorem norm_fderiv_le_landau_sqrt {f : E → F} {O : Set E} (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 f O) {e M s₀ : ℝ} (he : ∀ z ∈ O, ‖f z‖ ≤ e)
    (hM : ∀ z ∈ O, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M) (hs₀ : 0 < s₀) {x : E} (hx : x ∈ O)
    (hseg : ∀ u : E, ‖u‖ = 1 → ∀ t ∈ Icc (0 : ℝ) s₀, x + t • u ∈ O) :
    ‖fderiv ℝ f x‖ ≤ 2 * Real.sqrt (2 * e * M) + 4 * e / s₀ :=
  le_two_sqrt_add_of_forall ((norm_nonneg _).trans (he x hx))
    ((ContinuousLinearMap.opNorm_nonneg _).trans (hM x hx)) hs₀
    (fun _ hs hss => norm_fderiv_le_landau hO hf he hM hx hseg hs hss)

/-- **Landau, long segments.** When `2 e ≤ M s₀²`, `‖Df(x)‖ ≤ 2 √(2 e M)`. -/
theorem norm_fderiv_le_landau_sqrt_of_le {f : E → F} {O : Set E} (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 f O) {e M s₀ : ℝ} (he : ∀ z ∈ O, ‖f z‖ ≤ e)
    (hM : ∀ z ∈ O, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M) (hs₀ : 0 < s₀) (hlong : 2 * e ≤ M * s₀ ^ 2)
    {x : E} (hx : x ∈ O)
    (hseg : ∀ u : E, ‖u‖ = 1 → ∀ t ∈ Icc (0 : ℝ) s₀, x + t • u ∈ O) :
    ‖fderiv ℝ f x‖ ≤ 2 * Real.sqrt (2 * e * M) := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans (he x hx)
  have hM0 : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans (hM x hx)
  rcases hM0.eq_or_lt with hM0 | hMpos
  · -- `M = 0` forces `e = 0`; then `‖Df x‖ ≤ 2e/s + 0` for all `s ≤ s₀`, so `‖Df x‖ ≤ 0`
    subst hM0
    have he' : e = 0 := by nlinarith
    subst he'
    have := norm_fderiv_le_landau hO hf he hM hx hseg hs₀ le_rfl
    simpa using this
  rcases he0.eq_or_lt with he0 | hepos
  · -- `e = 0`: `‖Df x‖ ≤ M s` for every small `s > 0`
    subst he0
    simp only [mul_zero, zero_mul, Real.sqrt_zero]
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    set s := min s₀ (ε / (2 * M))
    have hs : 0 < s := lt_min hs₀ (by positivity)
    have h := norm_fderiv_le_landau hO hf he hM hx hseg hs (min_le_left _ _)
    have : M * s ≤ ε / 2 := by
      calc M * s ≤ M * (ε / (2 * M)) := by gcongr; exact min_le_right _ _
        _ = ε / 2 := by field_simp
    simp only [mul_zero, zero_div, zero_add] at h
    linarith
  · set r := Real.sqrt (2 * e * M) with hr
    have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr2 : r ^ 2 = 2 * e * M := Real.sq_sqrt (by positivity)
    have hsle : r / M ≤ s₀ := by
      rw [div_le_iff₀ hMpos]
      have : r ≤ Real.sqrt ((s₀ * M) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (by positivity)] at this
    have := norm_fderiv_le_landau hO hf he hM hx hseg (s := r / M) (by positivity) hsle
    have hval : 2 * e / (r / M) + M * (r / M) = 2 * r := by
      field_simp
      nlinarith
    linarith

/-- **Annulus form.** If `O ⊇ {ρ < ‖z‖ < R}` and `s₀ < ρ₁ - ρ`, `ρ₂ + s₀ < R`, then on
`ρ₁ ≤ ‖x‖ ≤ ρ₂`, `‖Df(x)‖ ≤ 2 √(2 e M) + 4 e / s₀`. -/
theorem norm_fderiv_le_landau_annulus {f : E → F} {O : Set E} (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 f O) {e M ρ ρ₁ ρ₂ R s₀ : ℝ}
    (hannO : {z : E | ρ < ‖z‖ ∧ ‖z‖ < R} ⊆ O) (he : ∀ z ∈ O, ‖f z‖ ≤ e)
    (hM : ∀ z ∈ O, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M) (hs₀ : 0 < s₀) (hρ₁ : s₀ < ρ₁ - ρ)
    (hR : ρ₂ + s₀ < R) {x : E} (hx₁ : ρ₁ ≤ ‖x‖) (hx₂ : ‖x‖ ≤ ρ₂) :
    ‖fderiv ℝ f x‖ ≤ 2 * Real.sqrt (2 * e * M) + 4 * e / s₀ := by
  have hseg : ∀ u : E, ‖u‖ = 1 → ∀ t ∈ Icc (0 : ℝ) s₀, x + t • u ∈ O := by
    intro u hu t ⟨ht0, hts⟩
    have htu : ‖t • u‖ = t := by rw [norm_smul, hu, Real.norm_eq_abs, abs_of_nonneg ht0, mul_one]
    apply hannO
    constructor
    · have := norm_sub_norm_le x (-(t • u))
      rw [sub_neg_eq_add, norm_neg, htu] at this
      linarith
    · have := norm_add_le x (t • u)
      rw [htu] at this
      linarith
  have hx : x ∈ O := hannO ⟨by linarith, by linarith⟩
  exact norm_fderiv_le_landau_sqrt hO hf he hM hs₀ hx hseg

/-- **The `η^{1/4}` form (S3a-5).** With `‖f‖ ≤ C₁ √η`, `‖D²f‖ ≤ C₂`, `0 ≤ η ≤ 1`:
`‖Df(x)‖ ≤ (2 √(2 C₁ C₂) + 4 C₁ / s₀) η^{1/4}` wherever unit segments of length `s₀` fit. -/
theorem norm_fderiv_le_landau_eta {f : E → F} {O : Set E} (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 f O) {C₁ C₂ η s₀ : ℝ} (hC₁ : 0 ≤ C₁) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (he : ∀ z ∈ O, ‖f z‖ ≤ C₁ * Real.sqrt η)
    (hM : ∀ z ∈ O, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C₂) (hs₀ : 0 < s₀) {x : E} (hx : x ∈ O)
    (hseg : ∀ u : E, ‖u‖ = 1 → ∀ t ∈ Icc (0 : ℝ) s₀, x + t • u ∈ O) :
    ‖fderiv ℝ f x‖ ≤ (2 * Real.sqrt (2 * C₁ * C₂) + 4 * C₁ / s₀) * η ^ (1 / 4 : ℝ) := by
  have hC₂ : 0 ≤ C₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hM x hx)
  have h := norm_fderiv_le_landau_sqrt hO hf he hM hs₀ hx hseg
  set q := η ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg hη0 _
  have hq1 : q ≤ 1 := Real.rpow_le_one hη0 hη1 (by norm_num)
  have hsq : Real.sqrt η = q ^ 2 := by
    rw [Real.sqrt_eq_rpow, hq, ← Real.rpow_natCast, ← Real.rpow_mul hη0]; norm_num
  rw [hsq] at h
  have h1 : Real.sqrt (2 * (C₁ * q ^ 2) * C₂) = Real.sqrt (2 * C₁ * C₂) * q := by
    rw [show 2 * (C₁ * q ^ 2) * C₂ = (2 * C₁ * C₂) * q ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hq0]
  rw [h1] at h
  have h2 : 4 * (C₁ * q ^ 2) / s₀ ≤ 4 * C₁ / s₀ * q := by
    have hq2 : C₁ * q ^ 2 ≤ C₁ * q := mul_le_mul_of_nonneg_left (by nlinarith) hC₁
    calc 4 * (C₁ * q ^ 2) / s₀ ≤ 4 * (C₁ * q) / s₀ := by gcongr
      _ = 4 * C₁ / s₀ * q := by ring
  nlinarith

end MathlibExt.Analysis.Scattering.LandauInterpolation3D

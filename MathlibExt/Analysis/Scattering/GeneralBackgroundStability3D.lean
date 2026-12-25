/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HolderRayStability3D
public import MathlibExt.Analysis.Scattering.CurvedPestovStability3D

/-!
# Hölder stability near a general background with an s-injective ray transform
# (BR-LOCAL-STAB-3D, rung G1)

`HolderRayStability3D.exists_gauge_holder_of_ray_bounds` (rung S1 of #1338) proves the analytic core
of Hölder stability for boundary rigidity, `|f| ≤ C η^{1/10}` from `-η ≤ I f ≤ C₀ M² + η`, for a
conformal background `e^{2μ}δ` with `μ = μ(x₀)` and **non-positive curvature**. The curvature
sign is used once: to get the stability estimate of the linearised problem (Pestov identity).
Stefanov and Uhlmann (Duke 2004; JAMS 2005, Thm 5) take instead the hypothesis that the ray
transform `I_{g₀}` is **s-injective**, in the form of a stability estimate for the solenoidal part.

This file isolates that input as two named hypotheses and proves the Hölder core from them, with no
curvature assumption:

* `TensorStabilityEstimate`: s-injectivity with stability. Every compactly supported symmetric
  `f` is `d^s W + (remainder)`, `W = 0` on `∂Ω`, with the weighted `L²` norm of the remainder
  bounded by `C ‖(I f, ∇_s I f)‖²_{L²}`. This is the linear input of Stefanov–Uhlmann.
* `GaugeStabilityEstimate`: the same estimate for `f` itself in semigeodesic gauge `f(∂₀, ·) = 0`.

Results:
* `gaugeStabilityEstimate_of_tensor`: the gauge step. `TensorStabilityEstimate` gives
  `GaugeStabilityEstimate` whenever the vertical lines are geodesics (`∂ᵢ μ = 0` for `i ≠ 0`). No
  curvature sign.
* `tensorStabilityEstimate_of_curvForm_nonpos`: the Pestov route, for `K ≤ 0`.
* `exists_gauge_holder_of_gauge_stability` and `exists_gauge_holder_of_tensor_stability`: the
  Hölder core of S1 from the named hypothesis instead of `K ≤ 0`.
* `tensorStabilityEstimate_tilt`, `exists_gauge_holder_tilt`: a named background that is **not**
  hyperbolic and not flat, `g₀ = e^{2a x₀}δ` with `0 < a`, `a (R + 1) ≤ 1/6`, on a ball. Here the
  hypothesis is proved.
* `curvForm_tilt_e0_e1`, `curvForm_tilt_e1_e2`, `not_constantCurvature_tilt`: the sectional
  curvatures of `e^{2a x₀}δ` are `0` on the plane `(∂₀, ∂₁)` and `-a² e^{-2a x₀}` on `(∂₁, ∂₂)`,
  so it has no constant curvature at any point (`curvForm_hyp_eq`: the hyperbolic background has
  `-1`).

On paper: Stefanov–Uhlmann, Duke 123 (2004) and JAMS 18 (2005) Thm 5. This is a step toward a
first Lean formalization, not new mathematics.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.GeneralBackgroundStability3D

open Real Metric Set Filter MeasureTheory
open scoped _root_.Topology NNReal ENNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D (band)
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (ConvexFoliation tilt contDiff_tilt
  convexFoliation_tilt fderiv_tilt)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
open MathlibExt.Analysis.Scattering.CurvedPestovStability3D (rayTensor homExt dirMap
  exists_tensor_stability)
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (sphereLift sphMeas curvForm)
open MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D (symDeriv)
open MathlibExt.Analysis.Scattering.CurvedGaugeRigidity3D (pd exists_gauge_bound pd_tilt)
open MathlibExt.Analysis.Scattering.CurvedRayAverage3D
open MathlibExt.Analysis.Scattering.CurvedRaySmall3D
open MathlibExt.Analysis.Scattering.LocalGaugeRigidity3D
open MathlibExt.Analysis.Scattering.QuadraticRayRigidity3D (one_le_of_logConvex_sixteen)
open MathlibExt.Analysis.Scattering.HolderRayStability3D (exists_fderiv_ray_sq_le_shift)

noncomputable section

local notation "P3" => ConformalGeodesicFlow3D.Phase 3
local notation "E3" => ConformalGeodesicFlow3D.Ed 3

section Hyp

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- **s-injectivity of the ray transform of `e^{2μ}δ`, with its stability estimate**, for symmetric
tensors supported in `K ⊆ Ω`: `f = d^s W + r` with `W = 0` on `∂Ω` and
`∫_Ω e^{-μ} |r|² ≤ C ∫_Ω ∫_{S²} (I f)² + |∇_s I f|²`. -/
def TensorStabilityEstimate (Ω K : Set E3) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
    (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) →
    ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧ (∀ k, ∀ x ∈ frontier Ω, W k x = 0) ∧
      ∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, (f i j x - symDeriv μ W i j x) ^ 2 ≤
        C * ∫ x in Ω, ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
          ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas

/-- **Stability of the ray transform in semigeodesic gauge** `f(∂₀, ·) = 0`, for symmetric tensors
supported in `K ⊆ Ω` with derivatives up to order two at most `M`. -/
def GaugeStabilityEstimate (Ω K : Set E3) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
    (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ j x, f 0 j x = 0) →
    ∀ M : ℝ, 0 ≤ M → (∀ i j x, |f i j x| ≤ M) → (∀ a i j x, |pd a (f i j) x| ≤ M) →
    (∀ a b i j x, |pd a (pd b (f i j)) x| ≤ M) →
      (∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2) ^ 2 ≤
        C * M ^ 2 * ∫ x in Ω, ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
          ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas

/-- **The Pestov route**: non-positive curvature, a convex foliation and a strictly convex boundary
give `TensorStabilityEstimate` (`CurvedPestovStability3D.exists_tensor_stability`). -/
theorem tensorStabilityEstimate_of_curvForm_nonpos
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h) {Ω : Set E3}
    (hΩ : Ω = {x | h x < 0}) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) {K : Set E3} (hKc : IsCompact K) (hKΩ : K ⊆ Ω) :
    TensorStabilityEstimate hμ hR Ω K :=
  exists_tensor_stability hμ hR hK hh hfol hΩ hΩc hΩR hsc hKc hKΩ

/-- **The gauge step, any curvature.** If the vertical lines are geodesics (`∂ᵢ μ = 0`, `i ≠ 0`),
s-injectivity with stability gives the estimate in semigeodesic gauge. -/
theorem gaugeStabilityEstimate_of_tensor (hμ1 : ∀ i, i ≠ 0 → ∀ x, pd i μ x = 0) {Ω : Set E3}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R) {K : Set E3} (hKΩ : K ⊆ Ω)
    (hts : TensorStabilityEstimate hμ hR Ω K) : GaugeStabilityEstimate hμ hR Ω K := by
  have hμ3 : ContDiff ℝ 3 μ := by
    exact_mod_cast hμ.of_le (m := ((3 : ℕ) : WithTop ℕ∞)) (WithTop.coe_le_coe.2 le_top)
  obtain ⟨C₁, hC₁, h1⟩ := hts
  obtain ⟨C₂, hC₂, h2⟩ := exists_gauge_bound hμ3 hμ1 hR hΩo hΩc hΩR
  refine ⟨C₂ * C₁, mul_nonneg hC₂ hC₁, fun f hf hfs hfK hfg M hM b0 b1 b2 => ?_⟩
  obtain ⟨W, hW, hWb, hWf⟩ := h1 f hf hfs hfK
  have hf0 : ∀ i j x, R < ‖x‖ → f i j x = 0 := fun i j x hx => by
    by_contra hne
    have : ‖x‖ ≤ R := by simpa using hΩR (hKΩ (hfK i j x hne))
    linarith
  refine (h2 f hf hfs hf0 hfg M hM b0 b1 b2 W hW hWb).trans ?_
  calc _ ≤ C₂ * M ^ 2 * _ := mul_le_mul_of_nonneg_left hWf (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
-- the proof is the S1 chain of estimates with the stability input taken as a hypothesis
/-- **Hölder stability from two-sided ray bounds, general background.** The statement of
`HolderRayStability3D.exists_gauge_holder_of_ray_bounds` with the curvature sign and `∂ᵢ μ = 0`
replaced by the single named input `GaugeStabilityEstimate`. The convex foliation and the strictly
convex boundary stay: they give the exit time and the Glaeser bound. -/
theorem exists_gauge_holder_of_gauge_stability
    {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h) {Ω : Set E3}
    (hΩ : Ω = {x | h x < 0}) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) {K : Set E3} (hKc : IsCompact K) (hKΩ : K ⊆ Ω)
    (hgs : GaugeStabilityEstimate hμ hR Ω K) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ,
      (∀ i j, ContDiff ℝ 16 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ j x, f 0 j x = 0) →
      (∀ i j x, ‖iteratedFDeriv ℝ 16 (f i j) x‖ ≤ ε) → ∀ η : ℝ, 0 ≤ η →
      (∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → -η ≤ rayTensor hμ hR f x s) →
      (∀ M : ℝ, 0 ≤ M → (∀ i j, ∀ m : ℕ, m ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) →
        ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → rayTensor hμ hR f x s ≤ C₀ * M ^ 2 + η) →
        ∀ i j x, |f i j x| ≤ C * η ^ (1 / 10 : ℝ) := by
  have hΩo : IsOpen Ω := by rw [hΩ]; exact isOpen_lt hh.continuous continuous_const
  have hΩfin : volume Ω ≠ ⊤ := ((measure_mono hΩR).trans_lt measure_closedBall_lt_top).ne
  obtain ⟨C₁, hC₁, hst⟩ := hgs
  obtain ⟨C₂, hC₂, hgl⟩ := exists_fderiv_ray_sq_le_shift hμ hR hh hfol hΩ hΩR hsc hKΩ
  have hμc := hμ.continuous
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
    hμc.continuousOn
  set D := 2 * R + 1 with hD
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 ≤ D := by linarith
  set m := Real.exp (-B) with hm
  have hm0 : 0 < m := Real.exp_pos _
  set v := volume.real (ball (0 : E3) 1) with hv
  have hv0 : 0 < v := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set V := volume.real Ω * sphMeas.real univ with hV
  have hV0 : 0 ≤ V := by positivity
  set c := (32 / (m * v)) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set A := c * (C₁ * V * (2 * (2 * C₂ * C₀)) * (D ^ 2) ^ 5) with hA
  have hA0 : 0 ≤ A := by positivity
  set S := 8 ^ 10 * 8 ^ 105 * A * 9 + 1 with hS
  have hS0 : 0 < S := by positivity
  set ε := S⁻¹ / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hεS : ε * S < 1 := by rw [hε]; field_simp; norm_num
  set Λ := D ^ 16 * (9 * ε) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set Λ' := D ^ 2 * Λ with hΛ'
  have hΛ'0 : 0 ≤ Λ' := by positivity
  set Kη := 3 * C₂ * Λ' + C₀ * Λ' ^ 2 + 1 with hKη
  have hKη0 : 0 ≤ Kη := by positivity
  set P := c * (C₁ * V * (2 * Kη) * (D ^ 2) ^ 2) * Λ ^ 8 with hP
  have hP0 : 0 ≤ P := by positivity
  set Cf := max (P ^ (1 / 10 : ℝ)) Λ with hCf
  have hCf0 : 0 ≤ Cf := hΛ0.trans (le_max_right _ _)
  refine ⟨ε, hε0, Cf, hCf0, fun f hf hfs hfK hfg hf9 η hη hlo hup => ?_⟩
  have hηr : 0 ≤ η ^ (1 / 10 : ℝ) := Real.rpow_nonneg hη _
  by_cases hz : ∀ i j x, f i j x = 0
  · intro i j x; rw [hz i j x, abs_zero]; exact mul_nonneg hCf0 hηr
  push Not at hz
  obtain ⟨i₀, j₀, x₁, hx₁⟩ := hz
  -- one vector-valued map
  set F : E3 → (Fin 3 → Fin 3 → ℝ) := fun x i j => f i j x with hF
  have hFc : ContDiff ℝ (16 : ℕ) F := contDiff_pi.2 fun i => contDiff_pi.2 fun j => by
    exact_mod_cast hf i j
  have hFK : ∀ x, F x ≠ 0 → x ∈ K := fun x hx => by
    by_contra hxK
    refine hx (funext fun i => funext fun j => ?_)
    by_contra h0; exact hxK (hfK i j x h0)
  have hts : tsupport F ⊆ K := closure_minimal (fun x hx => hFK x hx) hKc.isClosed
  have hFcs : HasCompactSupport F := hKc.of_isClosed_subset (isClosed_tsupport F) hts
  have htsR : tsupport F ⊆ closedBall 0 R := hts.trans (hKΩ.trans hΩR)
  have hex : ∀ j : ℕ, ∃ x₀, j ≤ 16 → ∀ x, ‖iteratedFDeriv ℝ j F x‖ ≤ ‖iteratedFDeriv ℝ j F x₀‖ :=
    fun j => by
      by_cases hj : j ≤ 16
      · obtain ⟨x₀, h0⟩ := exists_max_iteratedFDeriv hFc hFcs hj
        exact ⟨x₀, fun _ => h0⟩
      · exact ⟨0, fun h0 => absurd h0 hj⟩
  choose X hX using hex
  set N : ℕ → ℝ := fun j => ‖iteratedFDeriv ℝ j F (X j)‖ with hN
  have hNs : ∀ j < 16, N j ≤ D * N (j + 1) := fun j hj =>
    iteratedFDeriv_le_succ hFc hR htsR hj (hX (j + 1) hj) _
  have hN0 : 0 < N 0 := by
    refine lt_of_lt_of_le (norm_pos_iff.2 fun h0 => hx₁ ?_) (hX 0 (by norm_num) x₁)
    have h1 : ‖F x₁‖ = 0 := by rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ), h0, norm_zero]
    exact congrFun (congrFun (norm_eq_zero.1 h1) i₀) j₀
  have hNp : ∀ j ≤ 16, 0 < N j := by
    intro j
    induction j with
    | zero => intro _; exact hN0
    | succ j ih =>
      intro hj
      exact pos_of_mul_pos_right ((ih (by omega)).trans_le (hNs j hj)) (by positivity)
  have hNc : ∀ j ≤ 14, N (j + 1) ^ 2 ≤ 8 * N j * N (j + 2) := fun j hj =>
    sq_iteratedFDeriv_le hFc (by omega) (hX j (by omega)) (hNp (j + 2) (by omega))
      (hX (j + 2) (by omega)) _
  -- components
  have hcomp : ∀ i j, ∀ k ≤ 16, ∀ x, ‖iteratedFDeriv ℝ k (f i j) x‖ ≤ N k := fun i j k hk x => by
    set L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) i) with hL
    have hL1 : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      rw [one_mul]; exact (norm_le_pi_norm (w i) j).trans (norm_le_pi_norm w i)
    have h1 := L.norm_iteratedFDeriv_comp_left (x := x) hFc.contDiffAt
      (by exact_mod_cast hk : ((k : ℕ) : WithTop ℕ∞) ≤ (16 : ℕ))
    have h2 : (L ∘ F) = f i j := rfl
    rw [h2] at h1
    exact h1.trans ((mul_le_of_le_one_left (norm_nonneg _) hL1).trans (hX k hk x))
  have hN9 : N 16 ≤ 9 * ε := by
    set E : Fin 3 → Fin 3 → ℝ →L[ℝ] (Fin 3 → Fin 3 → ℝ) := fun i j =>
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => Fin 3 → ℝ) i).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) j) with hE
    have hE1 : ∀ i j, ‖E i j‖ ≤ 1 := fun i j =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by
        simp [hE, Pi.norm_single]
    have hsum : F = fun x => ∑ p : Fin 3 × Fin 3, (E p.1 p.2 ∘ f p.1 p.2) x := by
      funext x a b
      simp only [Finset.sum_apply, Function.comp_apply, hE, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.single_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp [hF]
      · intro j _ hj; simp [hj.symm]
      · simp
      · intro i _ hi; simp [hi.symm]
      · simp
    have hcd : ∀ p : Fin 3 × Fin 3, ContDiff ℝ (16 : ℕ) (E p.1 p.2 ∘ f p.1 p.2) := fun p =>
      (E p.1 p.2).contDiff.comp (by exact_mod_cast hf p.1 p.2)
    simp only [hN]
    rw [hsum, iteratedFDeriv_sum fun p _ => hcd p]
    simp only [Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ε fun p _ => ?_).trans (by simp)
    refine ((E p.1 p.2).norm_iteratedFDeriv_comp_left (n := (16 : ℕ))
      (by exact_mod_cast (hf p.1 p.2).contDiffAt) le_rfl).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (hE1 _ _)).trans (hf9 _ _ _)
  -- the comparison hypotheses
  have hN02 : N 0 ≤ D ^ 2 * N 2 := by
    have a := hNs 0 (by norm_num); have b := hNs 1 (by norm_num)
    calc N 0 ≤ D * N 1 := a
      _ ≤ D * (D * N 2) := mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by ring
  have hN12 : N 1 ≤ D ^ 2 * N 2 := by
    refine (hNs 1 (by norm_num)).trans (mul_le_mul_of_nonneg_right ?_ (hNp 2 (by norm_num)).le)
    exact le_self_pow₀ hD1 (by norm_num)
  have hN22 : N 2 ≤ D ^ 2 * N 2 :=
    le_mul_of_one_le_left (hNp 2 (by norm_num)).le (one_le_pow₀ hD1)
  have hBμ : ∀ x ∈ Ω, |μ x| ≤ B := fun x hx => hB x (hΩR hx)
  have hM0 : 0 ≤ D ^ 2 * N 2 := by have := hNp 2 (by norm_num); positivity
  have hfM : ∀ i j, ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ k (f i j) x‖ ≤ D ^ 2 * N 2 :=
    fun i j k hk x => (hcomp i j k (by omega) x).trans (by
      interval_cases k
      · exact hN02
      · exact hN12
      · exact hN22)
  have hf2 : ∀ i j, ContDiff ℝ 2 (f i j) := fun i j => (hf i j).of_le (by norm_num)
  -- the lower bound for the mass
  have hfc : ∀ i j, Continuous (f i j) := fun i j => (hf i j).continuous
  have hw : ∀ x ∈ Ω, m * ‖F x‖ ^ 2 ≤ Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2 := fun x hx => by
    refine mul_le_mul (Real.exp_le_exp.2 (by linarith [(abs_le.1 (hBμ x hx)).2])) ?_
      (sq_nonneg _) (Real.exp_pos _).le
    have h1 : ‖F x‖ ≤ √(∑ i, ∑ j, f i j x ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
      rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      exact (Finset.single_le_sum (f := fun j => f i j x ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, f i j x ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    calc ‖F x‖ ^ 2 ≤ √(∑ i, ∑ j, f i j x ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hwc : Continuous fun x => Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2 := by fun_prop
  have hN0F : N 0 = ‖F (X 0)‖ := norm_iteratedFDeriv_zero
  have hmass := height_pow_five_le (hFc.of_le (by norm_num))
    (fun x hx => hKΩ (hFK x hx)) (hNp 1 (by norm_num))
    (fun x => by rw [← norm_iteratedFDeriv_one]; exact hX 1 (by norm_num) x) hm0 hw
    (fun x => by positivity)
    ((hwc.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hΩR)
    (x₀ := X 0) (by rw [← hN0F]; exact hN0)
  rw [← hN0F] at hmass
  -- a priori bounds from the sixteenth derivatives
  have hdown : ∀ k ≤ 16, N (16 - k) ≤ D ^ k * N 16 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have e : 16 - k = (16 - (k + 1)) + 1 := by omega
      have h1 := hNs (16 - (k + 1)) (by omega)
      rw [← e] at h1
      calc N (16 - (k + 1)) ≤ D * N (16 - k) := h1
        _ ≤ D * (D ^ k * N 16) := mul_le_mul_of_nonneg_left (ih (by omega)) hD0
        _ = D ^ (k + 1) * N 16 := by ring
  have hNΛ : ∀ j ≤ 16, N j ≤ Λ := fun j hj => by
    have h1 := hdown (16 - j) (by omega)
    rw [show 16 - (16 - j) = j by omega] at h1
    refine h1.trans ?_
    have hN16 := (hNp 16 le_rfl).le
    calc D ^ (16 - j) * N 16 ≤ D ^ 16 * N 16 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD1 (by omega)) hN16
      _ ≤ D ^ 16 * (9 * ε) := mul_le_mul_of_nonneg_left hN9 (by positivity)
  have hfN0 : ∀ i j x, |f i j x| ≤ N 0 := fun i j x => by
    have := hcomp i j 0 (by norm_num) x
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  -- large `η`: the a priori bound suffices
  rcases le_or_gt 1 η with hη1 | hη1
  · intro i j x
    have h1 : 1 ≤ η ^ (1 / 10 : ℝ) := Real.one_le_rpow hη1 (by norm_num)
    calc |f i j x| ≤ N 0 := hfN0 i j x
      _ ≤ Λ := hNΛ 0 (by norm_num)
      _ ≤ Cf := le_max_right _ _
      _ ≤ Cf * η ^ (1 / 10 : ℝ) := le_mul_of_one_le_right hCf0 h1
  -- small `η`: the ray energy
  set M := D ^ 2 * N 2 with hMd
  have hMΛ : M ≤ Λ' := mul_le_mul_of_nonneg_left (hNΛ 2 (by norm_num)) (by positivity)
  have hC₂M : 0 ≤ C₂ * M := mul_nonneg hC₂ hM0
  have hC₀M : 0 ≤ C₀ * M ^ 2 := by positivity
  set bnd := 2 * C₂ * C₀ * M ^ 3 + η * Kη with hbnd
  have hpt : ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → rayTensor hμ hR f x s ^ 2 +
      ‖fderiv ℝ (rayTensor hμ hR f x) s‖ ^ 2 ≤ bnd := fun x hx s hs => by
    obtain ⟨hI1, hI2⟩ := hgl f hf2 hfK M hM0 hfM η hlo x hx s hs
    have hI0 := hlo x hx s hs
    have hIu := hup M hM0 hfM x hx s hs
    set I := rayTensor hμ hR f x s
    have a1 : |I| ≤ C₂ * M + η := abs_le.2 ⟨by linarith, by linarith⟩
    have a2 : |I| ≤ C₀ * M ^ 2 + η := abs_le.2 ⟨by linarith, hIu⟩
    have q1 : I ^ 2 ≤ (C₂ * M + η) * (C₀ * M ^ 2 + η) := by
      rw [← sq_abs, sq]; exact mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    have q2 : ‖fderiv ℝ (rayTensor hμ hR f x) s‖ ^ 2 ≤ C₂ * M * (C₀ * M ^ 2 + 2 * η) :=
      hI2.trans (mul_le_mul_of_nonneg_left (by linarith) hC₂M)
    have k1 : 3 * (C₂ * M) + C₀ * M ^ 2 + η ≤ Kη := by
      have e1 : C₂ * M ≤ C₂ * Λ' := mul_le_mul_of_nonneg_left hMΛ hC₂
      have e2 : C₀ * M ^ 2 ≤ C₀ * Λ' ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 hMΛ 2) hC₀
      rw [hKη]; linarith
    have k2 := mul_le_mul_of_nonneg_left k1 hη
    rw [hbnd]; linarith
  have hbnd0 : 0 ≤ bnd := by positivity
  have hE : ∫ x in Ω, ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
      ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas ≤ V * bnd := by
    have hsn : ∀ s : sphere (0 : E3) 1, ‖(s : E3)‖ = 1 := fun s => by simp
    have hin : ∀ x ∈ Ω, ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
        ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas ≤ sphMeas.real univ * bnd :=
      fun x hx => by
        refine (integral_mono_of_nonneg (ae_of_all _ fun s => by positivity)
          (integrable_const bnd)
          (ae_of_all _ fun s : sphere (0 : E3) 1 => hpt x hx (s : E3) (hsn s))).trans
          (le_of_eq ?_)
        rw [integral_const, smul_eq_mul]
    have hstep := integral_mono_of_nonneg (μ := volume.restrict Ω)
      (f := fun x => ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
        ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas)
      (ae_of_all _ fun x => integral_nonneg fun s => by positivity)
      (integrableOn_const (C := sphMeas.real univ * bnd) hΩfin)
      (by filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx using hin x hx)
    refine hstep.trans (le_of_eq ?_)
    rw [setIntegral_const, smul_eq_mul, hV]; ring
  have hquint : (∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2) ^ 2 ≤
      C₁ * M ^ 2 * (V * bnd) := by
    have h1 := hst f (fun i j => (hf i j).of_le (by norm_num)) hfs hfK hfg _ hM0
      (fun i j x => by have := hfM i j 0 (by norm_num) x; rwa [norm_iteratedFDeriv_zero] at this)
      (fun a i j x => abs_pd_le (hfM i j 1 (by norm_num) x) a)
      (fun a b i j x => abs_pd_pd_le (hf2 i j) (hfM i j 2 le_rfl x) a b)
    exact h1.trans (mul_le_mul_of_nonneg_left hE (by positivity))
  have hN0p := hN0
  have htot : N 0 ^ 10 ≤ c * N 1 ^ 6 * (C₁ * M ^ 2 * (V * bnd)) := by
    calc N 0 ^ 10 = (N 0 ^ 5) ^ 2 := by ring
      _ ≤ (32 / (m * v) * N 1 ^ 3 * ∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmass 2
      _ = c * N 1 ^ 6 * (∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2) ^ 2 := by
          rw [hc]; ring
      _ ≤ c * N 1 ^ 6 * (C₁ * M ^ 2 * (V * bnd)) :=
          mul_le_mul_of_nonneg_left hquint (by positivity)
  have hN1p := (hNp 1 (by norm_num)).le
  have hN2p := (hNp 2 (by norm_num)).le
  rcases le_or_gt (η * Kη) (2 * C₂ * C₀ * M ^ 3) with hcase | hcase
  · -- the cubic term dominates: contradiction with the smallness of the sixteenth derivatives
    exfalso
    have hA' : N 0 ^ 10 ≤ A * N 2 ^ 5 * N 1 ^ 6 := by
      refine htot.trans (le_of_eq_of_le rfl ?_)
      have e : bnd ≤ 2 * (2 * C₂ * C₀ * M ^ 3) := by rw [hbnd]; linarith
      calc c * N 1 ^ 6 * (C₁ * M ^ 2 * (V * bnd))
          ≤ c * N 1 ^ 6 * (C₁ * M ^ 2 * (V * (2 * (2 * C₂ * C₀ * M ^ 3)))) := by
            gcongr
        _ = A * N 2 ^ 5 * N 1 ^ 6 := by rw [hA, hMd]; ring
    have h1 := one_le_of_logConvex_sixteen hNp hNc hA0 hA'
    have h3 : 8 ^ 10 * 8 ^ 105 * A * N 16 ≤ 8 ^ 10 * 8 ^ 105 * A * (9 * ε) :=
      mul_le_mul_of_nonneg_left hN9 (by positivity)
    have h5 : ε * S = 8 ^ 10 * 8 ^ 105 * A * (9 * ε) + ε := by rw [hS]; ring
    linarith
  · -- the `η` term dominates
    have hP' : N 0 ^ 10 ≤ P * η := by
      refine htot.trans ?_
      have e : bnd ≤ 2 * (η * Kη) := by rw [hbnd]; linarith
      have hM2 : M ^ 2 = (D ^ 2) ^ 2 * N 2 ^ 2 := by rw [hMd]; ring
      have hL8 : N 1 ^ 6 * N 2 ^ 2 ≤ Λ ^ 8 := by
        have u1 := pow_le_pow_left₀ hN1p (hNΛ 1 (by norm_num)) 6
        have u2 := pow_le_pow_left₀ hN2p (hNΛ 2 (by norm_num)) 2
        calc N 1 ^ 6 * N 2 ^ 2 ≤ Λ ^ 6 * Λ ^ 2 := mul_le_mul u1 u2 (by positivity) (by positivity)
          _ = Λ ^ 8 := by ring
      calc c * N 1 ^ 6 * (C₁ * M ^ 2 * (V * bnd))
          ≤ c * N 1 ^ 6 * (C₁ * M ^ 2 * (V * (2 * (η * Kη)))) := by gcongr
        _ = c * (C₁ * V * (2 * Kη) * (D ^ 2) ^ 2) * (N 1 ^ 6 * N 2 ^ 2) * η := by
            rw [hM2]; ring
        _ ≤ c * (C₁ * V * (2 * Kη) * (D ^ 2) ^ 2) * Λ ^ 8 * η := by gcongr
        _ = P * η := by rw [hP]
    have hN0r : N 0 ≤ P ^ (1 / 10 : ℝ) * η ^ (1 / 10 : ℝ) := by
      have e : N 0 = (N 0 ^ 10) ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0p.le]; norm_num
      rw [e, ← Real.mul_rpow hP0 hη]
      exact Real.rpow_le_rpow (by positivity) hP' (by norm_num)
    intro i j x
    calc |f i j x| ≤ N 0 := hfN0 i j x
      _ ≤ P ^ (1 / 10 : ℝ) * η ^ (1 / 10 : ℝ) := hN0r
      _ ≤ Cf * η ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hηr


/-- **Hölder stability for any background whose vertical lines are geodesics and whose ray
transform is s-injective with stability**, no curvature assumption: S1 with Stefanov–Uhlmann's
linear hypothesis in place of `K ≤ 0`. -/
theorem exists_gauge_holder_of_tensor_stability (hμ1 : ∀ i, i ≠ 0 → ∀ x, pd i μ x = 0)
    {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h) {Ω : Set E3}
    (hΩ : Ω = {x | h x < 0}) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) {K : Set E3} (hKc : IsCompact K) (hKΩ : K ⊆ Ω)
    (hts : TensorStabilityEstimate hμ hR Ω K) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ,
      (∀ i j, ContDiff ℝ 16 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ j x, f 0 j x = 0) →
      (∀ i j x, ‖iteratedFDeriv ℝ 16 (f i j) x‖ ≤ ε) → ∀ η : ℝ, 0 ≤ η →
      (∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → -η ≤ rayTensor hμ hR f x s) →
      (∀ M : ℝ, 0 ≤ M → (∀ i j, ∀ m : ℕ, m ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) →
        ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → rayTensor hμ hR f x s ≤ C₀ * M ^ 2 + η) →
        ∀ i j x, |f i j x| ≤ C * η ^ (1 / 10 : ℝ) := by
  have hΩo : IsOpen Ω := by rw [hΩ]; exact isOpen_lt hh.continuous continuous_const
  exact exists_gauge_holder_of_gauge_stability hμ hR hh hfol hΩ hΩR hsc hKc hKΩ
    (gaugeStabilityEstimate_of_tensor hμ hR hμ1 hΩo hΩc hΩR hKΩ hts) hC₀

end Hyp

/-! ## A non-hyperbolic background: `g₀ = e^{2a x₀}δ` -/

section Tilt

variable {R : ℝ} (hR : 0 < R)

/-- The hypothesis holds for `e^{2a x₀}δ` on a ball (`0 ≤ a`, `a (R + 1) ≤ 1/6`, `0 < ρ ≤ R`). -/
theorem tensorStabilityEstimate_tilt {a : ℝ} (ha : 0 ≤ a) (haR : a * (R + 1) ≤ 1 / 6) {ρ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) {K : Set E3} (hKc : IsCompact K) (hKρ : K ⊆ ball 0 ρ) :
    TensorStabilityEstimate (contDiff_tilt a) hR (ball 0 ρ) K :=
  tensorStabilityEstimate_of_curvForm_nonpos (contDiff_tilt a) hR
    (CurvedPestovNoReturn3D.curvForm_tilt_nonpos a)
    (CurvedPestovNoReturn3D.contDiff_ballDefining ρ) (convexFoliation_tilt hR ha haR ρ)
    (CurvedPestovNoReturn3D.ball_eq_ballDefining hρ) (convex_ball 0 ρ)
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR))
    (by rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_tilt hR ha haR hρR) hKc hKρ

/-- **Hölder core for the non-hyperbolic background `e^{2a x₀}δ`**, through the general theorem. -/
theorem exists_gauge_holder_tilt {a : ℝ} (ha : 0 ≤ a) (haR : a * (R + 1) ≤ 1 / 6) {ρ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) {K : Set E3} (hKc : IsCompact K) (hKρ : K ⊆ ball 0 ρ)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ,
      (∀ i j, ContDiff ℝ 16 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ j x, f 0 j x = 0) →
      (∀ i j x, ‖iteratedFDeriv ℝ 16 (f i j) x‖ ≤ ε) → ∀ η : ℝ, 0 ≤ η →
      (∀ x ∈ ball (0 : E3) ρ, ∀ s : E3, ‖s‖ = 1 → -η ≤ rayTensor (contDiff_tilt a) hR f x s) →
      (∀ M : ℝ, 0 ≤ M → (∀ i j, ∀ m : ℕ, m ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) →
        ∀ x ∈ ball (0 : E3) ρ, ∀ s : E3, ‖s‖ = 1 →
          rayTensor (contDiff_tilt a) hR f x s ≤ C₀ * M ^ 2 + η) →
        ∀ i j x, |f i j x| ≤ C * η ^ (1 / 10 : ℝ) :=
  exists_gauge_holder_of_tensor_stability (contDiff_tilt a) hR (pd_tilt a)
    (CurvedPestovNoReturn3D.contDiff_ballDefining ρ) (convexFoliation_tilt hR ha haR ρ)
    (CurvedPestovNoReturn3D.ball_eq_ballDefining hρ) (convex_ball 0 ρ)
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR))
    (by rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_tilt hR ha haR hρR) hKc hKρ
    (tensorStabilityEstimate_tilt hR ha haR hρ hρR hKc hKρ) hC₀

end Tilt

/-! ## `e^{2a x₀}δ` is not hyperbolic: its sectional curvature is not constant -/

section Curvature

lemma dμ_tilt (a : ℝ) (i : Fin 3) (x : E3) :
    CurvedPestovTensorTomography3D.dμ (tilt a) i x = if i = 0 then a else 0 := by
  simp only [CurvedPestovTensorTomography3D.dμ, fderiv_tilt]
  by_cases h : i = 0 <;> simp [h, EuclideanSpace.single]

lemma d2μ_tilt (a : ℝ) (i j : Fin 3) (x : E3) :
    CurvedPestovTensorTomography3D.d2μ (tilt a) i j x = 0 := by
  have : CurvedPestovTensorTomography3D.dμ (tilt a) j = fun _ => if j = 0 then a else 0 := by
    funext y; exact dμ_tilt a j y
  simp [CurvedPestovTensorTomography3D.d2μ, this]

/-- The plane `(∂₀, ∂₁)` is flat for `e^{2a x₀}δ`. -/
theorem curvForm_tilt_e0_e1 (a : ℝ) (x : E3) :
    curvForm (tilt a) x (EuclideanSpace.single 0 1) (Pi.single 1 1) = 0 := by
  simp only [curvForm, CurvedPestovTensorTomography3D.dotμ, CurvedPestovTensorTomography3D.nsq,
    d2μ_tilt, dμ_tilt]
  simp [EuclideanSpace.single, Pi.single]

/-- The plane `(∂₁, ∂₂)` has curvature `-a² e^{-2a x₀}` for `e^{2a x₀}δ`. -/
theorem curvForm_tilt_e1_e2 (a : ℝ) (x : E3) :
    curvForm (tilt a) x (EuclideanSpace.single 1 1) (Pi.single 2 1) =
      -(Real.exp (-tilt a x)) ^ 2 * a ^ 2 := by
  simp only [curvForm, CurvedPestovTensorTomography3D.dotμ, CurvedPestovTensorTomography3D.nsq,
    d2μ_tilt, dμ_tilt]
  simp [EuclideanSpace.single, Pi.single, Function.update]

/-- **`e^{2a x₀}δ`, `a ≠ 0`, has no constant sectional curvature at any point**, so it is neither
hyperbolic (`HyperbolicBackground3D.curvForm_hyp_eq`: curvature `-1`) nor flat. -/
theorem not_constantCurvature_tilt {a : ℝ} (ha : a ≠ 0) (x : E3) :
    ¬ ∃ κ : ℝ, ∀ (ξ : E3) (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 →
      curvForm (tilt a) x ξ Y = κ * ((∑ i, ξ i ^ 2) * ∑ i, Y i ^ 2) := by
  rintro ⟨κ, hκ⟩
  have h01 := hκ (EuclideanSpace.single 0 1) (Pi.single 1 1) (by simp [EuclideanSpace.single,
    Pi.single])
  have h12 := hκ (EuclideanSpace.single 1 1) (Pi.single 2 1) (by simp [EuclideanSpace.single,
    Pi.single])
  rw [curvForm_tilt_e0_e1] at h01
  rw [curvForm_tilt_e1_e2] at h12
  simp [EuclideanSpace.single, Pi.single, Function.update] at h01 h12
  have he : 0 < Real.exp (-tilt a x) ^ 2 * a ^ 2 := by positivity
  linarith

end Curvature

end

end MathlibExt.Analysis.Scattering.GeneralBackgroundStability3D

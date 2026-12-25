/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HolderRayStability3D
public import MathlibExt.Analysis.Scattering.RaySlackLower3D
public import MathlibExt.Analysis.Scattering.RaySlackUpper3D

/-!
# Hölder stability from boundary distances, with a gauge defect (BR-STAB-3D, rung S5a)

Let `g₀ = e^{2μ} δ` be the hyperbolic background on `Ω = ball 0 ρ` and `g = g₀ + f`, `f` supported
in a compact `K ⊆ Ω`, `C¹⁶`-small. Suppose `|d_g - d_{g₀}| ≤ η` on `∂Ω × ∂Ω` and the semigeodesic
gauge holds only up to `θ`: `|f(e₀, ·)|` and its first derivatives are at most `θ`. Then
  `|f| ≤ C (η + θ + θ²)^{1/10} + θ`.

Proof: split `f = f̃ + D`, `D` the `e₀` row and column of `f`. Then `f̃` is in exact gauge, and
`I f̃ = I f - I D` with `|I D| ≤ c θ`. The two ray bounds with slack (S2a, S2b) bound `I f`, so
`I f̃` meets the hypotheses of `HolderRayStability3D.exists_gauge_holder_of_ray_bounds` (S1) with
slack `k (η + θ + θ²)`, and `|f| ≤ |f̃| + θ`.

With `θ = 0` this is Hölder stability in exact gauge. The gauge itself (rung S3, the vertical gauge
of `g` when `η > 0`) is not used here; `HolderBoundaryStabilityHyp3D` joins the two.

## Main results
* `rayTensor_eq_integral`, `integrable_tensorQuad_flow`, `abs_integral_tensorQuad_le`.
* `exists_holder_of_gauge_defect_hyp`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.HolderBoundaryStability3D

open Real Metric Set Filter MeasureTheory
open scoped _root_.Topology NNReal ENNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.CurvedPestovStability3D (rayTensor)
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (sphereLift)
open MathlibExt.Analysis.Scattering.RayUpperBound3D (tensorQuad continuous_tensorQuad
  tensorQuad_eq_bilin abs_bilin_le bilin)
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D (riemDist)
open MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D (perturbedMetric)
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D (expConformalMetric)
open MathlibExt.Analysis.Scattering.HyperbolicBackground3D
open MathlibExt.Analysis.Scattering.HyperbolicSimple3D (isSimpleOn_hyp_ball)
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D
  (contDiff_ballDefining ball_eq_ballDefining ballDefining)

noncomputable section

local notation "E3" => Ed 3
local notation "P3" => Phase 3

section Ray

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

local notation "φ" => conformalGeodesicFlow hμ hR

/-- The ray transform in a unit direction is the integral of `f(γ̇, γ̇)` along the flow. -/
lemma rayTensor_eq_integral (f : Fin 3 → Fin 3 → E3 → ℝ) {x s : E3} (hs : ‖s‖ = 1) :
    rayTensor hμ hR f x s = ∫ t, tensorQuad f (φ t (sphereLift μ (x, s))) := by
  simp only [rayTensor, hs, inv_one, one_smul]; rfl

include hμ in
/-- Along a flow line that leaves `K` for `|t| ≥ T`, the integrand of a tensor supported in `K`
is integrable. -/
lemma integrable_tensorQuad_flow {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, Continuous (f i j))
    {K : Set E3} (hfK : ∀ i j x, f i j x ≠ 0 → x ∈ K) {T : ℝ} {q : P3}
    (hT : ∀ t, T ≤ |t| → (φ t q).1 ∉ K) : Integrable fun t => tensorQuad f (φ t q) := by
  have hc : Continuous fun t => tensorQuad f (φ t q) := (continuous_tensorQuad hf).comp
    ((conformalGeodesicFlow_contDiff hμ hR 0).continuous.comp
      (continuous_const.prodMk continuous_id))
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall 0 T)
    fun t ht => ?_)
  have hTt : T ≤ |t| := by
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at ht; exact ht.le
  have h0 : ∀ i j, f i j (φ t q).1 = 0 := fun i j => by
    by_contra hne; exact hT t hTt (hfK i j _ hne)
  simp [tensorQuad, h0]

include hμ in
/-- **The trivial ray bound.** If `|f| ≤ θ`, `f` is supported in `K`, `|μ| ≤ B` on `K` and the
unit-energy flow line leaves `K` for `|t| ≥ T`, then `|∫ f(γ̇, γ̇)| ≤ 2T · 9 θ e^{2B}`. -/
lemma abs_integral_tensorQuad_le {f : Fin 3 → Fin 3 → E3 → ℝ} {K : Set E3}
    (hfK : ∀ i j x, f i j x ≠ 0 → x ∈ K) {T θ B : ℝ} (hT0 : 0 ≤ T) {q : P3}
    (hT : ∀ t, T ≤ |t| → (φ t q).1 ∉ K) (hE : conformalEnergy μ q = 1)
    (hθ : ∀ i j x, |f i j x| ≤ θ) (hB : ∀ y ∈ K, |μ y| ≤ B) :
    |∫ t, tensorQuad f (φ t q)| ≤ 2 * T * (9 * θ * Real.exp (2 * B)) := by
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans (hθ 0 0 0)
  set c := 9 * θ * Real.exp (2 * B) with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ t, ‖tensorQuad f (φ t q)‖ ≤ (Icc (-T) T).indicator (fun _ => c) t := by
    intro t
    by_cases hK : (φ t q).1 ∈ K
    · have ht : t ∈ Icc (-T) T := by
        by_contra hn
        refine hT t ?_ hK
        rw [mem_Icc, not_and_or, not_le, not_le] at hn
        rcases hn with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [indicator_of_mem ht, Real.norm_eq_abs, tensorQuad_eq_bilin]
      have h1 := abs_bilin_le (fun i j => hθ i j (φ t q).1) (φ t q).2 (φ t q).2
      have hv : Real.exp (2 * μ (φ t q).1) * ‖(φ t q).2‖ ^ 2 = 1 := by
        have : conformalEnergy μ (φ t q) = 1 := by rw [conformalGeodesicFlow_energy, hE]
        simpa [conformalEnergy] using this
      have h2 : ‖(φ t q).2‖ ^ 2 ≤ Real.exp (2 * B) := by
        have h3 : ‖(φ t q).2‖ ^ 2 = Real.exp (-(2 * μ (φ t q).1)) := by
          rw [Real.exp_neg]; field_simp; linarith
        rw [h3]; exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hB _ hK)).1])
      calc |bilin (fun i j => f i j (φ t q).1) (φ t q).2 (φ t q).2|
          ≤ 9 * θ * ‖(φ t q).2‖ * ‖(φ t q).2‖ := h1
        _ = 9 * θ * ‖(φ t q).2‖ ^ 2 := by ring
        _ ≤ c := by rw [hc]; gcongr
    · have h0 : ∀ i j, f i j (φ t q).1 = 0 := fun i j => by
        by_contra hne; exact hK (hfK i j _ hne)
      have : tensorQuad f (φ t q) = 0 := by simp [tensorQuad, h0]
      rw [this, norm_zero]
      exact indicator_nonneg (fun _ _ => hc0) t
  have h := norm_integral_le_of_norm_le
    ((integrableOn_const (by simp) :
      IntegrableOn (fun _ : ℝ => c) (Icc (-T) T)).integrable_indicator measurableSet_Icc)
    (Eventually.of_forall hpt)
  rw [Real.norm_eq_abs, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at h
  linarith

end Ray

section Hyperbolic

variable {R : ℝ}

/-- **Hölder stability on the hyperbolic ball with a gauge defect** (BR-STAB-3D, rung S5a).
`Ω = ball 0 ρ`, `0 < ρ < ρ' < 1/2`, `ρ' ≤ R`, `K ⊆ Ω` compact. There are `ε > 0` and `C ≥ 0`
such that every symmetric `C¹⁶` tensor `f` supported in `K` with `|D¹⁶ f| ≤ ε` and
`|f| ≤ e^{2μ}/3`, whose `e₀` row is at most `θ` in `C¹` (gauge defect), and whose metric
`g = g₀ + f` has `|d_g - d_{g₀}| ≤ η` on `∂Ω × ∂Ω`, satisfies
`|f| ≤ C (η + θ + θ²)^{1/10} + θ`. -/
theorem exists_holder_of_gauge_defect_hyp (hR : 0 < R) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (hρ'2 : ρ' < 1 / 2) (hρ'R : ρ' ≤ R) {K : Set E3} (hKc : IsCompact K)
    (hKρ : K ⊆ ball (0 : E3) ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ,
      (∀ i j, ContDiff ℝ 16 (f i j)) → (∀ i j x, f i j x = f j i x) →
      (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ i j x, ‖iteratedFDeriv ℝ 16 (f i j) x‖ ≤ ε) →
      (∀ i j x, |f i j x| ≤ Real.exp (2 * hypMu x) / 3) →
      ∀ θ : ℝ, (∀ j, ∀ m : ℕ, m ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ m (f 0 j) x‖ ≤ θ) →
      ∀ η : ℝ, 0 ≤ η →
      (∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
        |riemDist (closure (ball (0 : E3) ρ)) (perturbedMetric hypMu f) p p' -
          riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p'| ≤ η) →
      ∀ i j x, |f i j x| ≤ C * (η + θ + θ ^ 2) ^ (1 / 10 : ℝ) + θ := by
  have hρR : ρ ≤ R := by linarith
  have hΩR : ball (0 : E3) ρ ⊆ closedBall 0 R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hρR)
  have hsc : CurvedPestovStrictConvex3D.StrictlyConvexOver hypMu hR (ballDefining ρ)
      (closure (ball (0 : E3) ρ)) := by
    rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_hyp hR (by linarith) hρR
  obtain ⟨C₀, C₁, hC₀, hC₁, hup⟩ := RaySlackUpper3D.rayTensor_le_hyp_add hR hρ hρρ' hρ'2 hρ'R
  obtain ⟨T, hT0, hT⟩ := CurvedRaySmall3D.exists_exit_time contDiff_hypMu hR
    (contDiff_ballDefining ρ) (convexFoliation_hyp hR ρ) (ball_eq_ballDefining hρ) hΩR hsc hKρ
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn contDiff_hypMu.continuous.continuousOn
  have hB' : ∀ y ∈ K, |hypMu y| ≤ B := fun y hy => by
    have := hB y hy; rwa [Real.norm_eq_abs] at this
  set cD := 2 * T * (9 * Real.exp (2 * B)) with hcD
  have hcD0 : 0 ≤ cD := by positivity
  obtain ⟨ε, hε, C, hC, hS1⟩ := HolderRayStability3D.exists_gauge_holder_of_ray_bounds
    contDiff_hypMu hR pd_hypMu_eq_zero curvForm_hyp_nonpos (contDiff_ballDefining ρ)
    (convexFoliation_hyp hR ρ) (ball_eq_ballDefining hρ) (convex_ball 0 ρ) hΩR hsc hKc hKρ
    (by positivity : (0 : ℝ) ≤ 2 * C₀)
  set k := max 2 C₁ + cD + 2 * C₀ with hk
  have hk0 : 0 ≤ k := by positivity
  refine ⟨ε, hε, C * k ^ (1 / 10 : ℝ), by positivity,
    fun f hf hsym hfK hf16 hsmall θ hθ η hη hdist i j x => ?_⟩
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans (hθ 0 0 (by norm_num) 0)
  -- the split `f = f̃ + D`
  set ft : Fin 3 → Fin 3 → E3 → ℝ := fun i j => if i = 0 ∨ j = 0 then fun _ => 0 else f i j
    with hft
  set D : Fin 3 → Fin 3 → E3 → ℝ := fun i j => if i = 0 ∨ j = 0 then f i j else fun _ => 0
    with hD
  have hsplit : ∀ i j x, f i j x = ft i j x + D i j x := fun i j x => by
    by_cases h : i = 0 ∨ j = 0 <;> simp [hft, hD, h]
  have hfc : ∀ i j, Continuous (f i j) := fun i j => (hf i j).continuous
  have hftd : ∀ i j, ContDiff ℝ 16 (ft i j) := fun i j => by
    by_cases h : i = 0 ∨ j = 0
    · simp only [hft, h, ite_true]; exact contDiff_const
    · simp only [hft, h, ite_false]; exact hf i j
  have hDc : ∀ i j, Continuous (D i j) := fun i j => by
    by_cases h : i = 0 ∨ j = 0
    · simp only [hD, h, ite_true]; exact hfc i j
    · simp only [hD, h, ite_false]; exact continuous_const
  have hrow : ∀ i, f i 0 = f 0 i := fun i => funext fun y => hsym i 0 y
  have hDθ : ∀ i j y, |D i j y| ≤ θ := fun i j y => by
    by_cases h : i = 0 ∨ j = 0
    · simp only [hD, h, ite_true]
      have hb : ∀ j', |f 0 j' y| ≤ θ := fun j' => by
        have := hθ j' 0 (by norm_num) y
        rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      rcases h with h | h
      · rw [h]; exact hb j
      · rw [h, hrow]; exact hb i
    · simp only [hD, h, ite_false, abs_zero]; exact hθ0
  have hftK : ∀ i j y, ft i j y ≠ 0 → y ∈ K := fun i j y hy => by
    by_cases h : i = 0 ∨ j = 0
    · simp [hft, h] at hy
    · simp only [hft, h, ite_false] at hy; exact hfK i j y hy
  have hDK : ∀ i j y, D i j y ≠ 0 → y ∈ K := fun i j y hy => by
    by_cases h : i = 0 ∨ j = 0
    · simp only [hD, h, ite_true] at hy; exact hfK i j y hy
    · simp [hD, h] at hy
  -- ray transforms
  have hray : ∀ y ∈ ball (0 : E3) ρ, ∀ s : E3, ‖s‖ = 1 →
      rayTensor contDiff_hypMu hR f y s = rayTensor contDiff_hypMu hR ft y s +
        rayTensor contDiff_hypMu hR D y s ∧
      |rayTensor contDiff_hypMu hR D y s| ≤ cD * θ := by
    intro y hy s hs
    have hTq := hT y hy s hs
    have hE : conformalEnergy hypMu (sphereLift hypMu (y, s)) = 1 := by
      rw [CurvedPestovFlowSolution3D.conformalEnergy_sphereLift]; simp [hs]
    rw [rayTensor_eq_integral _ _ _ hs, rayTensor_eq_integral _ _ _ hs,
      rayTensor_eq_integral _ _ _ hs]
    refine ⟨?_, ?_⟩
    · rw [← integral_add (integrable_tensorQuad_flow contDiff_hypMu hR
          (fun i j => (hftd i j).continuous) hftK hTq)
        (integrable_tensorQuad_flow contDiff_hypMu hR hDc hDK hTq)]
      congr 1; funext t
      simp only [tensorQuad, hsplit _ _ (conformalGeodesicFlow contDiff_hypMu hR t _).1]
      simp only [add_mul, Finset.sum_add_distrib]
    · have := abs_integral_tensorQuad_le contDiff_hypMu hR hDK hT0 hTq hE hDθ hB'
      calc _ ≤ 2 * T * (9 * θ * Real.exp (2 * B)) := this
        _ = cD * θ := by rw [hcD]; ring
  have hdl : ∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
      riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p' ≤
        riemDist (closure (ball (0 : E3) ρ)) (perturbedMetric hypMu f) p p' + η :=
    fun p hp p' hp' => by linarith [(abs_le.1 (hdist p hp p' hp')).1]
  have hdu : ∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
      riemDist (closure (ball (0 : E3) ρ)) (perturbedMetric hypMu f) p p' ≤
        riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p' + η :=
    fun p hp p' hp' => by linarith [(abs_le.1 (hdist p hp p' hp')).2]
  -- the slack
  set σ := k * (η + θ + θ ^ 2) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hθσ : cD * θ + 2 * η ≤ σ ∧ cD * θ + C₁ * η + 2 * C₀ * θ ^ 2 ≤ σ := by
    have h2 : 2 ≤ max 2 C₁ := le_max_left _ _
    have h3 : C₁ ≤ max 2 C₁ := le_max_right _ _
    rw [hσ, hk]
    constructor <;> nlinarith [sq_nonneg θ, mul_nonneg hcD0 hθ0, mul_nonneg hC₀ (sq_nonneg θ)]
  have hlow : ∀ y ∈ ball (0 : E3) ρ, ∀ s : E3, ‖s‖ = 1 →
      -σ ≤ rayTensor contDiff_hypMu hR ft y s := by
    intro y hy s hs
    obtain ⟨he, hDb⟩ := hray y hy s hs
    have h1 := RaySlackLower3D.rayTensor_ge_of_riemDist_le_add contDiff_hypMu hR
      (contDiff_ballDefining ρ) (convexFoliation_hyp hR ρ) (ball_eq_ballDefining hρ) hΩR hsc
      (isSimpleOn_hyp_ball hR (by linarith) hρ'2 hρ'R)
      (by rw [closure_ball 0 hρ.ne']; exact closedBall_subset_ball hρρ') hfc
      (fun i j y hy => hKρ (hfK i j y hy)) hsmall
      hdl hy hs
    linarith [(abs_le.1 hDb).2, hθσ.1]
  have hhigh : ∀ M : ℝ, 0 ≤ M →
      (∀ i j, ∀ m : ℕ, m ≤ 2 → ∀ y, ‖iteratedFDeriv ℝ m (ft i j) y‖ ≤ M) →
      ∀ y ∈ ball (0 : E3) ρ, ∀ s : E3, ‖s‖ = 1 →
        rayTensor contDiff_hypMu hR ft y s ≤ 2 * C₀ * M ^ 2 + σ := by
    intro M hM hftM y hy s hs
    obtain ⟨he, hDb⟩ := hray y hy s hs
    have hfM : ∀ i j, ∀ m : ℕ, m ≤ 1 → ∀ z, ‖iteratedFDeriv ℝ m (f i j) z‖ ≤ M + θ := by
      intro i j m hm z
      by_cases h : i = 0 ∨ j = 0
      · rcases h with h | h
        · rw [h]; linarith [hθ j m hm z]
        · rw [h, hrow]; linarith [hθ i m hm z]
      · have e : f i j = ft i j := by simp only [hft, h, ite_false]
        rw [e]; linarith [hftM i j m (by omega) z]
    have h1 := hup f (fun i j => (hf i j).of_le (by norm_num)) (fun i j y hy => hKρ (hfK i j y hy))
      (M + θ) (by positivity) hfM η hη
      hdu y hy s hs
    have h2 : C₀ * (M + θ) ^ 2 ≤ 2 * C₀ * M ^ 2 + 2 * C₀ * θ ^ 2 := by
      nlinarith [sq_nonneg (M - θ), mul_nonneg hC₀ (sq_nonneg (M - θ))]
    linarith [(abs_le.1 hDb).1, hθσ.2]
  have hft0 : ∀ j y, ft 0 j y = 0 := fun j y => by simp [hft]
  have hftsym : ∀ i j y, ft i j y = ft j i y := fun i j y => by
    by_cases h : i = 0 ∨ j = 0
    · have h' : j = 0 ∨ i = 0 := h.symm
      simp [hft, h, h']
    · have h' : ¬ (j = 0 ∨ i = 0) := fun h'' => h h''.symm
      simp only [hft, h, h', ite_false]; exact hsym i j y
  have hft16 : ∀ i j y, ‖iteratedFDeriv ℝ 16 (ft i j) y‖ ≤ ε := fun i j y => by
    by_cases h : i = 0 ∨ j = 0
    · simp only [hft, h, ite_true]
      rw [iteratedFDeriv_const_of_ne (by norm_num), Pi.zero_apply, norm_zero]; exact hε.le
    · simp only [hft, h, ite_false]; exact hf16 i j y
  have hmain := hS1 ft hftd hftsym hftK hft0 hft16 σ hσ0 hlow hhigh i j x
  have hpow : σ ^ (1 / 10 : ℝ) = k ^ (1 / 10 : ℝ) * (η + θ + θ ^ 2) ^ (1 / 10 : ℝ) :=
    Real.mul_rpow hk0 (by positivity)
  rw [hpow] at hmain
  calc |f i j x| = |ft i j x + D i j x| := by rw [hsplit]
    _ ≤ |ft i j x| + |D i j x| := abs_add_le _ _
    _ ≤ C * (k ^ (1 / 10 : ℝ) * (η + θ + θ ^ 2) ^ (1 / 10 : ℝ)) + θ :=
        add_le_add hmain (hDθ i j x)
    _ = C * k ^ (1 / 10 : ℝ) * (η + θ + θ ^ 2) ^ (1 / 10 : ℝ) + θ := by ring

end Hyperbolic

end

end MathlibExt.Analysis.Scattering.HolderBoundaryStability3D

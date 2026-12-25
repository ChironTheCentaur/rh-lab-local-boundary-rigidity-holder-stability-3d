/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HyperbolicRayUpper3D

/-!
# Ray upper bound with slack from boundary distances (BR-STAB-3D, rung S2, upper half)

`RayUpperBound3D.rayTensor_le_of_riemDist_le_ext` gives `I f ≤ C₀ M²` from `d_g ≤ d_{g₀}` on
`∂S × ∂S`. With only `d_g ≤ d_{g₀} + η` the same corrected calibration gives
`I f ≤ C₀ M² + C₁ η`: the calibration `Φ = u + w` rises by `(b - a) + ½ I f` along the chord and
by at most `k d_g ≤ k ((b - a) + η)` along it, `k = √(1 + K M²)`. In the small-`M` branch
`M ≤ m₀`, so `2 k η ≤ (2 + K m₀²) η =: C₁ η`; the large-`M` branch is the trivial bound.

This is the upper hypothesis of `HolderRayStability3D.exists_gauge_holder_of_ray_bounds`.
The proofs are copies of the `η = 0` ones with the slack carried through.

## Main results
* `rayTensor_le_of_riemDist_le_ext_add`, `rayTensor_le_of_riemDist_le_add`,
  `rayTensor_le_hyp_add` (hyperbolic ball, no named hypothesis).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.RaySlackUpper3D

open Real Metric Set Filter MeasureTheory
open scoped _root_.Topology NNReal ENNReal RealInnerProductSpace
open MathlibExt.Analysis.Scattering.RayUpperBound3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D (riemSpeed riemCurveLen riemDist
  AdmissibleCurve)
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D (AnisoMatR)
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D (perturbedMetric
  riemDist_le_integral exists_chord_times continuous_flow_fst)
open Function
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (ConvexFoliation)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
open MathlibExt.Analysis.Scattering.CurvedPestovStability3D (rayTensor)
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (sphereLift)

noncomputable section

local notation "E3" => ConformalGeodesicFlow3D.Ed 3

section Upper

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

local notation "φ" => conformalGeodesicFlow hμ hR
local notation "P3" => ConformalGeodesicFlow3D.Phase 3

/-- **The quadratic upper bound with slack, on a larger set `S`.** As
`RayUpperBound3D.rayTensor_le_of_riemDist_le_ext`, with `d_g ≤ d_{g₀} + η` on `∂S × ∂S`; the
conclusion is `I f ≤ C₀ M² + C₁ η`, both constants independent of `f`, `M` and `η`. -/
theorem rayTensor_le_of_riemDist_le_ext_add {Ω S U P : Set E3} (hΩS : Ω ⊆ S)
    (hU : IsSimpleOn hμ hR U) (hSU : closure S ⊆ U) {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hcorr : RadialCorrectorBound hμ hR U S P C)
    (hext : ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → ∃ t₀ a b : ℝ, t₀ < a ∧ a ≤ b ∧ b - a ≤ L ∧
      (∀ t, (φ t (sphereLift μ (x, s))).1 ∈ Ω → t ∈ Ioo a b) ∧
      (∀ t ∈ Icc a b, (φ t (sphereLift μ (x, s))).1 ∈ closure S) ∧
      (φ a (sphereLift μ (x, s))).1 ∈ frontier S ∧ (φ b (sphereLift μ (x, s))).1 ∈ frontier S ∧
      (φ t₀ (sphereLift μ (x, s))).1 ∈ P ∧ (φ t₀ (sphereLift μ (x, s))).1 ∉ closure S ∧
      ∀ t ∈ Icc t₀ b, (φ t (sphereLift μ (x, s))).1 ∈ U) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ,
      (∀ i j, ContDiff ℝ 1 (f i j)) → (∀ i j x, f i j x ≠ 0 → x ∈ Ω) → ∀ M : ℝ, 0 ≤ M →
      (∀ i j, ∀ m : ℕ, m ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) → ∀ η : ℝ, 0 ≤ η →
      (∀ p ∈ frontier S, ∀ p' ∈ frontier S,
        riemDist (closure S) (perturbedMetric μ f) p p' ≤
          riemDist (closure S) (expConformalMetric μ) p p' + η) →
      ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → rayTensor hμ hR f x s ≤ C₀ * M ^ 2 + C₁ * η := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
    hμ.continuous.continuousOn
  have hΩcR : closure S ⊆ closedBall 0 R := hSU.trans hU.subset_ball
  have hBμ : ∀ y ∈ closure S, |μ y| ≤ B := fun y hy => by
    have := hB y (hΩcR hy); rwa [Real.norm_eq_abs] at this
  set a₀ := Real.exp (-(2 * B)) with ha₀
  have ha₀0 : 0 < a₀ := Real.exp_pos _
  set c := corrConst a₀ C with hc
  have hc18 : 18 ≤ c := by
    rw [hc, corrConst]; have : 0 ≤ 1 / a₀ := by positivity
    nlinarith
  have hc0 : 0 < c := by linarith
  set K := c ^ 2 + 32 * c ^ 2 / a₀ with hK
  have hK0 : 0 ≤ K := by positivity
  set m₀ := min (1 / 4) (a₀ / 4) / c with hm₀
  have hm₀0 : 0 < m₀ := by positivity
  set C₀ := max (K * L) (9 * L * Real.exp (2 * B) / m₀) with hC₀
  set C₁ := 2 + K * m₀ ^ 2 with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨C₀, C₁, (by positivity : (0 : ℝ) ≤ K * L).trans (le_max_left _ _), hC₁0,
    fun f hf hfΩ M hM hfM η hη hdist x hx s hs => ?_⟩
  have hC₁η : 0 ≤ C₁ * η := mul_nonneg hC₁0 hη
  have hfc : ∀ i j, Continuous (f i j) := fun i j => (hf i j).continuous
  have hfb : ∀ i j y, |f i j y| ≤ M := fun i j y => by
    have := hfM i j 0 (by norm_num) y
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  obtain ⟨t₀, a, b, ht₀a, hab, hba, hiffΩ, hin, hfa, hfb', hp₀P, hp₀Ω, hUt⟩ := hext x hx s hs
  set q := sphereLift μ (x, s) with hq
  have hE : conformalEnergy μ q = 1 := by
    rw [hq, CurvedPestovFlowSolution3D.conformalEnergy_sphereLift]; simp [hs]
  -- the integrand along the chord
  set Q : ℝ → ℝ := fun t => tensorQuad f (φ t q) with hQ
  have hQc : Continuous Q := (continuous_tensorQuad hfc).comp
    ((conformalGeodesicFlow_contDiff hμ hR 0).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hQ0 : ∀ t, t ∉ Ioo a b → Q t = 0 := fun t ht => by
    have h0 : ∀ i j, f i j (φ t q).1 = 0 := fun i j => by
      by_contra hne; exact ht (hiffΩ t (hfΩ i j _ hne))
    simp [hQ, tensorQuad, h0]
  have hray : rayTensor hμ hR f x s = ∫ t in a..b, Q t := by
    have e : rayTensor hμ hR f x s = ∫ t, Q t := by
      simp only [rayTensor, hs, inv_one, one_smul]; rfl
    rw [e, intervalIntegral.integral_of_le hab,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b) fun t ht =>
        hQ0 t fun h => ht (Ioo_subset_Ioc_self h)]
  -- the trivial bound `|I f| ≤ 18 T e^{2B} M`
  have hvel : ∀ t, Real.exp (2 * μ (φ t q).1) * ‖(φ t q).2‖ ^ 2 = 1 := fun t => by
    have : conformalEnergy μ (φ t q) = 1 := by rw [conformalGeodesicFlow_energy, hE]
    simpa [conformalEnergy] using this
  have hQb : ∀ t ∈ Icc a b, |Q t| ≤ 9 * M * Real.exp (2 * B) := fun t ht => by
    have h1 := abs_bilin_le (hfb · · (φ t q).1) (φ t q).2 (φ t q).2
    have hμt := hBμ _ (hin t ht)
    have h2 : ‖(φ t q).2‖ ^ 2 ≤ Real.exp (2 * B) := by
      have := hvel t
      have h3 : ‖(φ t q).2‖ ^ 2 = Real.exp (-(2 * μ (φ t q).1)) := by
        rw [Real.exp_neg]; field_simp; linarith
      rw [h3]; exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hμt).1])
    calc |Q t| ≤ 9 * M * ‖(φ t q).2‖ * ‖(φ t q).2‖ := h1
      _ = 9 * M * ‖(φ t q).2‖ ^ 2 := by ring
      _ ≤ 9 * M * Real.exp (2 * B) := by gcongr
  have htriv : rayTensor hμ hR f x s ≤ 9 * L * Real.exp (2 * B) * M := by
    rw [hray]
    calc ∫ t in a..b, Q t ≤ ∫ t in a..b, 9 * M * Real.exp (2 * B) :=
          intervalIntegral.integral_mono_on hab (hQc.intervalIntegrable _ _)
            intervalIntegrable_const fun t ht => (le_abs_self _).trans (hQb t ht)
      _ = (b - a) * (9 * M * Real.exp (2 * B)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ L * (9 * M * Real.exp (2 * B)) := by gcongr
      _ = _ := by ring
  by_cases hMs : m₀ < M
  · -- large `M`: the trivial bound
    refine htriv.trans (le_add_of_le_of_nonneg ?_ hC₁η)
    have h1 : 9 * L * Real.exp (2 * B) * M ≤ 9 * L * Real.exp (2 * B) / m₀ * M ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm₀0]
      have : 0 ≤ 9 * L * Real.exp (2 * B) * M := by positivity
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  push Not at hMs
  -- small `M`: the corrected calibration
  set p₀ := (φ t₀ q).1 with hp₀
  set w₀ := (φ t₀ q).2 with hw₀
  have hp₀U' : p₀ ∈ U := hUt t₀ ⟨le_rfl, by linarith⟩
  have hshift : ∀ σ, φ σ (p₀, w₀) = φ (σ + t₀) q := fun σ => by
    rw [show ((p₀, w₀) : P3) = φ t₀ q from rfl, ← conformalGeodesicFlow_add]
  have hEp : conformalEnergy μ (p₀, w₀) = 1 := by
    rw [show ((p₀, w₀) : P3) = φ t₀ q from rfl, conformalGeodesicFlow_energy, hE]
  have hEb : conformalEnergy μ (p₀, w₀) ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    rw [hEp]; constructor <;> norm_num
  have hw0 : w₀ ≠ 0 := fun h0 => by
    have : conformalEnergy μ (p₀, w₀) = 0 := by simp [conformalEnergy, h0]
    rw [this] at hEp; exact zero_ne_one hEp
  have hinU : ∀ σ ∈ Icc 0 (b - t₀), (φ σ (p₀, w₀)).1 ∈ U := fun σ hσ => by
    rw [hshift]; exact hUt _ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hball : ∀ σ ∈ Icc 0 (b - t₀), ‖(φ σ (p₀, w₀)).1‖ ≤ R :=
    fun σ hσ => by simpa using hU.subset_ball (hinU σ hσ)
  have hexp : ∀ σ ∈ Ioc 0 (b - t₀), expPolar hμ hR p₀ (σ • w₀) = (φ σ (p₀, w₀)).1 :=
    fun σ hσ => expPolar_smul hμ hR hEb hσ.1 fun u hu => hball u ⟨hu.1, hu.2.trans hσ.2⟩
  have hdom : ∀ σ ∈ Ioc 0 (b - t₀), σ • w₀ ∈ polarDomain hμ hR p₀ U := by
    intro σ hσ
    refine ⟨smul_ne_zero hσ.1.ne' hw0, fun r hr => ?_⟩
    have hrs : r * σ ∈ Ioc 0 (b - t₀) := ⟨mul_pos hr.1 hσ.1, by nlinarith [hr.2, hσ.2, hσ.1]⟩
    rw [smul_smul, hexp _ hrs]
    exact hinU _ ⟨hrs.1.le, hrs.2⟩
  have hN1 : polarRadius μ p₀ w₀ = 1 := by
    rw [polarRadius_eq_sqrt, hEp, Real.sqrt_one]
  have hrad : ∀ σ : ℝ, 0 < σ → polarRadius μ p₀ (σ • w₀) = σ := fun σ hσ => by
    rw [polarRadius_smul hσ, hN1, mul_one]
  have hdir : ∀ σ : ℝ, 0 < σ → polarDir μ p₀ (σ • w₀) = w₀ := fun σ hσ => by
    rw [polarDir_smul hσ, polarDir, hN1, inv_one, one_smul]
  -- values of `u` and `w` on the chord
  have hpt : ∀ t ∈ Ioc t₀ b, (φ t q).1 = expPolar hμ hR p₀ ((t - t₀) • w₀) := fun t ht => by
    rw [hexp _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, hshift, sub_add_cancel]
  have hu_val : ∀ t ∈ Ioc t₀ b, polarCalib hμ hR U p₀ (φ t q).1 = t - t₀ := fun t ht => by
    have hσ : t - t₀ ∈ Ioc 0 (b - t₀) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hpt t ht, polarCalib_expPolar hU hp₀U' (hdom _ hσ), hrad _ hσ.1]
  have hw_val : ∀ t ∈ Ioc t₀ b, radialCorrector hμ hR U p₀ f (φ t q).1 =
      (1 / 2) * ∫ τ in t₀..t, Q τ := fun t ht => by
    have hσ : t - t₀ ∈ Ioc 0 (b - t₀) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hpt t ht, radialCorrector_expPolar hU hp₀U' (hdom _ hσ), hrad _ hσ.1, hdir _ hσ.1]
    congr 1
    simp_rw [hshift]
    rw [intervalIntegral.integral_comp_add_right (fun τ => tensorQuad f (φ τ q)) t₀]
    simp [hQ]
  have hQa : ∫ τ in t₀..a, Q τ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun τ hτ => hQ0 τ fun h => by
      rw [uIcc_of_le ht₀a.le] at hτ; linarith [hτ.2, h.1]]
    simp
  have hwp : radialCorrector hμ hR U p₀ f (φ a q).1 = 0 := by
    rw [hw_val a ⟨ht₀a, hab⟩, hQa, mul_zero]
  have hwq : radialCorrector hμ hR U p₀ f (φ b q).1 = (1 / 2) * rayTensor hμ hR f x s := by
    rw [hw_val b ⟨by linarith, le_rfl⟩, hray,
      ← intervalIntegral.integral_add_adjacent_intervals (hQc.intervalIntegrable t₀ a)
        (hQc.intervalIntegrable a b), hQa, zero_add]
  have hup : polarCalib hμ hR U p₀ (φ a q).1 = a - t₀ := hu_val a ⟨ht₀a, hab⟩
  have huq : polarCalib hμ hR U p₀ (φ b q).1 = b - t₀ := hu_val b ⟨by linarith, le_rfl⟩
  -- the calibration `Φ = u + w`
  set Φ : E3 → ℝ := fun y => polarCalib hμ hR U p₀ y + radialCorrector hμ hR U p₀ f y with hΦ
  have hyU : ∀ y ∈ closure S, y ∈ U \ {p₀} := fun y hy =>
    ⟨hSU hy, fun he => hp₀Ω (he ▸ hy)⟩
  have hud : ∀ y ∈ closure S, DifferentiableAt ℝ (polarCalib hμ hR U p₀) y := fun y hy =>
    ((polarCalib_contDiffAt_norm_le hμ hR hU hp₀U' (hyU y hy)).1).differentiableAt one_ne_zero
  have hwd := hcorr p₀ hp₀P f hf (fun i j x hx => hΩS (hfΩ i j x hx)) M hM hfM
  have hΦd : ∀ y ∈ closure S, DifferentiableAt ℝ Φ y := fun y hy =>
    (hud y hy).add (hwd y hy).1
  set κ := K * M ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set k := √(1 + κ) with hk
  have hk0 : 0 < k := Real.sqrt_pos.2 (by linarith)
  have hsm : c * M ≤ 1 / 4 ∧ c * M ≤ a₀ / 4 := by
    have h1 : c * M ≤ min (1 / 4) (a₀ / 4) := by
      calc c * M ≤ c * m₀ := mul_le_mul_of_nonneg_left hMs hc0.le
        _ = min (1 / 4) (a₀ / 4) := by rw [hm₀]; field_simp
    exact ⟨h1.trans (min_le_left _ _), h1.trans (min_le_right _ _)⟩
  have hsm3 : (c * M) ^ 2 ≤ a₀ / 4 := by
    have h0 : 0 ≤ c * M := by positivity
    nlinarith [hsm.1, hsm.2]
  have hΦk : ∀ y ∈ closure S, ∀ v, fderiv ℝ Φ y v ≤ k * riemSpeed (perturbedMetric μ f) y v := by
    intro y hy v
    obtain ⟨hvD, hvy⟩ := invFunOn_pos ((hU.bijOn p₀ hp₀U').surjOn (hyU y hy))
    set v' := invFunOn (expPolar hμ hR p₀) (polarDomain hμ hR p₀ U) y
    set X := expPolarVel hμ hR p₀ v' with hX
    have hXy : (φ (polarRadius μ p₀ v') (p₀, polarDir μ p₀ v')).1 = y := hvy
    have hXe : Real.exp (2 * μ y) * ‖X‖ ^ 2 = 1 := by
      have h1 : conformalEnergy μ (φ (polarRadius μ p₀ v') (p₀, polarDir μ p₀ v')) = 1 := by
        rw [conformalGeodesicFlow_energy, conformalEnergy_polarDir hvD.1]
      rw [conformalEnergy, hXy] at h1
      exact h1
    have hμy := hBμ y hy
    have hay : a₀ ≤ Real.exp (2 * μ y) := Real.exp_le_exp.2 (by linarith [(abs_le.1 hμy).1])
    have hℓ : ‖fderiv ℝ (polarCalib hμ hR U p₀) y‖ ^ 2 ≤ Real.exp (2 * μ y) := by
      have h1 := (polarCalib_contDiffAt_norm_le hμ hR hU hp₀U' (hyU y hy)).2
      have h2 : Real.exp (2 * μ y) = Real.exp (μ y) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h2]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hℓX : fderiv ℝ (polarCalib hμ hR U p₀) y X = 1 := by
      have := fderiv_polarCalib_radial hU hp₀U' hvD (by rw [hvy]; exact hud y hy)
      rwa [hvy] at this
    have hωX : fderiv ℝ (radialCorrector hμ hR U p₀ f) y X =
        bilin (fun i j => f i j y) X X / 2 := by
      have := fderiv_radialCorrector_radial hU hp₀U' hvD hfc (by rw [hvy]; exact (hwd y hy).1)
      rwa [hvy] at this
    obtain ⟨hS0, hsq⟩ := sq_le_of_corrector ha₀0 hay hC hM (fun i j => hfb i j y) hXe hℓ hℓX
      hωX (hwd y hy).2 hsm.1 hsm.2 hsm3 v
    have hfd : fderiv ℝ Φ y v = fderiv ℝ (polarCalib hμ hR U p₀) y v +
        fderiv ℝ (radialCorrector hμ hR U p₀ f) y v := by
      rw [hΦ, fderiv_fun_add (hud y hy) (hwd y hy).1]
      rfl
    rw [hfd, riemSpeed_perturbedMetric, hk, ← Real.sqrt_mul (by linarith)]
    refine (le_abs_self _).trans ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  -- integrate along competitors
  have hne : ∃ γ, AdmissibleCurve (closure S) (φ a q).1 (φ b q).1 γ :=
    ⟨_, admissible_chord hμ hR hab hin⟩
  have hcal := sub_le_mul_riemDist (continuous_perturbedMetric hμ hfc) hΦd hk0 hΦk hne
  have hd0 : riemDist (closure S) (expConformalMetric μ) (φ a q).1 (φ b q).1 ≤ b - a := by
    have h1 := riemDist_le_integral hμ hR (f := fun _ _ _ => 0) hΩcR hE hab hin
    rw [perturbedMetric_zero] at h1
    simpa using h1
  have hchain : Φ (φ b q).1 - Φ (φ a q).1 ≤ k * ((b - a) + η) :=
    hcal.trans (mul_le_mul_of_nonneg_left
      ((hdist _ hfa _ hfb').trans (add_le_add_left hd0 η)) hk0.le)
  have hΦv : Φ (φ b q).1 - Φ (φ a q).1 = (b - a) + (1 / 2) * rayTensor hμ hR f x s := by
    simp only [hΦ, hup, huq, hwp, hwq]; ring
  have hk1 : k ≤ 1 + κ / 2 := by
    rw [hk, Real.sqrt_le_iff]
    have e : (1 + κ / 2) ^ 2 = 1 + κ + κ ^ 2 / 4 := by ring
    exact ⟨by positivity, by rw [e]; linarith [sq_nonneg κ]⟩
  have hκm : κ ≤ K * m₀ ^ 2 := by
    rw [hκ]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM hMs 2) hK0
  have hkη : 2 * k * η ≤ C₁ * η := by
    refine mul_le_mul_of_nonneg_right ?_ hη
    rw [hC₁]; linarith
  have hI : rayTensor hμ hR f x s ≤ κ * (b - a) + 2 * k * η := by
    have h1 : k * (b - a) ≤ (1 + κ / 2) * (b - a) := mul_le_mul_of_nonneg_right hk1 (by linarith)
    linarith
  have hκL : κ * (b - a) ≤ C₀ * M ^ 2 :=
    calc κ * (b - a) ≤ κ * L := mul_le_mul_of_nonneg_left hba hκ0
      _ = K * L * M ^ 2 := by rw [hκ]; ring
      _ ≤ C₀ * M ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  linarith

/-- **The quadratic upper bound with slack from boundary distances.** As
`RayUpperBound3D.rayTensor_le_of_riemDist_le`, with `d_g ≤ d_{g₀} + η` on `∂Ω × ∂Ω`. -/
theorem rayTensor_le_of_riemDist_le_add {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    (hfol : ConvexFoliation μ hR h) {Ω : Set E3} (hΩ : Ω = {x | h x < 0})
    (hΩR : Ω ⊆ closedBall 0 R) (hsc : StrictlyConvexOver μ hR h (closure Ω)) {U : Set E3}
    (hU : IsSimpleOn hμ hR U) (hΩU : closure Ω ⊆ U) {P : Set E3} {C : ℝ} (hC : 0 ≤ C)
    (hcorr : RadialCorrectorBound hμ hR U Ω P C)
    (hback : ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → ∃ t₀ < 0, (φ t₀ (sphereLift μ (x, s))).1 ∈ P ∧
      (φ t₀ (sphereLift μ (x, s))).1 ∉ closure Ω ∧
      ∀ t ∈ Icc t₀ 0, (φ t (sphereLift μ (x, s))).1 ∈ U) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ,
      (∀ i j, ContDiff ℝ 1 (f i j)) → (∀ i j x, f i j x ≠ 0 → x ∈ Ω) → ∀ M : ℝ, 0 ≤ M →
      (∀ i j, ∀ m : ℕ, m ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) → ∀ η : ℝ, 0 ≤ η →
      (∀ p ∈ frontier Ω, ∀ p' ∈ frontier Ω,
        riemDist (closure Ω) (perturbedMetric μ f) p p' ≤
          riemDist (closure Ω) (expConformalMetric μ) p p' + η) →
      ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → rayTensor hμ hR f x s ≤ C₀ * M ^ 2 + C₁ * η := by
  obtain ⟨T, hT0, hT⟩ := CurvedRaySmall3D.exists_exit_time hμ hR hh hfol hΩ hΩR hsc
    (subset_refl Ω)
  refine rayTensor_le_of_riemDist_le_ext_add hμ hR (subset_refl Ω) hU hΩU hC
    (by positivity : (0 : ℝ) ≤ 2 * T) hcorr fun x hx s hs => ?_
  set q := sphereLift μ (x, s) with hq
  have hE : conformalEnergy μ q = 1 := by
    rw [hq, CurvedPestovFlowSolution3D.conformalEnergy_sphereLift]; simp [hs]
  obtain ⟨a, b, ha0, hb0, hiff, hfa, hfb', -⟩ := exists_chord_times hμ hR hh hfol hΩ hΩR hsc
    (q := q) hx (by rw [hE]; constructor <;> norm_num)
  have hab : a ≤ b := by linarith
  have hin : ∀ t ∈ Icc a b, (φ t q).1 ∈ closure Ω := fun t ht => by
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1]; exact frontier_subset_closure hfa
    rcases ht.2.eq_or_lt with h2 | h2
    · rw [h2]; exact frontier_subset_closure hfb'
    exact subset_closure ((hiff t).2 ⟨h1, h2⟩)
  have hTin : ∀ t ∈ Ioo a b, |t| < T := fun t ht => by
    by_contra hle
    exact hT x hx s hs t (not_lt.1 hle) ((hiff t).2 ht)
  have haT : -T ≤ a := by
    by_contra hlt; push Not at hlt
    have := hTin (-T) ⟨hlt, by linarith⟩
    rw [abs_neg, abs_of_nonneg hT0] at this; exact lt_irrefl _ this
  have hbT : b ≤ T := by
    by_contra hlt; push Not at hlt
    have := hTin T ⟨by linarith, hlt⟩
    rw [abs_of_nonneg hT0] at this; exact lt_irrefl _ this
  obtain ⟨t₀, ht₀, hp₀P, hp₀Ω, hp₀U⟩ := hback x hx s hs
  have ht₀a : t₀ < a := by
    by_contra hle; push Not at hle
    exact hp₀Ω (hin t₀ ⟨hle, by linarith⟩)
  refine ⟨t₀, a, b, ht₀a, hab, by linarith, fun t ht => (hiff t).1 ht, hin, hfa, hfb', hp₀P, hp₀Ω,
    fun t ht => ?_⟩
  rcases le_or_gt t 0 with h | h
  · exact hp₀U t ⟨ht.1, h⟩
  · exact hΩU (hin t ⟨by linarith, ht.2⟩)

end Upper

section Hyperbolic

open MathlibExt.Analysis.Scattering.HyperbolicBackground3D
open MathlibExt.Analysis.Scattering.HyperbolicSimple3D
open MathlibExt.Analysis.Scattering.HyperbolicRayUpper3D
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D
  (contDiff_ballDefining ball_eq_ballDefining)

variable {R : ℝ} (hR : 0 < R)

/-- **The quadratic ray upper bound with slack on the hyperbolic ball, unconditional.** As
`HyperbolicRayUpper3D.rayTensor_le_hyp`, with `d_g ≤ d_{g₀} + η` on `∂Ω × ∂Ω`:
`I f ≤ C₀ M² + C₁ η`. -/
theorem rayTensor_le_hyp_add {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ') (hρ'2 : ρ' < 1 / 2)
    (hρ'R : ρ' ≤ R) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ,
      (∀ i j, ContDiff ℝ 1 (f i j)) → (∀ i j x, f i j x ≠ 0 → x ∈ ball (0 : E3) ρ) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ i j, ∀ m : ℕ, m ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) → ∀ η : ℝ, 0 ≤ η →
      (∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
        riemDist (closure (ball (0 : E3) ρ)) (perturbedMetric hypMu f) p p' ≤
          riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p' + η) →
      ∀ x ∈ ball (0 : E3) ρ, ∀ s : E3, ‖s‖ = 1 →
        rayTensor contDiff_hypMu hR f x s ≤ C₀ * M ^ 2 + C₁ * η := by
  set ρ₂ := (ρ + ρ') / 2
  have h1 : ρ < ρ₂ := by simp only [ρ₂]; linarith
  have h2 : ρ₂ < ρ' := by simp only [ρ₂]; linarith
  obtain ⟨C, hC, hcorr⟩ := radialCorrectorBound_hyp hR hρ h1 le_rfl h2 hρ'2 hρ'R
  exact rayTensor_le_of_riemDist_le_add contDiff_hypMu hR (contDiff_ballDefining ρ)
    (convexFoliation_hyp hR ρ) (ball_eq_ballDefining hρ)
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
    (by rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_hyp hR (by linarith) (by linarith))
    (isSimpleOn_hyp_ball hR (by linarith) hρ'2 hρ'R)
    (by rw [closure_ball 0 hρ.ne']; exact closedBall_subset_ball hρρ') hC hcorr
    (hback_hyp hR hρ h1 le_rfl h2 hρ'2 hρ'R)

end Hyperbolic

end

end MathlibExt.Analysis.Scattering.RaySlackUpper3D

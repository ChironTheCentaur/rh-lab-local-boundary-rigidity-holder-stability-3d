/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D

/-!
# Jet bounds for the pull-back of a near-background metric by a near-identity map (BR-STAB-3D S3b-2)

Background `g₀ = e^{2m(x₀)} δ` (`m` smooth). Let `G = g⁻¹` be a smooth cometric with
`‖D^j (G - G₀)‖ ≤ δ` for `j ≤ N` (everywhere) and `Φ : ℝ³ → ℝ³` a smooth map with
`‖D^k (Φ - id)‖ ≤ θ ≤ 1/2` for `k ≤ N + 1` (everywhere). Then on `closedBall 0 ρ` the tensor
`f = Φ^* g - g₀` satisfies `‖Dⁿ f_{ij}‖ ≤ K (θ + δ)` for `n ≤ N`, with `K` depending only on
`m, ρ, N` (`exists_pullTensor_small`).

This is the second half of `SemigeodesicGaugeSmallHyp3D.exists_gaugeSmall_height` with the gauge
`ψ` replaced by an arbitrary near-identity map and `16` by any `N ≤ 16`. It is used twice in S3b:
with `N = 16`, `θ = O(δ)` for the cut-off gauge (`C¹⁶` smallness), and with `N = 1`, `δ = 0`
(`G = G₀`), `θ = O(η^{1/8})` for the gauge defect on the cut-off annulus.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.PullbackJetSmall3D

open Real Metric Set Filter Function
open scoped RealInnerProductSpace NNReal Nat
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.MetricFieldDifference
open MathlibExt.Analysis.Scattering.MetricFieldDifferenceBg
open MathlibExt.Analysis.Scattering.SemigeodesicGaugeC1Small3D
open MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmall3D
open MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D
open MathlibExt.Analysis.Calculus.CompDifference

open ContinuousLinearMap (compL compL_apply norm_compL_le)

noncomputable section

local notation "E3" => Ed 3

local instance instNACGEnd3 : NormedAddCommGroup (E3 →L[ℝ] E3) := inferInstance
local instance instNSEnd3 : NormedSpace ℝ (E3 →L[ℝ] E3) := inferInstance

variable (m : ℝ → ℝ)

/-- The pulled-back tensor `(Φ^* g - g₀)_{ij}(y) = g(Φ y)(DΦ eᵢ, DΦ eⱼ) - e^{2m(y₀)} δᵢⱼ`. -/
def pullTensor (gL : E3 → E3 →L[ℝ] E3) (Φ : E3 → E3) (i j : Fin 3) (y : E3) : ℝ :=
  ⟪gL (Φ y) (fderiv ℝ Φ y (ev i)), fderiv ℝ Φ y (ev j)⟫ -
    (if i = j then Real.exp (2 * m (y 0)) else 0)

/-! ## Jets of a near-identity map -/

/-- Jets of `Φ` from global bounds on `Φ - id` up to order `N + 1`. -/
theorem near_id_jet_bounds {Φ : E3 → E3} (hΦc : ∀ n : ℕ, ContDiff ℝ n Φ) {N : ℕ} {θ : ℝ}
    (hθ : θ ≤ 1) (hd : ∀ k ≤ N + 1, ∀ y, ‖iteratedFDeriv ℝ k (fun y => Φ y - y) y‖ ≤ θ) (x : E3) :
    (∀ n ≤ N, ‖iteratedFDeriv ℝ n
      (fun y => fderiv ℝ Φ y - ContinuousLinearMap.id ℝ E3) x‖ ≤ θ) ∧
    (∀ n ≤ N, ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ Φ y) x‖ ≤ 2) ∧
    (∀ n, 1 ≤ n → n ≤ N → ‖iteratedFDeriv ℝ n Φ x‖ ≤ 2) := by
  have hPbb : ∀ n ≤ N, ‖iteratedFDeriv ℝ n
      (fun y => fderiv ℝ Φ y - ContinuousLinearMap.id ℝ E3) x‖ ≤ θ := by
    intro n hn
    have hev : (fun y => fderiv ℝ Φ y - ContinuousLinearMap.id ℝ E3) =
        fun y => fderiv ℝ (fun z => Φ z - z) y := by
      funext y
      rw [fderiv_fun_sub (f := Φ) (g := fun z : E3 => z) ((hΦc 1).differentiable (by simp) y)
        differentiableAt_fun_id, fderiv_fun_id]
    rw [hev, norm_iteratedFDeriv_fderiv]
    exact hd (n + 1) (by omega) x
  refine ⟨hPbb, fun n hn => ?_, fun n hn1 hn => ?_⟩
  · have hPeq : (fun y => fderiv ℝ Φ y) =
        fun y => (fderiv ℝ Φ y - ContinuousLinearMap.id ℝ E3) + ContinuousLinearMap.id ℝ E3 := by
      funext y; simp
    rcases n with _ | n
    · rw [norm_iteratedFDeriv_zero]
      have h0 := hPbb 0 (Nat.zero_le _); rw [norm_iteratedFDeriv_zero] at h0
      have := norm_add_le (fderiv ℝ Φ x - ContinuousLinearMap.id ℝ E3)
        (ContinuousLinearMap.id ℝ E3)
      have h1 : ‖ContinuousLinearMap.id ℝ E3‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      simp only [sub_add_cancel] at this
      linarith
    · rw [hPeq, iteratedFDeriv_succ_add_const]
      exact ((hPbb (n + 1) hn).trans hθ).trans (by norm_num)
  · have hsum : Φ = (fun y : E3 => y) + fun y => Φ y - y := by funext y; simp
    rw [hsum, iteratedFDeriv_add_apply (f := fun y : E3 => y) (g := fun y => Φ y - y)
      (contDiff_id (n := n)).contDiffAt ((hΦc n).sub contDiff_id).contDiffAt]
    refine (norm_add_le _ _).trans ?_
    have e1 := norm_iteratedFDeriv_id_le (E := E3) hn1 x
    have e2 := (hd n (by omega) x).trans hθ
    linarith

/-! ## The main bound -/

/-- **Jet bound for `Φ^* g - g₀`** (S3b-2 core). For `N ≤ 16` and `ρ > 0` there are `K ≥ 0` and
`δ₂ > 0` such that, whenever `G` is a smooth cometric with `‖D^j (G - G₀)‖ ≤ δ ≤ δ₂` (`j ≤ N`),
`gL ∘ G = id`, and `Φ` is smooth with `‖D^k (Φ - id)‖ ≤ θ ≤ 1/2` (`k ≤ N + 1`, everywhere), then
`‖Dⁿ (Φ^* g - g₀)_{ij}(x)‖ ≤ K (θ + δ)` for `n ≤ N`, `‖x‖ ≤ ρ`. -/
theorem exists_pullTensor_small (hm : ContDiff ℝ (⊤ : ℕ∞) m) {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ}
    (hN : N ≤ 16) :
    ∃ K δ₂ : ℝ, 0 ≤ K ∧ 0 < δ₂ ∧ ∀ (G gL : E3 → E3 →L[ℝ] E3) (δ θ : ℝ), δ ≤ δ₂ →
      ContDiff ℝ (⊤ : ℕ∞) G → (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j (fun y => G y - heightCometric m y) x‖ ≤ δ) →
      ∀ Φ : E3 → E3, (∀ n : ℕ, ContDiff ℝ n Φ) → θ ≤ 1 / 2 →
      (∀ k ≤ N + 1, ∀ y, ‖iteratedFDeriv ℝ k (fun y => Φ y - y) y‖ ≤ θ) →
      ∀ x : E3, ‖x‖ ≤ ρ → ∀ n ≤ N, ∀ i j : Fin 3,
        ‖iteratedFDeriv ℝ n (pullTensor m gL Φ i j) x‖ ≤ K * (θ + δ) := by
  have htop : ∀ n : ℕ, ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n => by
    exact_mod_cast le_top
  obtain ⟨Cg, δ₂, hCg, hδ₂, hinvl⟩ := exists_localInverse hm hρ N
  set wF : E3 → ℝ := fun y => locBump hρ y * Real.exp (2 * m (y 0))
  set F : E3 → E3 →L[ℝ] E3 := fun y => wF y • ContinuousLinearMap.id ℝ E3
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F :=
    ((contDiff_locBump hρ).mul (contDiff_expHeight hm)).smul contDiff_const
  have hFb : IsBoundedContDiff 17 F := isBoundedContDiff_of_compact_support hFs (R := ρ + 2)
    (fun y hy => by simp [F, wF, locBump_eq_zero hρ y hy]) 17
  obtain ⟨BF, hBF0, hBF⟩ := exists_uniform_bound hFb.2
  have hFeq : ∀ y : E3, ‖y‖ ≤ ρ + 1 → F y = metric0 m y := fun y hy => by
    have hχ : locBump hρ y = 1 := (locBump hρ).one_of_mem_closedBall (by
      simpa [locBump, mem_closedBall, dist_zero_right] using hy)
    simp [F, wF, hχ, metric0]
  obtain ⟨Ccd, hCcd0, hcd⟩ := compDiffBound N E3 E3 (E3 →L[ℝ] E3) (max BF 2)
  obtain ⟨Be, hBe0, hBe⟩ := exists_bound_iteratedFDeriv_on (contDiff_metric0 hm)
    (isCompact_closedBall (0 : E3) ρ) 16
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = (16 ! : ℝ) * Cg * 2 ^ 16 + Ccd := ⟨_, rfl⟩
  have hA00 : 0 ≤ A0 := by rw [hA0]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ 16 * (2 ^ 16 * (A0 * 2) * 2) +
      (2 ^ 16 * (2 ^ 16 * Be * 2) + 2 ^ 16 * Be) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K, δ₂, hK0, hδ₂, fun G gL δ θ hδ hGs hgG hGb Φ hΦc hθ hd x hx => ?_⟩
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hGb 0 (Nat.zero_le _) 0)
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans (hd 0 (Nat.zero_le _) 0)
  obtain ⟨gl, hgls, hggl, hglb⟩ := hinvl G gL δ hδ hGs hgG hGb
  obtain ⟨hPbb, hP2, hΦd⟩ := near_id_jet_bounds hΦc (hθ.trans (by norm_num)) hd x
  have hΦy : ∀ y, ‖Φ y - y‖ ≤ θ := fun y => by
    have := hd 0 (Nat.zero_le _) y
    rwa [norm_iteratedFDeriv_zero] at this
  have hΦxn : ‖Φ x‖ ≤ ρ + 1 := by
    have := norm_le_norm_add_norm_sub' (Φ x) x
    linarith [hΦy x]
  -- the composition-difference term `F ∘ Φ - F`
  have hcdb := hcd F Φ (fun y => y) θ (hFs.of_le (htop _)) (hΦc N) contDiff_id
    (fun j hj1 hj y => (hBF j (by omega) y).trans (le_max_left _ _))
    (fun i hi1 hi y => ((near_id_jet_bounds hΦc (hθ.trans (by norm_num)) hd y).2.2 i hi1
      hi).trans (le_max_right _ _))
    (fun i hi1 hi y => (norm_iteratedFDeriv_id_le (E := E3) hi1 y).trans
      ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _)))
    (fun i hi y => hd i (by omega) y)
  -- `Ab = g ∘ Φ - g₀` near `x`
  set Ab : E3 → E3 →L[ℝ] E3 := fun y => (gl (Φ y) - metric0 m (Φ y)) + (F (Φ y) - F y)
  have hAbc : ContDiff ℝ 16 Ab :=
    (((hgls.sub (contDiff_metric0 hm)).of_le (htop _)).comp (hΦc 16)).add
      (((hFs.of_le (htop _)).comp (hΦc 16)).sub (hFs.of_le (htop _)))
  have hAbb : ∀ k ≤ N, ‖iteratedFDeriv ℝ k Ab x‖ ≤ A0 * (θ + δ) := by
    intro k hk
    have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ 16 := by exact_mod_cast hk.trans hN
    have c1 : ContDiff ℝ k (fun y => gl (Φ y) - metric0 m (Φ y)) :=
      (((hgls.sub (contDiff_metric0 hm)).of_le (htop _)).comp (hΦc 16)).of_le hk'
    have c2 : ContDiff ℝ k (fun y => F (Φ y) - F y) :=
      ((((hFs.of_le (htop _)).comp (hΦc 16)).sub (hFs.of_le (htop _)))).of_le hk'
    rw [show Ab = (fun y => gl (Φ y) - metric0 m (Φ y)) + fun y => F (Φ y) - F y from rfl,
      iteratedFDeriv_add_apply c1.contDiffAt c2.contDiffAt]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖iteratedFDeriv ℝ k (fun y => gl (Φ y) - metric0 m (Φ y)) x‖ ≤
        (16 ! : ℝ) * (Cg * δ) * 2 ^ 16 := by
      have hcomp : (fun y => gl (Φ y) - metric0 m (Φ y)) = (fun z => gl z - metric0 m z) ∘ Φ :=
        rfl
      rw [hcomp]
      refine (norm_iteratedFDeriv_comp_le ((hgls.sub (contDiff_metric0 hm)).of_le
        (htop _) : ContDiff ℝ k (fun z => gl z - metric0 m z)) (hΦc k) le_rfl x
        (C := Cg * δ) (D := 2) (fun i hi => hglb i (by omega) (Φ x) hΦxn)
        (fun i hi1 hi => (hΦd i hi1 (by omega)).trans ?_)).trans ?_
      · calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hi1
      · have hf : (k ! : ℝ) ≤ 16 ! := by exact_mod_cast Nat.factorial_le (hk.trans hN)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hf (by positivity))
          (pow_le_pow_right₀ (by norm_num) (hk.trans hN)) (by positivity) (by positivity)
    have h2 := hcdb k hk x
    have : (16 ! : ℝ) * (Cg * δ) * 2 ^ 16 + Ccd * θ ≤ A0 * (θ + δ) := by
      rw [hA0]
      have h16 : (0 : ℝ) ≤ (16 ! : ℝ) * Cg * 2 ^ 16 := by positivity
      nlinarith [mul_nonneg h16 hθ0, mul_nonneg hCcd0 hδ0]
    linarith
  have hg0b : ∀ k ≤ N, ‖iteratedFDeriv ℝ k (metric0 m) x‖ ≤ Be := fun k hk =>
    hBe k (hk.trans hN) x (by simpa [mem_closedBall, dist_zero_right] using hx)
  -- the local identity
  have hgΦ : ∀ᶠ y in nhds x, gL (Φ y) = metric0 m y + Ab y := by
    filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball (0 : E3) (ρ + 1 / 2) by
      rw [mem_ball_zero_iff]; linarith)] with y hy
    have hyn : ‖y‖ < ρ + 1 / 2 := mem_ball_zero_iff.mp hy
    have hΦyn : ‖Φ y‖ ≤ ρ + 1 := by
      have := norm_le_norm_add_norm_sub' (Φ y) y
      linarith [hΦy y]
    simp only [Ab, hFeq (Φ y) hΦyn, hFeq y (by linarith), ← hggl (Φ y) hΦyn]
    abel
  have hT3eq : ∀ i j : Fin 3, pullTensor m gL Φ i j =ᶠ[nhds x]
      threeTerm i j (fun y => fderiv ℝ Φ y) (fun y => fderiv ℝ Φ y - ContinuousLinearMap.id ℝ E3)
        Ab (metric0 m) := by
    intro i j
    filter_upwards [hgΦ] with y hgy
    have hij : (if i = j then Real.exp (2 * m (y 0)) else 0) = ⟪metric0 m y (ev i), ev j⟫ := by
      rw [metric0, smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_left, inner_ev]
      split_ifs <;> simp
    simp only [pullTensor]
    rw [hij, hgy, inner_pullback_sub_eq_bg]
    simp only [threeTerm, pairForm_apply, compL_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply]
  have hPc : ContDiff ℝ 16 (fun y => fderiv ℝ Φ y) := (hΦc 17).fderiv_right (by norm_num)
  intro n hn i j
  rw [((hT3eq i j).iteratedFDeriv ℝ n).eq_of_nhds]
  refine (norm_iteratedFDeriv_threeTerm_le i j (hn.trans hN) hPc (hPc.sub contDiff_const) hAbc
    ((contDiff_metric0 hm).of_le (htop _)) x
    (fun k hk => hAbb k (by omega)) (fun k hk => hP2 k (by omega))
    (fun k hk => hPbb k (by omega)) (fun k hk => hg0b k (by omega))).trans ?_
  have hθδ : θ ≤ θ + δ := by linarith
  have e1 : 2 ^ 16 * (2 ^ 16 * (A0 * (θ + δ) * 2) * 2) =
      2 ^ 16 * (2 ^ 16 * (A0 * 2) * 2) * (θ + δ) := by ring
  have e2 : 2 ^ 16 * (2 ^ 16 * (Be * θ) * 2) + 2 ^ 16 * (Be * θ) ≤
      (2 ^ 16 * (2 ^ 16 * Be * 2) + 2 ^ 16 * Be) * (θ + δ) := by
    have hB : (0 : ℝ) ≤ 2 ^ 16 * (2 ^ 16 * Be * 2) + 2 ^ 16 * Be := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hθδ hB]
  rw [hK]; nlinarith

end

end MathlibExt.Analysis.Scattering.PullbackJetSmall3D

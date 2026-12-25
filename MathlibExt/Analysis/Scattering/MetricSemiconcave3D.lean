/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricPolarJoint3D
public import MathlibExt.Analysis.Scattering.LensStabilityPure3D
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Semiconcavity of the boundary distance by a rotated competitor (BR-STAB-3D, S3a-3)

For the quantitative lens step of boundary-rigidity stability we need, for every metric `g` of a
neighbourhood of the background, an UPPER second-order bound for `h ↦ d_g(z_h, y)` along great
circles `z_h = cos h x + sin h w` of the sphere `‖·‖ = ρ`, with constants that do not depend on `g`:
  `d_g(z_h, y) ≤ d_g(x, y) + h c + A h²`, `c` = the first variation (`HasSphereFirstVariation`).
This is the `hup` input of `LensStabilityPure3D.abs_sub_le_of_upper_lower`.

## Route
Let `γ` be a minimising `C¹` curve `x → y` on `[0, 1]` and assume that on `[0, ε]` it stays where
`g` is the conformal background `e^{2μ} δ` (`r < ‖·‖`), with speed between `m` and `S`. The
competitor is `σ_h(τ) = R_{h χ(τ)} γ(τ)`, `R_θ` the rotation by `θ` in `span(x, w)` (`planeRot`)
and `χ` a smooth cut-off equal to `1` at `0` and to `0` on `[ε, ∞)`. Rotations keep norms, so `σ_h`
stays in the closed ball, joins `z_h` to `y`, and agrees with `γ` on `[ε, 1]`. On `[0, ε]` its
speed is `Ψ(h, data(τ))`, `Ψ = rotSpeed` an explicit smooth function of
`(h, χ, χ', γ, γ', x, w)`, and the data lie in a fixed compact set (`rotData`), so a pointwise
second-order Taylor bound in `h` holds with constants independent of `g`, `γ` and the pair
(`exists_rotSpeed_taylor`, by compactness as in `exists_taylor2_sphereCurve`). Integrating,
`d(z_h, y) ≤ L(σ_h) ≤ d(x, y) + h B + A h²` for some `B`; touching from above
(`eq_deriv_of_le_of_eq`) against the first variation identifies `B = c`. No differentiation
under the integral sign is needed.

## Main results
* `norm_planeRot`, `planeRot_self`, `hasDerivAt_planeRot_comp`: the plane rotation.
* `exists_rotSpeed_taylor`: uniform pointwise Taylor bound for the rotated speed.
* `exists_riemDist_upper_rotated`: the semiconcavity bound, with `A`, `h₀` depending only on
  `μ, ρ, ε, m, S` (quantified before the metric, the pair and the curve).

No novelty is claimed: on paper this is the standard semiconcavity of distance functions
(Stefanov–Uhlmann 2004/2005 use it in this setting); first formalization at most.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.MetricSemiconcave3D

open Real Set Filter _root_.Topology Metric
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.LensStabilityPure3D

variable {d : ℕ}

/-! ## Rotation in the plane `span(x, w)` -/

/-- In-plane part `⟨x,z⟩ x + ⟨w,z⟩ w` (unnormalised). -/
def rotP (x w z : Ed d) : Ed d := ⟪x, z⟫ • x + ⟪w, z⟫ • w
def rotQ (x w z : Ed d) : Ed d := ⟪x, z⟫ • w - ⟪w, z⟫ • x

def planeRot (ρ θ : ℝ) (x w z : Ed d) : Ed d :=
  z + ((cos θ - 1) / ρ ^ 2) • rotP x w z + (sin θ / ρ ^ 2) • rotQ x w z

def planeRotD (ρ θ : ℝ) (x w z : Ed d) : Ed d :=
  (-sin θ / ρ ^ 2) • rotP x w z + (cos θ / ρ ^ 2) • rotQ x w z

lemma planeRot_zero (ρ : ℝ) (x w z : Ed d) : planeRot ρ 0 x w z = z := by
  simp [planeRot]

lemma planeRot_self {ρ θ : ℝ} {x w : Ed d} (hρ : ρ ≠ 0) (hx : ‖x‖ = ρ) (hxw : ⟪x, w⟫ = 0) :
    planeRot ρ θ x w x = Real.cos θ • x + Real.sin θ • w := by
  have hxx : ⟪x, x⟫ = ρ ^ 2 := by rw [real_inner_self_eq_norm_sq, hx]
  have hwx : ⟪w, x⟫ = 0 := by rw [real_inner_comm]; exact hxw
  simp only [planeRot, rotP, rotQ, hxx, hwx, zero_smul, add_zero, sub_zero, smul_smul]
  have h2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  rw [div_mul_cancel₀ _ h2, div_mul_cancel₀ _ h2, sub_smul, one_smul]
  abel

lemma norm_planeRot {ρ : ℝ} (θ : ℝ) {x w : Ed d} (hρ : ρ ≠ 0) (hx : ‖x‖ = ρ) (hw : ‖w‖ = ρ)
    (hxw : ⟪x, w⟫ = 0) (z : Ed d) : ‖planeRot ρ θ x w z‖ = ‖z‖ := by
  have hxx : ⟪x, x⟫ = ρ ^ 2 := by rw [real_inner_self_eq_norm_sq, hx]
  have hww : ⟪w, w⟫ = ρ ^ 2 := by rw [real_inner_self_eq_norm_sq, hw]
  have hwx : ⟪w, x⟫ = 0 := by rw [real_inner_comm]; exact hxw
  set a := ⟪x, z⟫
  set b := ⟪w, z⟫
  have hza : ⟪z, x⟫ = a := real_inner_comm _ _
  have hzb : ⟪z, w⟫ = b := real_inner_comm _ _
  have key : ⟪planeRot ρ θ x w z, planeRot ρ θ x w z⟫ = ⟪z, z⟫ := by
    simp only [planeRot, rotP, rotQ, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, hxx, hww, hxw, hwx, hza, hzb]
    have h2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
    have hcs := Real.cos_sq_add_sin_sq θ
    field_simp
    linear_combination (a ^ 2 + b ^ 2) * ρ ^ 2 * hcs
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at key
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 key

def rotPL (x w : Ed d) : Ed d →L[ℝ] Ed d :=
  (innerSL ℝ x).smulRight x + (innerSL ℝ w).smulRight w
def rotQL (x w : Ed d) : Ed d →L[ℝ] Ed d :=
  (innerSL ℝ x).smulRight w - (innerSL ℝ w).smulRight x

lemma rotPL_apply (x w z : Ed d) : rotPL x w z = rotP x w z := by simp [rotPL, rotP]
lemma rotQL_apply (x w z : Ed d) : rotQL x w z = rotQ x w z := by simp [rotQL, rotQ]

lemma hasDerivAt_planeRot_comp {ρ : ℝ} (x w : Ed d) {θ : ℝ → ℝ} {c : ℝ → Ed d} {θ' : ℝ}
    {c' : Ed d} {τ : ℝ} (hθ : HasDerivAt θ θ' τ) (hc : HasDerivAt c c' τ) :
    HasDerivAt (fun t => planeRot ρ (θ t) x w (c t))
      (planeRot ρ (θ τ) x w c' + θ' • planeRotD ρ (θ τ) x w (c τ)) τ := by
  have hP : HasDerivAt (fun t => rotP x w (c t)) (rotP x w c') τ := by
    have := (rotPL x w).hasFDerivAt.comp_hasDerivAt τ hc
    simpa [Function.comp_def, rotPL_apply] using this
  have hQ : HasDerivAt (fun t => rotQ x w (c t)) (rotQ x w c') τ := by
    have := (rotQL x w).hasFDerivAt.comp_hasDerivAt τ hc
    simpa [Function.comp_def, rotQL_apply] using this
  have h1 : HasDerivAt (fun t => (Real.cos (θ t) - 1) / ρ ^ 2) (-Real.sin (θ τ) * θ' / ρ ^ 2) τ :=
    ((hθ.cos).sub_const 1).div_const _
  have h2 : HasDerivAt (fun t => Real.sin (θ t) / ρ ^ 2) (Real.cos (θ τ) * θ' / ρ ^ 2) τ :=
    (hθ.sin).div_const _
  have := (hc.add (h1.smul hP)).add (h2.smul hQ)
  convert this using 1
  · funext t; simp [planeRot]
  · simp only [planeRot, planeRotD, smul_add, smul_smul]
    module

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}

lemma contDiff_planeRot_comp {ρ : ℝ} {θ : E → ℝ} {x w z : E → Ed d} (hθ : ContDiff ℝ n θ)
    (hx : ContDiff ℝ n x) (hw : ContDiff ℝ n w) (hz : ContDiff ℝ n z) :
    ContDiff ℝ n (fun e => planeRot ρ (θ e) (x e) (w e) (z e)) := by
  unfold planeRot rotP rotQ
  have hc : ContDiff ℝ n (fun e => Real.cos (θ e)) := Real.contDiff_cos.comp hθ
  have hs : ContDiff ℝ n (fun e => Real.sin (θ e)) := Real.contDiff_sin.comp hθ
  have hxz : ContDiff ℝ n (fun e => ⟪x e, z e⟫) := hx.inner ℝ hz
  have hwz : ContDiff ℝ n (fun e => ⟪w e, z e⟫) := hw.inner ℝ hz
  exact (hz.add (((hc.sub contDiff_const).div_const _).smul ((hxz.smul hx).add (hwz.smul hw)))).add
    ((hs.div_const _).smul ((hxz.smul hw).sub (hwz.smul hx)))

lemma contDiff_planeRotD_comp {ρ : ℝ} {θ : E → ℝ} {x w z : E → Ed d} (hθ : ContDiff ℝ n θ)
    (hx : ContDiff ℝ n x) (hw : ContDiff ℝ n w) (hz : ContDiff ℝ n z) :
    ContDiff ℝ n (fun e => planeRotD ρ (θ e) (x e) (w e) (z e)) := by
  unfold planeRotD rotP rotQ
  have hc : ContDiff ℝ n (fun e => Real.cos (θ e)) := Real.contDiff_cos.comp hθ
  have hs : ContDiff ℝ n (fun e => Real.sin (θ e)) := Real.contDiff_sin.comp hθ
  have hxz : ContDiff ℝ n (fun e => ⟪x e, z e⟫) := hx.inner ℝ hz
  have hwz : ContDiff ℝ n (fun e => ⟪w e, z e⟫) := hw.inner ℝ hz
  exact ((hs.neg.div_const _).smul ((hxz.smul hx).add (hwz.smul hw))).add
    ((hc.div_const _).smul ((hxz.smul hw).sub (hwz.smul hx)))

end Smooth

/-- Parameters `(h, s, s', p, v, x, w)` of the rotated speed. -/
abbrev RotPar (d : ℕ) := ℝ × ℝ × ℝ × Ed d × Ed d × Ed d × Ed d

/-- The velocity `R_{hs} v + h s' R'_{hs} p` of the rotated curve. -/
def rotVel (ρ : ℝ) (q : RotPar d) : Ed d :=
  planeRot ρ (q.1 * q.2.1) q.2.2.2.2.2.1 q.2.2.2.2.2.2 q.2.2.2.2.1 +
    (q.1 * q.2.2.1) • planeRotD ρ (q.1 * q.2.1) q.2.2.2.2.2.1 q.2.2.2.2.2.2 q.2.2.2.1

/-- The conformal speed `e^{μ(R_{hs} p)} ‖R_{hs} v + h s' R'_{hs} p‖` of the rotated curve. -/
def rotSpeed (μ : Ed d → ℝ) (ρ : ℝ) (q : RotPar d) : ℝ :=
  Real.exp (μ (planeRot ρ (q.1 * q.2.1) q.2.2.2.2.2.1 q.2.2.2.2.2.2 q.2.2.2.1)) * ‖rotVel ρ q‖

lemma contDiff_rotVel (ρ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rotVel (d := d) ρ) := by
  have hθ : ContDiff ℝ (⊤ : ℕ∞) (fun q : RotPar d => q.1 * q.2.1) := by fun_prop
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun q : RotPar d => q.2.2.2.2.2.1) := by fun_prop
  have hw : ContDiff ℝ (⊤ : ℕ∞) (fun q : RotPar d => q.2.2.2.2.2.2) := by fun_prop
  have hv : ContDiff ℝ (⊤ : ℕ∞) (fun q : RotPar d => q.2.2.2.2.1) := by fun_prop
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun q : RotPar d => q.2.2.2.1) := by fun_prop
  have hk : ContDiff ℝ (⊤ : ℕ∞) (fun q : RotPar d => q.1 * q.2.2.1) := by fun_prop
  exact (contDiff_planeRot_comp hθ hx hw hv).add (hk.smul (contDiff_planeRotD_comp hθ hx hw hp))

lemma contDiffOn_rotSpeed {μ : Ed d → ℝ} (hμ : ContDiff ℝ 2 μ) (ρ : ℝ) :
    ContDiffOn ℝ 2 (rotSpeed μ ρ) {q | rotVel ρ q ≠ 0} := by
  intro q hq
  have hθ : ContDiff ℝ 2 (fun q : RotPar d => q.1 * q.2.1) := by fun_prop
  have hx : ContDiff ℝ 2 (fun q : RotPar d => q.2.2.2.2.2.1) := by fun_prop
  have hw : ContDiff ℝ 2 (fun q : RotPar d => q.2.2.2.2.2.2) := by fun_prop
  have hp : ContDiff ℝ 2 (fun q : RotPar d => q.2.2.2.1) := by fun_prop
  have h1 : ContDiff ℝ 2 (fun q : RotPar d =>
      Real.exp (μ (planeRot ρ (q.1 * q.2.1) q.2.2.2.2.2.1 q.2.2.2.2.2.2 q.2.2.2.1))) :=
    Real.contDiff_exp.comp (hμ.comp (contDiff_planeRot_comp hθ hx hw hp))
  have h2 : ContDiffAt ℝ 2 (fun q : RotPar d => ‖rotVel ρ q‖) q :=
    (contDiffAt_norm ℝ hq).comp q ((contDiff_rotVel ρ).of_le (m := ((2 : ℕ) : WithTop ℕ∞))
      (WithTop.coe_le_coe.2 le_top)).contDiffAt
  exact (h1.contDiffAt.mul h2).contDiffWithinAt


lemma isOpen_rotVel_ne (ρ : ℝ) : IsOpen {q : RotPar d | rotVel ρ q ≠ 0} :=
  isOpen_ne_fun (contDiff_rotVel ρ).continuous continuous_const

/-- The `h`-free data set: `s ∈ [0,1]`, `|s'| ≤ B`, `‖p‖ ≤ ρ`, `m ≤ ‖v‖ ≤ S`, `‖x‖, ‖w‖ ≤ ρ`. -/
def rotData (ρ B m S : ℝ) : Set (ℝ × ℝ × Ed d × Ed d × Ed d × Ed d) :=
  Icc 0 1 ×ˢ (Icc (-B) B ×ˢ (Metric.closedBall 0 ρ ×ˢ
    ((Metric.closedBall 0 S ∩ {v | m ≤ ‖v‖}) ×ˢ (Metric.closedBall 0 ρ ×ˢ Metric.closedBall 0 ρ))))

lemma isCompact_rotData (ρ B m S : ℝ) : IsCompact (rotData (d := d) ρ B m S) :=
  isCompact_Icc.prod (isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    (((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))))

set_option maxHeartbeats 1000000 in
-- the compactness bound on `D²Ψ` elaborates over a seven-fold product type
/-- **Uniform second-order Taylor bound in `h` for the rotated speed.** -/
theorem exists_rotSpeed_taylor {μ : Ed d → ℝ} (hμ : ContDiff ℝ 2 μ) (ρ B : ℝ) {m : ℝ}
    (hm : 0 < m) (S : ℝ) :
    ∃ M δ : ℝ, 0 ≤ M ∧ 0 < δ ∧ ∀ a ∈ rotData (d := d) ρ B m S, ∀ h : ℝ, |h| ≤ δ →
      ((h, a) : RotPar d) ∈ {q : RotPar d | rotVel ρ q ≠ 0} ∧
      rotSpeed μ ρ (h, a) ≤ rotSpeed μ ρ (0, a) +
        h * fderiv ℝ (rotSpeed μ ρ) (0, a) (1, 0) + M * h ^ 2 := by
  set O := {q : RotPar d | rotVel ρ q ≠ 0}
  have hO : IsOpen O := isOpen_rotVel_ne ρ
  have hΦ := contDiffOn_rotSpeed (d := d) hμ ρ
  set T := (fun a => ((0 : ℝ), a) : _ → RotPar d) '' rotData (d := d) ρ B m S
  have hTc : IsCompact T := (isCompact_rotData ρ B m S).image (by fun_prop)
  have hTO : T ⊆ O := by
    rintro _ ⟨a, ha, rfl⟩
    have hv : m ≤ ‖a.2.2.2.1‖ := ha.2.2.2.1.2
    change rotVel ρ _ ≠ 0
    simp only [rotVel, zero_mul, planeRot_zero, zero_smul, add_zero]
    intro h0; rw [h0, norm_zero] at hv; linarith
  obtain ⟨δ, hδ, hδO⟩ := hTc.exists_cthickening_subset_open hO hTO
  set K2 := Metric.cthickening δ T
  have hK2c : IsCompact K2 := hTc.cthickening
  have hcont : ContinuousOn (fun q => fderiv ℝ (fderiv ℝ (rotSpeed μ ρ)) q) O :=
    ((hΦ.fderiv_of_isOpen hO (m := 1) (by norm_num)).fderiv_of_isOpen hO
      (m := 0) (by norm_num)).continuousOn
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn
    (E := RotPar d →L[ℝ] RotPar d →L[ℝ] ℝ) hK2c (hcont.mono hδO)
  refine ⟨max M 0, δ, le_max_right _ _, hδ, fun a ha h hh => ?_⟩
  set e : RotPar d := (1, 0) with he_def
  set q0 : RotPar d := (0, a) with hq0
  have hb : ((h, a) : RotPar d) = q0 + h • e := by
    rw [hq0, he_def]; ext <;> simp
  have hba : ((h, a) : RotPar d) - q0 = h • e := by rw [hb]; abel
  have he1 : ‖e‖ = 1 := by simp [e]
  have hnorm : ‖((h, a) : RotPar d) - q0‖ = |h| := by
    rw [hba, norm_smul, Real.norm_eq_abs, he1, mul_one]
  have haT : q0 ∈ T := ⟨a, ha, rfl⟩
  have hsegK : segment ℝ q0 (h, a) ⊆ K2 :=
    ((convex_closedBall q0 δ).segment_subset (Metric.mem_closedBall_self hδ.le)
      (by rw [Metric.mem_closedBall, dist_eq_norm, hnorm]; exact hh)).trans
      (Metric.closedBall_subset_cthickening haT δ)
  have key := abs_taylor2_le hO hΦ (convex_segment _ _) (hsegK.trans hδO) (M := max M 0)
    (fun z hz => (hM z (hsegK hz)).trans (le_max_left _ _)) (left_mem_segment ℝ _ _)
    (right_mem_segment ℝ _ _)
  rw [hnorm, sq_abs, hba, map_smul, smul_eq_mul] at key
  refine ⟨hδO (hsegK (right_mem_segment ℝ _ _)), ?_⟩
  have := le_abs_self (rotSpeed μ ρ (h, a) - rotSpeed μ ρ q0 -
    h * fderiv ℝ (rotSpeed μ ρ) q0 e)
  linarith

/-! ## The cut-off -/

lemma deriv_smoothTransition_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    deriv Real.smoothTransition u = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun v => by
    rw [Real.smoothTransition.zero_of_nonpos hu]; exact Real.smoothTransition.nonneg v)

lemma deriv_smoothTransition_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    deriv Real.smoothTransition u = 0 :=
  IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun v => by
    rw [Real.smoothTransition.one_of_one_le hu]; exact Real.smoothTransition.le_one v)

lemma continuous_deriv_smoothTransition : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

lemma exists_bound_deriv_smoothTransition :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, |deriv Real.smoothTransition u| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_deriv_smoothTransition.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max C 0, le_max_right _ _, fun u => ?_⟩
  rcases le_or_gt u 0 with hu | hu
  · rw [deriv_smoothTransition_of_nonpos hu, abs_zero]; exact le_max_right _ _
  rcases le_or_gt 1 u with hu1 | hu1
  · rw [deriv_smoothTransition_of_one_le hu1, abs_zero]; exact le_max_right _ _
  exact (hC u ⟨hu.le, hu1.le⟩).trans (le_max_left _ _)

/-! ## The semiconcavity bound -/

set_option maxHeartbeats 1000000 in
-- one long proof with many integral side conditions over the same product type
theorem exists_riemDist_upper_rotated {μ : Ed d → ℝ} (hμ : ContDiff ℝ 2 μ) {ρ ε m S : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 0 < m) :
    ∃ A h₀ : ℝ, 0 ≤ A ∧ 0 < h₀ ∧ ∀ (r : ℝ) (g : AnisoMatR d) (x y w : Ed d) (γ : ℝ → Ed d)
      (c : ℝ),
      (∀ z : Ed d, r < ‖z‖ → ∀ v, riemSpeed g z v = Real.exp (μ z) * ‖v‖) →
      ‖x‖ = ρ → ‖w‖ = ρ → ⟪x, w⟫ = 0 →
      AdmissibleCurve (Metric.closedBall (0 : Ed d) ρ) x y γ →
      IntervalIntegrable (fun τ => riemSpeed g (γ τ) (deriv γ τ)) MeasureTheory.volume 0 1 →
      riemCurveLen g γ 0 1 = riemDist (Metric.closedBall (0 : Ed d) ρ) g x y →
      (∀ τ ∈ Icc 0 ε, r < ‖γ τ‖ ∧ m ≤ ‖deriv γ τ‖ ∧ ‖deriv γ τ‖ ≤ S) →
      HasDerivAt (fun h => riemDist (Metric.closedBall (0 : Ed d) ρ) g (sphereCurve x w h) y) c 0 →
      ∀ h : ℝ, |h| ≤ h₀ →
        riemDist (Metric.closedBall (0 : Ed d) ρ) g (sphereCurve x w h) y ≤
          riemDist (Metric.closedBall (0 : Ed d) ρ) g x y + h * c + A * h ^ 2 := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_bound_deriv_smoothTransition
  obtain ⟨M, δ, hM, hδ, H⟩ := exists_rotSpeed_taylor (d := d) hμ ρ (C₀ / ε) hm S
  refine ⟨M, δ, hM, hδ, ?_⟩
  intro r g x y w γ c hgout hx hw hxw hγ hint hlen hend hc
  have hρ0 : ρ ≠ 0 := hρ.ne'
  set Ω := Metric.closedBall (0 : Ed d) ρ
  set ch : ℝ → ℝ := fun τ => Real.smoothTransition (1 - τ / ε) with hch_def
  set ch' : ℝ → ℝ := fun τ => -(deriv Real.smoothTransition (1 - τ / ε)) / ε with hch'_def
  have hch : ∀ τ, HasDerivAt ch (ch' τ) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => 1 - τ / ε) (-(1 / ε)) τ := by
      simpa using ((hasDerivAt_id τ).div_const ε).const_sub 1
    have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      (1 - τ / ε)).hasDerivAt.comp τ h1
    have h3 : HasDerivAt ch (deriv Real.smoothTransition (1 - τ / ε) * -(1 / ε)) τ := h2
    convert h3 using 1
    show -(deriv Real.smoothTransition (1 - τ / ε)) / ε = _
    ring
  have hch'c : Continuous ch' :=
    ((continuous_deriv_smoothTransition.comp (by fun_prop)).neg).div_const _
  have hchc : Continuous ch := Real.smoothTransition.continuous.comp (by fun_prop)
  have hγ1 : ContDiff ℝ 1 γ := hγ.2.2.2
  have hγd : ∀ τ, HasDerivAt γ (deriv γ τ) τ := fun τ =>
    (hγ1.differentiable one_ne_zero τ).hasDerivAt
  have hγc : Continuous (deriv γ) := hγ1.continuous_deriv le_rfl
  set dat : ℝ → ℝ × ℝ × Ed d × Ed d × Ed d × Ed d :=
    fun τ => (ch τ, ch' τ, γ τ, deriv γ τ, x, w) with hdat_def
  have hdatc : Continuous dat := hchc.prodMk (hch'c.prodMk (hγ1.continuous.prodMk (hγc.prodMk
      (continuous_const.prodMk continuous_const))))
  have hzero : ∀ τ, ε ≤ τ → ch τ = 0 ∧ ch' τ = 0 := by
    intro τ hτ
    have hle : 1 - τ / ε ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hε]; linarith
    refine ⟨Real.smoothTransition.zero_of_nonpos hle, ?_⟩
    simp only [ch', deriv_smoothTransition_of_nonpos hle, neg_zero, zero_div]
  have hdatT : ∀ τ ∈ Icc 0 ε, dat τ ∈ rotData (d := d) ρ (C₀ / ε) m S := by
    intro τ hτ
    obtain ⟨-, hv1, hv2⟩ := hend τ hτ
    have hγρ : γ τ ∈ Ω := hγ.2.2.1 τ ⟨hτ.1, hτ.2.trans hε1⟩
    refine ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      abs_le.1 ?_, hγρ, ⟨by rwa [mem_closedBall_zero_iff], hv1⟩,
      by rw [mem_closedBall_zero_iff, hx], by rw [mem_closedBall_zero_iff, hw]⟩
    show |(-(deriv Real.smoothTransition (1 - τ / ε)) / ε)| ≤ C₀ / ε
    rw [neg_div, abs_neg, abs_div, abs_of_pos hε]
    exact div_le_div_of_nonneg_right (hC _) hε.le
  set D : ℝ → ℝ := fun τ => fderiv ℝ (rotSpeed μ ρ) ((0 : ℝ), dat τ) (1, 0) with hD_def
  set Bint := ∫ τ in (0 : ℝ)..ε, D τ
  -- continuity along the data
  have hO := isOpen_rotVel_ne (d := d) ρ
  have hΦ := contDiffOn_rotSpeed (d := d) hμ ρ
  have hΨc : ∀ h : ℝ, |h| ≤ δ → ContinuousOn (fun τ => rotSpeed μ ρ (h, dat τ)) (Icc 0 ε) := by
    intro h hh
    refine hΦ.continuousOn.comp (continuous_const.prodMk hdatc).continuousOn ?_
    intro τ hτ; exact (H _ (hdatT τ hτ) h hh).1
  have hDc : ContinuousOn D (Icc 0 ε) := by
    have hfd := hΦ.continuousOn_fderiv_of_isOpen hO (by norm_num)
    have : ContinuousOn (fun τ => fderiv ℝ (rotSpeed μ ρ) ((0 : ℝ), dat τ)) (Icc 0 ε) :=
      hfd.comp (continuous_const.prodMk hdatc).continuousOn
        (fun τ hτ => (H _ (hdatT τ hτ) 0 (by rw [abs_zero]; exact hδ.le)).1)
    exact this.clm_apply continuousOn_const
  have hIcc : uIcc (0 : ℝ) ε = Icc 0 ε := uIcc_of_le hε.le
  have hspeed0 : ∀ τ ∈ Icc 0 ε, riemSpeed g (γ τ) (deriv γ τ) = rotSpeed μ ρ (0, dat τ) := by
    intro τ hτ
    rw [hgout _ (hend τ hτ).1]
    simp [rotSpeed, rotVel, planeRot_zero, dat]
  have hmain : ∀ h : ℝ, |h| ≤ δ → riemDist Ω g (sphereCurve x w h) y ≤
      riemDist Ω g x y + h * Bint + M * ε * h ^ 2 := by
    intro h hh
    set σ : ℝ → Ed d := fun τ => planeRot ρ (h * ch τ) x w (γ τ) with hσ_def
    have hσd : ∀ τ, HasDerivAt σ (rotVel ρ (h, dat τ)) τ := fun τ =>
      hasDerivAt_planeRot_comp (ρ := ρ) x w ((hch τ).const_mul h) (hγd τ)
    have hσn : ∀ τ, ‖σ τ‖ = ‖γ τ‖ := fun τ => norm_planeRot _ hρ0 hx hw hxw _
    have hσadm : AdmissibleCurve Ω (sphereCurve x w h) y σ := by
      refine ⟨?_, ?_, fun τ hτ => ?_, ?_⟩
      · have h0 : ch 0 = 1 := by simp [ch, Real.smoothTransition.one]
        simp only [σ, h0, mul_one, hγ.1]
        rw [planeRot_self hρ0 hx hxw]; rfl
      · have := (hzero 1 hε1).1
        simp only [σ, this, mul_zero, planeRot_zero, hγ.2.1]
      · have := hγ.2.2.1 τ hτ
        rw [mem_closedBall_zero_iff] at this ⊢
        rw [hσn]; exact this
      · exact contDiff_planeRot_comp
          (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))
          contDiff_const contDiff_const hγ1
    have hderσ : ∀ τ, deriv σ τ = rotVel ρ (h, dat τ) := fun τ => (hσd τ).deriv
    -- the speed on the two pieces
    have hS1 : ∀ τ ∈ Icc 0 ε, riemSpeed g (σ τ) (deriv σ τ) = rotSpeed μ ρ (h, dat τ) := by
      intro τ hτ
      rw [hderσ, hgout _ (by rw [hσn]; exact (hend τ hτ).1)]
      rfl
    have hS2 : ∀ τ ∈ Icc ε 1, riemSpeed g (σ τ) (deriv σ τ) = riemSpeed g (γ τ) (deriv γ τ) := by
      intro τ hτ
      obtain ⟨h1, h2⟩ := hzero τ hτ.1
      rw [hderσ]
      simp [σ, rotVel, dat, h1, h2, planeRot_zero]
    -- integrability
    have hint1 : IntervalIntegrable (fun τ => rotSpeed μ ρ (h, dat τ)) MeasureTheory.volume 0 ε :=
      (hΨc h hh).intervalIntegrable_of_Icc hε.le
    have hint0 : IntervalIntegrable (fun τ => rotSpeed μ ρ (0, dat τ)) MeasureTheory.volume 0 ε :=
      (hΨc 0 (by rw [abs_zero]; exact hδ.le)).intervalIntegrable_of_Icc hε.le
    have hintD : IntervalIntegrable D MeasureTheory.volume 0 ε :=
      hDc.intervalIntegrable_of_Icc hε.le
    have hintγ2 : IntervalIntegrable (fun τ => riemSpeed g (γ τ) (deriv γ τ))
        MeasureTheory.volume ε 1 :=
      hint.mono_set (by
        rw [uIcc_of_le hε1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hε.le le_rfl)
    have hintγ1 : IntervalIntegrable (fun τ => riemSpeed g (γ τ) (deriv γ τ))
        MeasureTheory.volume 0 ε :=
      hint.mono_set (by
        rw [uIcc_of_le hε.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hε1)
    have hintσ1 : IntervalIntegrable (fun τ => riemSpeed g (σ τ) (deriv σ τ))
        MeasureTheory.volume 0 ε :=
      ((hΨc h hh).congr hS1).intervalIntegrable_of_Icc hε.le
    have hintσ2 : IntervalIntegrable (fun τ => riemSpeed g (σ τ) (deriv σ τ))
        MeasureTheory.volume ε 1 := by
      refine hintγ2.congr fun τ hτ => ?_
      rw [uIoc_of_le hε1] at hτ
      exact (hS2 τ ⟨hτ.1.le, hτ.2⟩).symm
    have hLσ : riemCurveLen g σ 0 1 = (∫ τ in (0 : ℝ)..ε, rotSpeed μ ρ (h, dat τ)) +
        ∫ τ in ε..1, riemSpeed g (γ τ) (deriv γ τ) := by
      unfold riemCurveLen
      rw [← intervalIntegral.integral_add_adjacent_intervals hintσ1 hintσ2]
      congr 1
      · exact intervalIntegral.integral_congr (by rw [hIcc]; exact hS1)
      · exact intervalIntegral.integral_congr (by rw [uIcc_of_le hε1]; exact hS2)
    have hLγ : riemCurveLen g γ 0 1 = (∫ τ in (0 : ℝ)..ε, rotSpeed μ ρ (0, dat τ)) +
        ∫ τ in ε..1, riemSpeed g (γ τ) (deriv γ τ) := by
      unfold riemCurveLen
      rw [← intervalIntegral.integral_add_adjacent_intervals hintγ1 hintγ2]
      congr 1
      exact intervalIntegral.integral_congr (by rw [hIcc]; exact hspeed0)
    have hpt : ∀ τ ∈ Icc 0 ε, rotSpeed μ ρ (h, dat τ) ≤
        rotSpeed μ ρ (0, dat τ) + h * D τ + M * h ^ 2 := fun τ hτ =>
      (H _ (hdatT τ hτ) h hh).2
    have hI := intervalIntegral.integral_mono_on hε.le hint1
      ((hint0.add (hintD.const_mul h)).add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_add (hint0.add (hintD.const_mul h)) intervalIntegrable_const,
      intervalIntegral.integral_add hint0 (hintD.const_mul h), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hI
    calc riemDist Ω g (sphereCurve x w h) y ≤ riemCurveLen g σ 0 1 :=
          riemDist_le_riemCurveLen hσadm
      _ ≤ riemCurveLen g γ 0 1 + h * Bint + M * ε * h ^ 2 := by
          rw [hLσ, hLγ]; nlinarith
      _ = riemDist Ω g x y + h * Bint + M * ε * h ^ 2 := by rw [hlen]
  -- touching from above identifies the linear coefficient
  have hφ : HasDerivAt (fun h : ℝ => riemDist Ω g x y + h * Bint + M * ε * h ^ 2) Bint 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const Bint).const_add (riemDist Ω g x y)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (M * ε))
    convert this using 1
    · funext h; simp
    · simp
  have hcB : c = Bint := eq_deriv_of_le_of_eq (f := fun h => riemDist Ω g (sphereCurve x w h) y)
    (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hδ) fun h hh' => by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh'
      exact hmain h hh'.le)
    (by simp [sphereCurve]) hc hφ
  intro h hh
  have h1 := hmain h hh
  rw [← hcB] at h1
  have h2 : M * ε * h ^ 2 ≤ M * h ^ 2 := by
    have := mul_le_mul_of_nonneg_left hε1 hM
    nlinarith [sq_nonneg h]
  linarith

/-! ## The geodesic form, uniform over metrics -/

/-- **Semiconcavity of `d_g(·, y)` on the sphere, uniform over metrics** (S3a-3 of BR-STAB-3D).
Fix the conformal background `e^{2μ} δ` outside `closedBall 0 r`, `r < ρ`, a separation `s₀`,
and bounds `‖G‖ ≤ G_max`, `‖ξ‖ ≤ Ξ` for `G`-unit covectors on `closedBall 0 ρ`, and `N_max` for
the polar length. There are `A ≥ 0`, `h₀ > 0`, depending only on these numbers and `μ`, such that
for EVERY cometric `G` simple on `U ⊇ closedBall 0 ρ` with a convex ball, equal to the background
outside `closedBall 0 r` and obeying the bounds, and every pair of sphere points `y, x = exp_y ζ`
with `‖x - y‖ ≥ s₀`, along every great circle `z_h` through `x` with velocity `w ⟂ x`,
`d_g(z_h, y) ≤ d_g(x, y) + h ⟨ξ_end, w⟩ + A h²` for `|h| ≤ h₀`. -/
theorem exists_riemDist_upper_sphere {μ : Ed d → ℝ} (hμ : ContDiff ℝ 2 μ)
    {ρ r s₀ Gmax Ξ Nmax : ℝ} (hρ : 0 < ρ) (hrρ : r < ρ) (hs₀ : 0 < s₀) (hGm : 0 < Gmax)
    (hΞ : 0 < Ξ) (hNm : 0 < Nmax) :
    ∃ A h₀ : ℝ, 0 ≤ A ∧ 0 < h₀ ∧ ∀ (G : Ed d → Ed d →L[ℝ] Ed d) (hG : IsCometric G) (R : ℝ)
      (hR : 0 < R) (U : Set (Ed d)) (g : AnisoMatR d),
      IsMetricSimpleOn hG hR U → closedBall (0 : Ed d) ρ ⊆ U → IsMetricBallConvex hG hR ρ →
      (∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) →
      (∀ z : Ed d, r < ‖z‖ → ∀ v, riemSpeed g z v = Real.exp (μ z) * ‖v‖) →
      (∀ z ∈ closedBall (0 : Ed d) ρ, ‖G z‖ ≤ Gmax) →
      (∀ z ∈ closedBall (0 : Ed d) ρ, ∀ ξ : Ed d, ⟪ξ, G z ξ⟫ = 1 → ‖ξ‖ ≤ Ξ) →
      ∀ y x : Ed d, ‖y‖ = ρ → ‖x‖ = ρ → s₀ ≤ ‖x - y‖ →
      ∀ ζ ∈ metricPolarDomain hG hR y U, metricExp hG hR y ζ = x → metricNorm G y ζ ≤ Nmax →
      ∀ w : Ed d, ⟪x, w⟫ = 0 → ‖w‖ = ρ → ∀ h : ℝ, |h| ≤ h₀ →
        riemDist (closedBall (0 : Ed d) ρ) g (sphereCurve x w h) y ≤
          riemDist (closedBall (0 : Ed d) ρ) g x y +
            h * ⟪metricEndCovector hG hR y ζ, w⟫ + A * h ^ 2 := by
  set S := Nmax * (Gmax * Ξ) with hS_def
  have hS : 0 < S := by positivity
  set m := s₀ / (Gmax * Ξ) * Ξ⁻¹ with hm_def
  have hm : 0 < m := by positivity
  set ε := min 1 ((ρ - r) / (2 * S)) with hε_def
  have hε : 0 < ε := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεS : ε * S ≤ (ρ - r) / 2 := by
    have := min_le_right 1 ((ρ - r) / (2 * S))
    rw [← hε_def] at this
    calc ε * S ≤ (ρ - r) / (2 * S) * S := mul_le_mul_of_nonneg_right this hS.le
      _ = (ρ - r) / 2 := by field_simp
  obtain ⟨A, h₀, hA, hh₀, Hup⟩ := exists_riemDist_upper_rotated (d := d) hμ hρ hε hε1 hm (S := S)
  refine ⟨A, h₀, hA, hh₀, ?_⟩
  intro G hG R hR U g hU hBU hconv hg hgout hGb hΞb y x hy hx hsep ζ hζ hζx hNle w hxw hw h hh
  have hyB : y ∈ closedBall (0 : Ed d) ρ := by rw [mem_closedBall_zero_iff, hy]
  have hxB : x ∈ closedBall (0 : Ed d) ρ := by rw [mem_closedBall_zero_iff, hx]
  have hne : x ≠ y := by
    intro hxy; rw [hxy, sub_self, norm_zero] at hsep; linarith
  set N := metricNorm G y ζ
  set θ := metricDir G y ζ
  have hθ : metricHam G (y, θ) = 1 / 2 := metricHam_metricDir hG hζ.1
  have hNpos := metricNorm_pos hG (p := y) hζ.1
  have hball := metricPolarDomain_ball hG hR hU (hBU hyB) hζ
  have hend : (metricFlow hG hR N (y, θ)).1 = x := hζx
  have hin := hconv y θ hθ N hNpos.le hball hyB (by rw [hend]; exact hxB)
  have hband : metricHam G (y, θ) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by rw [hθ]; norm_num
  set γ : ℝ → Ed d := fun s => (metricFlow hG hR (N * (1 - s)) (y, θ)).1 with hγ_def
  have hγ : AdmissibleCurve (closedBall (0 : Ed d) ρ) x y γ := by
    refine ⟨by simp [γ, hend], by simp [γ, metricFlow_zero], fun s hs => ?_, ?_⟩
    · exact hin _ ⟨mul_nonneg hNpos.le (by linarith [hs.2]), by nlinarith [hs.1]⟩
    · have hlin : ContDiff ℝ 1 fun s : ℝ => ((y, θ), N * (1 - s)) :=
        contDiff_const.prodMk (contDiff_const.mul (contDiff_const.sub contDiff_id))
      exact (contDiff_metricFlow_fst hG hR 1).comp hlin
  -- the velocity on `[0, 1]`
  have hts : ∀ s ∈ Icc (0 : ℝ) 1, N * (1 - s) ∈ Icc 0 N := fun s hs =>
    ⟨mul_nonneg hNpos.le (by linarith [hs.2]), by nlinarith [hs.1]⟩
  have hvel : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt γ ((-N) •
      G (metricFlow hG hR (N * (1 - s)) (y, θ)).1 (metricFlow hG hR (N * (1 - s)) (y, θ)).2) s := by
    intro s hs
    have hlin : HasDerivAt (fun s : ℝ => N * (1 - s)) (-N) s := by
      have := ((hasDerivAt_id s).const_sub 1).const_mul N
      simpa using this
    exact (metricFlow_velocity hG hR hband (hball _ (hts s hs))).scomp s hlin
  have hspd : ∀ s ∈ Icc (0 : ℝ) 1, N / Ξ ≤ ‖deriv γ s‖ ∧ ‖deriv γ s‖ ≤ N * (Gmax * Ξ) := by
    intro s hs
    rw [(hvel s hs).deriv, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hNpos]
    set z := metricFlow hG hR (N * (1 - s)) (y, θ)
    have hzB : z.1 ∈ closedBall (0 : Ed d) ρ := hin _ (hts s hs)
    have hunit : ⟪z.2, G z.1 z.2⟫ = 1 := by
      rw [real_inner_comm]; exact metricFlow_unitSpeed hG hR hθ _
    have hξ := hΞb _ hzB _ hunit
    have hup : ‖G z.1 z.2‖ ≤ Gmax * Ξ :=
      ((G z.1).le_opNorm _).trans (mul_le_mul (hGb _ hzB) hξ (norm_nonneg _) hGm.le)
    have hlo : 1 ≤ Ξ * ‖G z.1 z.2‖ := by
      have := real_inner_le_norm z.2 (G z.1 z.2)
      rw [hunit] at this
      exact this.trans (mul_le_mul_of_nonneg_right hξ (norm_nonneg _))
    refine ⟨?_, mul_le_mul_of_nonneg_left hup hNpos.le⟩
    rw [div_le_iff₀ hΞ]
    nlinarith
  -- displacement bounds
  have hdisp : ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s - γ 0‖ ≤ N * (Gmax * Ξ) * (s - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (hvel s hs).hasDerivWithinAt)
      (fun s hs => by
        have := (hspd s (Ico_subset_Icc_self hs)).2
        rwa [(hvel s (Ico_subset_Icc_self hs)).deriv] at this)
  have hγ0 : γ 0 = x := hγ.1
  have hγ1 : γ 1 = y := hγ.2.1
  have hNlo : s₀ / (Gmax * Ξ) ≤ N := by
    have := hdisp 1 ⟨zero_le_one, le_rfl⟩
    rw [hγ0, hγ1, norm_sub_rev, sub_zero, mul_one] at this
    rw [div_le_iff₀ (by positivity)]; linarith
  have hend' : ∀ τ ∈ Icc 0 ε, r < ‖γ τ‖ ∧ m ≤ ‖deriv γ τ‖ ∧ ‖deriv γ τ‖ ≤ S := by
    intro τ hτ
    have hτ1 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans hε1⟩
    obtain ⟨hlo, hup⟩ := hspd τ hτ1
    refine ⟨?_, ?_, hup.trans (mul_le_mul_of_nonneg_right hNle (by positivity))⟩
    · have h1 := hdisp τ hτ1
      rw [hγ0, sub_zero] at h1
      have h2 : N * (Gmax * Ξ) * τ ≤ ε * S := by
        rw [hS_def, mul_comm ε]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hNle (by positivity)) hτ.2 hτ.1 hS.le
      have h3 := norm_sub_norm_le x (γ τ)
      rw [norm_sub_rev] at h3
      linarith
    · calc m = s₀ / (Gmax * Ξ) / Ξ := by rw [hm_def, div_eq_mul_inv (s₀ / (Gmax * Ξ))]
        _ ≤ N / Ξ := div_le_div_of_nonneg_right hNlo hΞ.le
        _ ≤ _ := hlo
  -- length, integrability, first variation
  have hfv := hasSphereFirstVariation_of_simple hG hR hU hBU hconv hg y hyB ζ hζ
    (by rw [hζx, hx]) (by rw [hζx]; exact hne)
  rw [hζx] at hfv
  have hLen : riemCurveLen g γ 0 1 = N :=
    riemCurveLen_reverse_geodesic hG hR hg hθ hNpos.le hball
  have hint : IntervalIntegrable (fun τ => riemSpeed g (γ τ) (deriv γ τ))
      MeasureTheory.volume 0 1 :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by
      change riemCurveLen g γ 0 1 ≠ 0
      rw [hLen]; exact hNpos.ne')
  exact Hup r g x y w γ _ hgout hx hw hxw hγ hint (by rw [hLen]; exact hfv.1)
    hend' (hfv.2.2 w hxw hw) h hh

end MathlibExt.Analysis.Scattering.MetricSemiconcave3D

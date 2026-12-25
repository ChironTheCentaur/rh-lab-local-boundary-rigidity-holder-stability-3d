/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaugeWithDefect3D

/-!
# A metric with a positive distance defect for the stability theorem (BR-STAB-3D, rung S5w)

`GaugeWithDefect3D.local_boundary_stability_hyperbolic_ball_final` bounds `|Φ^* g - g₀|` by
`C η^{1/80}` when the boundary distances of `g` and `g₀` differ by at most `η`. This file shows
that its hypotheses are met with `η > 0` by metrics whose boundary distances are *not* those of
`g₀`, so the rigidity theorem does not apply to them.

The metric is a conformal bump: `g_t = g₀ / (1 + t χ)`, `χ` a smooth bump at `0` supported in
`ball 0 (r/2)`, cometric `G_t = (1 + t χ) G₀`. For small `t > 0`:
* `G_t` is in the `δ`-class of the theorem (`G_t - G₀ = t χ G₀`);
* `d_{g_t} ≤ d_{g₀} ≤ √(1 + t) d_{g_t}` and `d_{g₀} ≤ 2/3` on the sphere, so
  `|d_{g_t} - d_{g₀}| ≤ t/3`;
* some pair of sphere points has `d_{g_t} < d_{g₀}`: otherwise
  `QuadraticRayRigidity3D.rayTensor_nonneg_of_riemDist_le` gives `I f ≥ 0` for
  `f = g_t - g₀`, but `f = -(e^{2μ} t χ/(1 + t χ)) δ` has `I f < 0` on any ray through `0`.

## Main results
* `riemDist_le_mul_of_riemSpeed_le`: pointwise speed comparison bounds the distances.
* `bump_metric_witness`: the witness, for every `δ > 0` and every `η₀ > 0`.
* `local_boundary_stability_hyperbolic_ball_final_nonvacuous`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.BumpStabilityWitness3D

open Real Metric Set Filter MeasureTheory
open scoped _root_.Topology ContDiff Interval
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.HyperbolicBackground3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D (heightCometric isCometric_height)
open MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D (perturbedMetric)
open MathlibExt.Analysis.Scattering.FlatCubeRigidityWitness3D (bump
  eventually_norm_iteratedFDeriv_param_le)
open MathlibExt.Analysis.Scattering.DistanceDefectOuter3D (continuous_riemSpeed_along
  admissible_segment)

local notation "E3" => Ed 3
local notation "G₀" => heightCometric hypProfile

local instance instNACGEnd3 : NormedAddCommGroup (E3 →L[ℝ] E3) := inferInstance
local instance instNSEnd3 : NormedSpace ℝ (E3 →L[ℝ] E3) := inferInstance

/-! ## Distances under a speed comparison -/

/-- If `|v|_g ≤ c |v|_{g'}` on `Ω` (`c > 0`, both metrics continuous), then
`d_g ≤ c d_{g'}` for distances in `Ω`. -/
theorem riemDist_le_mul_of_riemSpeed_le {Ω : Set E3} {g g' : AnisoMatR 3} (hg : Continuous g)
    (hg' : Continuous g') {c : ℝ} (hc : 0 < c)
    (hs : ∀ x ∈ Ω, ∀ v, riemSpeed g x v ≤ c * riemSpeed g' x v) {p q : E3}
    (hne : ∃ γ, AdmissibleCurve Ω p q γ) : riemDist Ω g p q ≤ c * riemDist Ω g' p q := by
  obtain ⟨γ₀, hγ₀⟩ := hne
  have h : riemDist Ω g p q / c ≤ riemDist Ω g' p q := by
    refine le_csInf ⟨_, ⟨γ₀, hγ₀, rfl⟩⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    rw [div_le_iff₀ hc]
    refine (riemDist_le_riemCurveLen hγ).trans ?_
    obtain ⟨-, -, hγΩ, hγc⟩ := hγ
    unfold riemCurveLen
    rw [mul_comm, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((continuous_riemSpeed_along hg hγc).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_riemSpeed_along hg' hγc)).intervalIntegrable _ _)
      fun s hs' => hs _ (hγΩ s hs') _
  rwa [div_le_iff₀ hc, mul_comm] at h

lemma continuous_expConformalMetric {ν : E3 → ℝ} (hν : Continuous ν) :
    Continuous (expConformalMetric ν) :=
  ((Real.continuous_exp.comp (continuous_const.mul hν)).smul continuous_const)

/-- `e^{μ} ≤ 4/3` on `closedBall 0 (1/4)`. -/
lemma exp_hypMu_le {x : E3} (hx : ‖x‖ ≤ 1 / 4) : Real.exp (hypMu x) ≤ 4 / 3 := by
  have h0 : |x 0| ≤ 1 / 4 := by
    have := PiLp.norm_apply_le x 0
    rw [Real.norm_eq_abs] at this; linarith
  have h1 : -1 / 2 ≤ x 0 := by linarith [(abs_le.1 h0).1]
  have h2 := exp_two_hypMu h1
  have h3 : (9 / 16 : ℝ) ≤ (1 + x 0) ^ 2 := by nlinarith [(abs_le.1 h0).1]
  have h4 : Real.exp (hypMu x) ^ 2 ≤ 16 / 9 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * hypMu x = 2 * hypMu x by norm_num, h2]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  nlinarith [Real.exp_pos (hypMu x)]

/-- On `closedBall 0 ρ`, `ρ ≤ 1/4`, the `g₀`-distance is at most `(4/3) |p - q| ≤ 2/3`. -/
lemma riemDist_hyp_le {ρ : ℝ} (hρ4 : ρ ≤ 1 / 4) {p q : E3} (hp : p ∈ closedBall (0 : E3) ρ)
    (hq : q ∈ closedBall (0 : E3) ρ) :
    riemDist (closedBall (0 : E3) ρ) (expConformalMetric hypMu) p q ≤ 2 / 3 := by
  have hγ := admissible_segment (convex_closedBall (0 : E3) ρ) hp hq
  refine (riemDist_le_riemCurveLen hγ).trans ?_
  have hpq : ‖q - p‖ ≤ 1 / 2 := by
    rw [mem_closedBall_zero_iff] at hp hq
    calc ‖q - p‖ ≤ ‖q‖ + ‖p‖ := norm_sub_le _ _
      _ ≤ 1 / 2 := by linarith
  have hb : ∀ s ∈ Ι (0 : ℝ) 1, ‖riemSpeed (expConformalMetric hypMu) (p + s • (q - p))
      (deriv (fun t : ℝ => p + t • (q - p)) s)‖ ≤ 2 / 3 := by
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    have hd : deriv (fun t : ℝ => p + t • (q - p)) s = q - p := by
      have := ((hasDerivAt_id s).smul_const (q - p)).const_add p
      simpa using this.deriv
    have hmem : p + s • (q - p) ∈ closedBall (0 : E3) ρ := hγ.2.2.1 s ⟨hs.1.le, hs.2⟩
    have hn : ‖p + s • (q - p)‖ ≤ 1 / 4 := (mem_closedBall_zero_iff.1 hmem).trans hρ4
    rw [hd, riemSpeed_expConformalMetric, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    calc Real.exp (hypMu (p + s • (q - p))) * ‖q - p‖ ≤ 4 / 3 * (1 / 2) :=
          mul_le_mul (exp_hypMu_le hn) hpq (norm_nonneg _) (by norm_num)
      _ = 2 / 3 := by norm_num
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at this
  unfold riemCurveLen
  exact (le_abs_self _).trans this

/-! ## The conformal bump -/

open MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D (metric0)

variable {r : ℝ}

/-- The factor `1 + t χ`. -/
def cf (hr : 0 < r) (t : ℝ) (x : E3) : ℝ := 1 + t * bump hr x

/-- The cometric `G_t = (1 + t χ) G₀`. -/
def Gt (hr : 0 < r) (t : ℝ) (x : E3) : E3 →L[ℝ] E3 := cf hr t x • G₀ x

/-- Its inverse `g_t = (1 + t χ)⁻¹ g₀`, as operators. -/
def gLt (hr : 0 < r) (t : ℝ) (x : E3) : E3 →L[ℝ] E3 := (cf hr t x)⁻¹ • metric0 hypProfile x

/-- The conformal exponent of `g_t`: `μ_t = μ - ½ log (1 + t χ)`. -/
def μt (hr : 0 < r) (t : ℝ) (x : E3) : ℝ := hypMu x - Real.log (cf hr t x) / 2

/-- The metric `g_t = e^{2 μ_t} δ`. -/
def gt (hr : 0 < r) (t : ℝ) : AnisoMatR 3 := expConformalMetric (μt hr t)

lemma contDiff_cf (hr : 0 < r) (t : ℝ) : ContDiff ℝ ∞ (cf hr t) :=
  contDiff_const.add (contDiff_const.mul (bump hr).contDiff)

variable {t : ℝ}

lemma one_le_cf (hr : 0 < r) (ht : 0 ≤ t) (x : E3) : 1 ≤ cf hr t x := by
  have := (bump hr).nonneg (x := x)
  unfold cf; nlinarith

lemma cf_le (hr : 0 < r) (ht : 0 ≤ t) (x : E3) : cf hr t x ≤ 1 + t := by
  have := (bump hr).le_one (x := x)
  unfold cf; nlinarith

lemma cf_pos (hr : 0 < r) (ht : 0 ≤ t) (x : E3) : 0 < cf hr t x :=
  zero_lt_one.trans_le (one_le_cf hr ht x)

lemma exp_two_μt (hr : 0 < r) (ht : 0 ≤ t) (x : E3) :
    Real.exp (2 * μt hr t x) = Real.exp (2 * hypMu x) / cf hr t x := by
  rw [μt, show 2 * (hypMu x - Real.log (cf hr t x) / 2) = 2 * hypMu x - Real.log (cf hr t x) by
    ring, Real.exp_sub, Real.exp_log (cf_pos hr ht x)]

lemma μt_le (hr : 0 < r) (ht : 0 ≤ t) (x : E3) : μt hr t x ≤ hypMu x := by
  have := Real.log_nonneg (one_le_cf hr ht x)
  unfold μt; linarith

lemma exp_hypMu_le_μt (hr : 0 < r) (ht : 0 ≤ t) (x : E3) :
    Real.exp (hypMu x) ≤ (1 + t / 2) * Real.exp (μt hr t x) := by
  set a := Real.exp (Real.log (cf hr t x) / 2)
  have he : Real.exp (hypMu x) = Real.exp (μt hr t x) * a := by
    rw [← Real.exp_add]; congr 1; unfold μt; ring
  have ha : a ^ 2 = cf hr t x := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (Real.log (cf hr t x) / 2) =
      Real.log (cf hr t x) by push_cast; ring, Real.exp_log (cf_pos hr ht x)]
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have hc := cf_le hr ht x
  have hal : a ≤ 1 + t / 2 := by nlinarith [sq_nonneg (a - (1 + t / 2)), sq_nonneg t]
  rw [he, mul_comm]
  exact mul_le_mul_of_nonneg_right hal (Real.exp_pos _).le

lemma isCometric_Gt (hr : 0 < r) (ht : 0 ≤ t) : IsCometric (Gt hr t) where
  smooth := (contDiff_cf hr t).smul (isCometric_height contDiff_hypProfile).smooth
  symm x u w := by
    have h := (isCometric_height contDiff_hypProfile).symm x u w
    simp only [Gt, smul_apply, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, h]
  pos x u hu := by
    have h := (isCometric_height contDiff_hypProfile).pos x u hu
    simp only [Gt, smul_apply, inner_smul_right]
    exact mul_pos (cf_pos hr ht x) h

lemma gLt_comp_Gt (hr : 0 < r) (ht : 0 ≤ t) (x : E3) :
    (gLt hr t x).comp (Gt hr t x) = ContinuousLinearMap.id ℝ E3 := by
  simp only [gLt, Gt, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    GaugeWithDefect3D.metric0_comp_G₀ x, smul_smul, mul_inv_cancel₀ (cf_pos hr ht x).ne',
    one_smul]

lemma gLt_link (hr : 0 < r) (ht : 0 ≤ t) (x v : E3) :
    (gLt hr t x v).ofLp = (gt hr t x).mulVec v.ofLp := by
  rw [gt, expConformalMetric, Matrix.smul_mulVec, Matrix.one_mulVec, exp_two_μt hr ht]
  simp only [gLt, metric0, smul_apply, ContinuousLinearMap.id_apply,
    smul_smul, WithLp.ofLp_smul, hypMu]
  congr 1; ring

lemma gt_isSymm (hr : 0 < r) (x : E3) : (gt hr t x).IsSymm :=
  Matrix.isSymm_one.smul _

lemma contDiff_μt (hr : 0 < r) (ht : 0 ≤ t) : ContDiff ℝ ∞ (μt hr t) :=
  contDiff_hypMu.sub (((contDiff_cf hr t).log fun x => (cf_pos hr ht x).ne').div_const 2)

lemma contDiff_gt_entry (hr : 0 < r) (ht : 0 ≤ t) (k l : Fin 3) :
    ContDiff ℝ ∞ (fun x => gt hr t x k l) := by
  simp only [gt, expConformalMetric, Matrix.smul_apply, smul_eq_mul]
  exact (contDiff_const.mul (contDiff_μt hr ht)).exp.mul contDiff_const

lemma bump_eq_zero (hr : 0 < r) {x : E3} (hx : x ∉ ball (0 : E3) (r / 2)) : bump hr x = 0 := by
  by_contra h
  exact hx ((bump hr).support_eq ▸ (Function.mem_support.2 h))

lemma Gt_eq_off (hr : 0 < r) {x : E3} (hx : x ∉ ball (0 : E3) (r / 2)) : Gt hr t x = G₀ x := by
  rw [Gt, cf, bump_eq_zero hr hx, mul_zero, add_zero, one_smul]

lemma Gt_sub (hr : 0 < r) (t : ℝ) (x : E3) : Gt hr t x - G₀ x = (t * bump hr x) • G₀ x := by
  rw [Gt, cf, add_smul, one_smul, add_sub_cancel_left]

/-! ## Distances of `g_t` -/

lemma continuous_gt (hr : 0 < r) (ht : 0 ≤ t) : Continuous (gt hr t) :=
  continuous_expConformalMetric (contDiff_μt hr ht).continuous

/-- **The distance defect of `g_t` is at most `t/3`** on `closedBall 0 ρ`, `ρ ≤ 1/4`. -/
theorem abs_riemDist_gt_sub_le (hr : 0 < r) (ht : 0 ≤ t) {ρ : ℝ} (hρ4 : ρ ≤ 1 / 4) {p q : E3}
    (hp : p ∈ closedBall (0 : E3) ρ) (hq : q ∈ closedBall (0 : E3) ρ) :
    |riemDist (closedBall (0 : E3) ρ) (gt hr t) p q -
      riemDist (closedBall (0 : E3) ρ) (expConformalMetric hypMu) p q| ≤ t / 3 := by
  have hne : ∃ γ, AdmissibleCurve (closedBall (0 : E3) ρ) p q γ :=
    ⟨_, admissible_segment (convex_closedBall (0 : E3) ρ) hp hq⟩
  have hc0 : Continuous (expConformalMetric hypMu) :=
    continuous_expConformalMetric contDiff_hypMu.continuous
  have h1 : riemDist (closedBall (0 : E3) ρ) (gt hr t) p q ≤
      1 * riemDist (closedBall (0 : E3) ρ) (expConformalMetric hypMu) p q :=
    riemDist_le_mul_of_riemSpeed_le (continuous_gt hr ht) hc0 one_pos (fun x _ v => by
      rw [gt, riemSpeed_expConformalMetric, riemSpeed_expConformalMetric, one_mul]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (μt_le hr ht x)) (norm_nonneg _)) hne
  have h2 : riemDist (closedBall (0 : E3) ρ) (expConformalMetric hypMu) p q ≤
      (1 + t / 2) * riemDist (closedBall (0 : E3) ρ) (gt hr t) p q :=
    riemDist_le_mul_of_riemSpeed_le hc0 (continuous_gt hr ht) (by positivity) (fun x _ v => by
      rw [gt, riemSpeed_expConformalMetric, riemSpeed_expConformalMetric, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (exp_hypMu_le_μt hr ht x) (norm_nonneg _)) hne
  have h3 := riemDist_hyp_le hρ4 hp hq
  rw [one_mul] at h1
  rw [abs_le]
  constructor <;> nlinarith

/-! ## Some boundary distance changes -/

/-- The tensor `f = g_t - g₀ = (e^{2μ_t} - e^{2μ}) δ`. -/
def ft (hr : 0 < r) (t : ℝ) : Fin 3 → Fin 3 → E3 → ℝ := fun i j x =>
  if i = j then Real.exp (2 * μt hr t x) - Real.exp (2 * hypMu x) else 0

lemma perturbedMetric_ft (hr : 0 < r) (t : ℝ) : perturbedMetric hypMu (ft hr t) = gt hr t := by
  funext x; ext i j
  simp only [perturbedMetric, ft, gt, expConformalMetric, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

lemma ft_eq_zero (hr : 0 < r) {x : E3} (hx : x ∉ ball (0 : E3) (r / 2)) (i j : Fin 3) :
    ft hr t i j x = 0 := by
  simp only [ft, μt, cf, bump_eq_zero hr hx, mul_zero, add_zero, Real.log_one, zero_div,
    sub_zero, sub_self, ite_self]

/-- **Some boundary distance of `g_t` differs from that of `g₀`** (`0 < t ≤ 1/3`): otherwise
`I f ≥ 0` (`QuadraticRayRigidity3D.rayTensor_nonneg_of_riemDist_le`), while `f ≤ 0` with
`f(0) < 0` gives `I f < 0` on the ray through `0` in the direction `e₀`. -/
theorem exists_riemDist_gt_ne (hr : 0 < r) (ht : 0 < t) (ht3 : t ≤ 1 / 3) {ρ : ℝ}
    (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) :
    ∃ p ∈ frontier (ball (0 : E3) ρ), ∃ p' ∈ frontier (ball (0 : E3) ρ),
      riemDist (closure (ball (0 : E3) ρ)) (gt hr t) p p' ≠
        riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p' := by
  by_contra hcon
  push Not at hcon
  have hρ : 0 < ρ := hr.trans hrρ
  have hR : (0 : ℝ) < 1 := one_pos
  have hΩR : ball (0 : E3) ρ ⊆ closedBall 0 1 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hsc : CurvedPestovStrictConvex3D.StrictlyConvexOver hypMu hR
      (CurvedPestovNoReturn3D.ballDefining ρ) (closure (ball (0 : E3) ρ)) := by
    rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_hyp hR (by linarith) (by linarith)
  set c : E3 → ℝ := fun x => Real.exp (2 * μt hr t x) - Real.exp (2 * hypMu x) with hcdef
  have hc_le : ∀ x, c x ≤ 0 := fun x => by
    simp only [hcdef, exp_two_μt hr ht.le]
    have := one_le_cf hr ht.le x
    rw [sub_nonpos]; exact div_le_self (Real.exp_pos _).le this
  have hcont_c : Continuous c :=
    ((contDiff_const.mul (contDiff_μt hr ht.le)).exp.sub
      (contDiff_const.mul contDiff_hypMu).exp).continuous
  have hf : ∀ i j, Continuous (ft hr t i j) := fun i j => by
    unfold ft; split_ifs
    exacts [hcont_c, continuous_const]
  have hfK : ∀ i j x, ft hr t i j x ≠ 0 → x ∈ closedBall (0 : E3) (r / 2) := fun i j x hx => by
    by_contra hn
    exact hx (ft_eq_zero hr (fun h => hn (ball_subset_closedBall h)) i j)
  have hKρ : closedBall (0 : E3) (r / 2) ⊆ ball 0 ρ := closedBall_subset_ball (by linarith)
  have hsmall : ∀ i j x, |ft hr t i j x| ≤ Real.exp (2 * hypMu x) / 3 := fun i j x => by
    by_cases h : i = j
    · unfold ft; simp only [h, ite_true, exp_two_μt hr ht.le]
      have h1 := one_le_cf hr ht.le x
      have h2 := cf_le hr ht.le x
      have he := Real.exp_pos (2 * hypMu x)
      rw [abs_of_nonpos (by rw [sub_nonpos]; exact div_le_self he.le h1)]
      rw [neg_sub, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by linarith)]
      nlinarith
    · unfold ft; simp only [h, ite_false, abs_zero]; positivity
  have hdist : ∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
      riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p' ≤
        riemDist (closure (ball (0 : E3) ρ)) (perturbedMetric hypMu (ft hr t)) p p' :=
    fun p hp p' hp' => by rw [perturbedMetric_ft, hcon p hp p' hp']
  set s : E3 := EuclideanSpace.single 0 1 with hsdef
  have hs : ‖s‖ = 1 := by simp [hsdef]
  have h0 : (0 : E3) ∈ ball (0 : E3) ρ := mem_ball_self hρ
  have hnn := QuadraticRayRigidity3D.rayTensor_nonneg_of_riemDist_le contDiff_hypMu hR
    (CurvedPestovNoReturn3D.contDiff_ballDefining ρ) (convexFoliation_hyp hR ρ)
    (CurvedPestovNoReturn3D.ball_eq_ballDefining hρ) hΩR hsc
    (HyperbolicSimple3D.isSimpleOn_hyp_ball hR (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num)
      (by norm_num))
    (by rw [closure_ball 0 hρ.ne']; exact closedBall_subset_ball (by linarith)) hf
    (fun i j x hx => hKρ (hfK i j x hx)) hsmall hdist h0 hs
  set q := CurvedPestovTensorTomography3D.sphereLift hypMu ((0 : E3), s) with hq
  obtain ⟨T, -, hT⟩ := CurvedRaySmall3D.exists_exit_time contDiff_hypMu hR
    (CurvedPestovNoReturn3D.contDiff_ballDefining ρ) (convexFoliation_hyp hR ρ)
    (CurvedPestovNoReturn3D.ball_eq_ballDefining hρ) hΩR hsc hKρ
  set Q : ℝ → ℝ := fun τ =>
    RayUpperBound3D.tensorQuad (ft hr t) (conformalGeodesicFlow contDiff_hypMu hR τ q) with hQ
  have hQeq : ∀ τ, Q τ = c (conformalGeodesicFlow contDiff_hypMu hR τ q).1 *
      ((conformalGeodesicFlow contDiff_hypMu hR τ q).2 0 ^ 2 +
        (conformalGeodesicFlow contDiff_hypMu hR τ q).2 1 ^ 2 +
        (conformalGeodesicFlow contDiff_hypMu hR τ q).2 2 ^ 2) := fun τ => by
    simp only [hQ, RayUpperBound3D.tensorQuad, ft, Fin.sum_univ_three, hcdef]
    simp
    ring
  have hQle : ∀ τ, Q τ ≤ 0 := fun τ => by
    rw [hQeq]; exact mul_nonpos_of_nonpos_of_nonneg (hc_le _) (by positivity)
  have hQ0 : Q 0 < 0 := by
    rw [hQeq, conformalGeodesicFlow_zero]
    have hq1 : q.1 = 0 := rfl
    have hq2 : q.2 0 = Real.exp (-hypMu 0) := by simp [hq, hsdef,
      CurvedPestovTensorTomography3D.sphereLift]
    rw [hq1, hq2]
    have hcn : c 0 < 0 := by
      simp only [hcdef, exp_two_μt hr ht.le, cf, (bump hr).one_of_mem_closedBall
        (mem_closedBall_self (bump hr).rIn_pos.le), mul_one]
      rw [sub_neg]; exact div_lt_self (Real.exp_pos _) (by linarith)
    exact mul_neg_of_neg_of_pos hcn (by positivity)
  have hint : Integrable Q := HolderBoundaryStability3D.integrable_tensorQuad_flow contDiff_hypMu
    hR hf hfK (hT 0 h0 s hs)
  have hQc : Continuous Q := (RayUpperBound3D.continuous_tensorQuad hf).comp
    ((conformalGeodesicFlow_contDiff contDiff_hypMu hR 0).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hpos : 0 < ∫ τ, -Q τ := integral_pos_of_integrable_nonneg_ne_zero (x := 0) hQc.neg
    hint.neg (fun τ => by simp only [Pi.zero_apply]; linarith [hQle τ]) (by linarith)
  rw [HolderBoundaryStability3D.rayTensor_eq_integral _ _ _ hs, integral_neg] at *
  linarith

/-! ## The witness -/

/-- **The witness.** For every `δ > 0` and `η₀ > 0` there is a metric of the `δ`-class of
`GaugeWithDefect3D.local_boundary_stability_hyperbolic_ball_final` (here `g = g₀/(1 + t χ)`)
whose boundary distances on `∂(ball 0 ρ)` are within some `η ∈ (0, η₀]`, `η ≤ 1`, of those of
`g₀`, and differ from them for some pair of points. -/
theorem bump_metric_witness {ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) {δ : ℝ}
    (hδ : 0 < δ) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (G : E3 → E3 →L[ℝ] E3) (_hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3)
      (g : AnisoMatR 3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) ∧
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) ∧ (∀ x, (g x).IsSymm) ∧
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) ∧
      (∀ z ∉ closedBall (0 : E3) r, G z = heightCometric hypProfile z) ∧
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric hypProfile y) x‖ ≤ δ) ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧ η ≤ 1 ∧
      (∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
        |riemDist (closure (ball (0 : E3) ρ)) g p p' -
          riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p'| ≤ η) ∧
      ∃ p ∈ frontier (ball (0 : E3) ρ), ∃ p' ∈ frontier (ball (0 : E3) ρ),
        riemDist (closure (ball (0 : E3) ρ)) g p p' ≠
          riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p' := by
  have hρ : 0 < ρ := hr.trans hrρ
  set Fm : ℝ → E3 → (E3 →L[ℝ] E3) := fun t x => Gt hr t x - G₀ x with hFm
  have hG₀ : ContDiff ℝ ∞ G₀ := (isCometric_height contDiff_hypProfile).smooth
  have hF : ContDiff ℝ ∞ (Function.uncurry Fm) := by
    have e : Function.uncurry Fm = fun p : ℝ × E3 => (p.1 * bump hr p.2) • G₀ p.2 := by
      funext p; exact Gt_sub hr p.1 p.2
    rw [e]
    exact (contDiff_fst.mul ((bump hr).contDiff.comp contDiff_snd)).smul (hG₀.comp contDiff_snd)
  have h0 : ∀ x, Fm 0 x = 0 := fun x => by simp only [hFm, Gt_sub, zero_mul, zero_smul]
  have hout : ∀ t, ∀ x ∉ closedBall (0 : E3) (r / 2), Fm t x = 0 := fun t x hx => by
    simp only [hFm, Gt_eq_off hr (fun h => hx (ball_subset_closedBall h)), sub_self]
  have hev := eventually_norm_iteratedFDeriv_param_le hF h0 (isCompact_closedBall 0 (r / 2))
    hout 18 hδ
  set m := min (1 / 3) (3 * η₀) with hm
  have hm0 : 0 < m := lt_min (by norm_num) (by linarith)
  obtain ⟨t, ht, htm⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hm0)).exists
  have ht0 : 0 ≤ t := htm.1.le
  have ht3 : t ≤ 1 / 3 := htm.2.le.trans (min_le_left _ _)
  have htη : t ≤ 3 * η₀ := htm.2.le.trans (min_le_right _ _)
  refine ⟨Gt hr t, isCometric_Gt hr ht0, gLt hr t, gt hr t, gLt_comp_Gt hr ht0, gLt_link hr ht0,
    fun x => gt_isSymm hr x, fun k l n => contDiff_infty.1 (contDiff_gt_entry hr ht0 k l) n,
    fun z hz => Gt_eq_off hr fun h => hz (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith)) h),
    fun k hk x => ht k hk x, t / 3, by linarith [htm.1], by linarith, by linarith, ?_,
    ?_⟩
  · intro p hp p' hp'
    rw [closure_ball 0 hρ.ne']
    have hpc : ∀ z ∈ frontier (ball (0 : E3) ρ), z ∈ closedBall (0 : E3) ρ := fun z hz => by
      rw [← closure_ball 0 hρ.ne']; exact frontier_subset_closure hz
    exact abs_riemDist_gt_sub_le hr ht0 hρ4 (hpc p hp) (hpc p' hp')
  · exact exists_riemDist_gt_ne hr htm.1 ht3 hrρ hρ4

/-- **The final stability theorem is not vacuous, with a positive defect.** At its `δ`, for
every `η₀ > 0`, a metric `g` whose boundary distances differ from those of `g₀` (so the rigidity
theorem does not apply) meets all its hypotheses with some `η ∈ (0, η₀]`, and the theorem gives
`Φ`, the identity off a ball, with `|(Φ^* g - g₀)ᵢⱼ| ≤ C η^{1/80}`. No named hypothesis. -/
theorem local_boundary_stability_hyperbolic_ball_final_nonvacuous {ρ R : ℝ} (hr : 0 < r)
    (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) (hR : 3 / 8 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ η₀ : ℝ, 0 < η₀ →
      ∃ (G : E3 → E3 →L[ℝ] E3) (_hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3)
      (g : AnisoMatR 3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) ∧
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) ∧ (∀ x, (g x).IsSymm) ∧
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) ∧
      (∀ z ∉ closedBall (0 : E3) r, G z = heightCometric hypProfile z) ∧
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric hypProfile y) x‖ ≤ δ) ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧ η ≤ 1 ∧
      (∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
        |riemDist (closure (ball (0 : E3) ρ)) g p p' -
          riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p'| ≤ η) ∧
      (∃ p ∈ frontier (ball (0 : E3) ρ), ∃ p' ∈ frontier (ball (0 : E3) ρ),
        riemDist (closure (ball (0 : E3) ρ)) g p p' ≠
          riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p') ∧
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ ball (0 : E3) (ρ + 8 * ((3 / 8 - ρ) / 12)), Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∀ x i j, |pullbackMetric Φ g x i j - expConformalMetric hypMu x i j| ≤
          C * η ^ ((1 / 8 : ℝ) / 10) := by
  obtain ⟨δ, hδ, C, hC, hthm⟩ :=
    GaugeWithDefect3D.local_boundary_stability_hyperbolic_ball_final hr hrρ hρ4 hR
  refine ⟨δ, hδ, C, hC, fun η₀ hη₀ => ?_⟩
  obtain ⟨G, hG, gL, g, h1, h2, h3, h4, h5, h6, η, hη, hηη₀, hη1, hd, hne⟩ :=
    bump_metric_witness (ρ := ρ) hr hrρ hρ4 hδ hη₀
  exact ⟨G, hG, gL, g, h1, h2, h3, h4, h5, h6, η, hη, hηη₀, hη1, hd, hne,
    hthm G hG gL g h1 h2 h3 h4 h5 h6 η hη.le hη1 hd⟩

end MathlibExt.Analysis.Scattering.BumpStabilityWitness3D

/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricFirstVariationBall3D
public import MathlibExt.Analysis.Scattering.LensStabilityPure3D

/-!
# Arrival covectors and the gauge above the exit from close boundary distances (BR-STAB-3D, S3a-4)

In rigidity, equal boundary distances give equal arrival covectors on the sphere
(`metricFlow_eq_of_boundaryDist_eq`). Here the distances are only `η`-close, and the covectors
come out `O(√η)`-close.

Fix `x` on the sphere `‖x‖ = ρ`, and two functions `D, D₀` (in use, `d_g(·, y)` and
`d_{g₀}(·, y)`) that are `η`-close on the sphere. Suppose `D` has an upper second-order bound
along every great circle through `x` with first-order term `⟨ξ, v⟩` (the S3a-3 shape, uniform
over the metric) and `D₀` a two-sided one with first-order term `⟨ξ₀, v⟩`
(`exists_riemDist_taylor2_sphere`, S3a-2).

* `abs_inner_sub_le_of_sphere`: the tangential parts of `ξ` and `ξ₀` are `ε`-close,
  `ε = 2 √(2 (A + A₀) η) / ρ`.
* `norm_sub_le_of_sphere`: if moreover both are unit for a self-adjoint `S` (the cometric at `x`,
  where `g = g₀`), `ξ₀` points outwards with margin `m` and `ξ` points outwards, then
  `‖ξ - ξ₀‖ ≤ (1 + 2 ρ ‖S‖ (2K + 1) / m) ε`, an `O(√η)` bound.
* `norm_sub_le_of_lens_join`: the Grönwall join. The `g`-ray with the vertical datum and the
  `g`-ray to the `g₀`-exit point start `ε₁`-close; the second ends `ε₂`-close to the `g₀`-exit
  state; travel times differ by `η`. Then the first ray is `ε₁ e^{KT} + M η + ε₂`-close to the
  `g₀`-exit state at time `T`, with `K, M` explicit bounds on the field (so uniform over `g`).
* `norm_sub_le_above_exit`: after the exit both rays follow the background field, so the gauge
  moves points above the exit by `(ε₁ e^{KT} + M η + ε₂) e^{K₀ (t - T)} = O(√η)`.

No novelty is claimed: this is the lens step of the Stefanov–Uhlmann stability argument.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Set
open scoped NNReal
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.LensStabilityPure3D

variable {d : ℕ}

/-- **Tangential covector error on a sphere.** An upper Taylor bound for `D` along the great
circles through `x` (first-order term `⟨ξ, v⟩`), a lower one for `D₀` (term `⟨ξ₀, v⟩`) and
`|D - D₀| ≤ η` on the sphere give `|⟨ξ - ξ₀, w⟩| ≤ (2 √(2 (A + A₀) η) / ρ) ‖w‖` for every `w`
tangent at `x`. -/
theorem abs_inner_sub_le_of_sphere {D D₀ : Ed d → ℝ} {x ξ ξ₀ : Ed d} {ρ A A₀ η h₀ : ℝ}
    (hρ : 0 < ρ) (hx : ‖x‖ = ρ) (hAA : 0 < A + A₀) (hη : 0 ≤ η) (hh₀ : 0 < h₀)
    (hηh : 2 * η ≤ (A + A₀) * h₀ ^ 2)
    (hup : ∀ v : Ed d, ⟪x, v⟫ = 0 → ‖v‖ = ρ → ∀ h : ℝ, |h| ≤ h₀ →
      D (sphereCurve x v h) ≤ D x + h * ⟪ξ, v⟫ + A * h ^ 2)
    (hlow : ∀ v : Ed d, ⟪x, v⟫ = 0 → ‖v‖ = ρ → ∀ h : ℝ, |h| ≤ h₀ →
      |D₀ (sphereCurve x v h) - D₀ x - h * ⟪ξ₀, v⟫| ≤ A₀ * h ^ 2)
    (hclose : ∀ z : Ed d, ‖z‖ = ρ → |D z - D₀ z| ≤ η) :
    ∀ w : Ed d, ⟪x, w⟫ = 0 →
      |⟪ξ - ξ₀, w⟫| ≤ 2 * sqrt (2 * (A + A₀) * η) / ρ * ‖w‖ := by
  intro w hxw
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  set c : ℝ := ρ / ‖w‖ with hc
  have hc0 : 0 < c := div_pos hρ hwn
  set v : Ed d := c • w with hv
  have hxv : ⟪x, v⟫ = 0 := by rw [hv, real_inner_smul_right, hxw, mul_zero]
  have hvn : ‖v‖ = ρ := by
    rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, hc]; field_simp
  have hsph : ∀ h : ℝ, ‖sphereCurve x v h‖ = ρ := fun h => by
    rw [norm_sphereCurve hxv (by rw [hvn, hx]), hx]
  have key := abs_sub_le_of_upper_lower (F := fun h => D (sphereCurve x v h))
    (F₀ := fun h => D₀ (sphereCurve x v h)) (a := ⟪ξ, v⟫) (a₀ := ⟪ξ₀, v⟫)
    hAA hη hh₀ hηh
    (fun h hh => by simpa only [sphereCurve_zero] using hup v hxv hvn h hh)
    (fun h hh => by
      have := (abs_le.1 (hlow v hxv hvn h hh)).1
      simp only [sphereCurve_zero]; linarith)
    (fun h _ => hclose _ (hsph h))
  have hin : ⟪ξ - ξ₀, v⟫ = c * ⟪ξ - ξ₀, w⟫ := by rw [hv, real_inner_smul_right]
  have hin' : ⟪ξ₀, v⟫ - ⟪ξ, v⟫ = -(c * ⟪ξ - ξ₀, w⟫) := by
    rw [← hin, inner_sub_left]; ring
  rw [hin', abs_neg, abs_mul, abs_of_pos hc0] at key
  have hcw : c * ‖w‖ = ρ := by rw [hc]; field_simp
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
  have hs : 0 ≤ 2 * sqrt (2 * (A + A₀) * η) := by positivity
  calc |⟪ξ - ξ₀, w⟫| * ρ = c * |⟪ξ - ξ₀, w⟫| * ‖w‖ := by rw [← hcw]; ring
    _ ≤ 2 * sqrt (2 * (A + A₀) * η) * ‖w‖ := by gcongr

/-- **Covector error on a sphere.** Under the hypotheses of `abs_inner_sub_le_of_sphere`, if
`ξ` and `ξ₀` are unit for a self-adjoint `S` (the cometric at `x`), `ξ₀` points outwards with
margin `m` and `ξ` points outwards, then `‖ξ - ξ₀‖ ≤ (1 + 2 ρ ‖S‖ (2K + 1) / m) ε` with
`ε = 2 √(2 (A + A₀) η) / ρ`, once `ε ≤ 1` and `‖S‖ ρ ε ≤ m / 2`. -/
theorem norm_sub_le_of_sphere {D D₀ : Ed d → ℝ} {x ξ ξ₀ : Ed d} {ρ A A₀ η h₀ m K : ℝ}
    {S : Ed d →L[ℝ] Ed d}
    (hρ : 0 < ρ) (hx : ‖x‖ = ρ) (hAA : 0 < A + A₀) (hη : 0 ≤ η) (hh₀ : 0 < h₀)
    (hηh : 2 * η ≤ (A + A₀) * h₀ ^ 2)
    (hup : ∀ v : Ed d, ⟪x, v⟫ = 0 → ‖v‖ = ρ → ∀ h : ℝ, |h| ≤ h₀ →
      D (sphereCurve x v h) ≤ D x + h * ⟪ξ, v⟫ + A * h ^ 2)
    (hlow : ∀ v : Ed d, ⟪x, v⟫ = 0 → ‖v‖ = ρ → ∀ h : ℝ, |h| ≤ h₀ →
      |D₀ (sphereCurve x v h) - D₀ x - h * ⟪ξ₀, v⟫| ≤ A₀ * h ^ 2)
    (hclose : ∀ z : Ed d, ‖z‖ = ρ → |D z - D₀ z| ≤ η)
    (hS : ∀ a b, ⟪a, S b⟫ = ⟪S a, b⟫) (hSx : 0 ≤ ⟪x, S x⟫) (hm : 0 < m) (hK : ‖ξ₀‖ ≤ K)
    (hξ₀ : ⟪ξ₀, S ξ₀⟫ = 1) (hξ : ⟪ξ, S ξ⟫ = 1) (hout₀ : m ≤ ⟪x, S ξ₀⟫) (hout : 0 ≤ ⟪x, S ξ⟫)
    (hε1 : 2 * sqrt (2 * (A + A₀) * η) / ρ ≤ 1)
    (hsmall : ‖S‖ * ρ * (2 * sqrt (2 * (A + A₀) * η) / ρ) ≤ m / 2) :
    ‖ξ - ξ₀‖ ≤ (1 + 2 * ρ * ‖S‖ * (2 * K + 1) / m) * (2 * sqrt (2 * (A + A₀) * η) / ρ) := by
  have htan := abs_inner_sub_le_of_sphere hρ hx hAA hη hh₀ hηh hup hlow hclose
  have := norm_sub_le_of_tangential (x := x) (ξ := ξ₀) (η := ξ) hS hm (by positivity) hε1 hK
    (by rw [hx]; exact hsmall) hSx hξ₀ hξ hout₀ hout htan
  rwa [hx] at this

/-! ## Joining the two covector errors along the flow -/

section Join

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The Grönwall join.** Let `γ, γ₁` solve `ẏ = W(y)` on `[0, T']` inside a set `S` on which
`W` is `K`-Lipschitz and bounded by `M`. If they start `ε₁`-close and `γ₁(T₁)` is `ε₂`-close to
`z`, with `|T₁ - T| ≤ η`, then `‖γ(T) - z‖ ≤ ε₁ e^{K T} + M η + ε₂`.

In use: `γ` is the `g`-ray with the vertical datum, `γ₁` the `g`-ray from the same entry point
to the `g₀`-exit point `a'` (its entry covector is `ε₁ = O(√η)`-close by `norm_sub_le_of_sphere`
for reversed chords), `T₁ = d_g(a, a')`, `T = d_{g₀}(a, a')`, and `z` the `g₀`-exit state (its
covector is `ε₂ = O(√η)`-close by `norm_sub_le_of_sphere`). The constants `K, M` come from a
bound on `W = H_g`'s field over `S`, which is uniform over a `C²`-neighbourhood of `g₀`. -/
theorem norm_sub_le_of_lens_join {W : E → E} {S : Set E} {K : ℝ≥0} {M T T₁ T' ε₁ ε₂ η : ℝ}
    (hW : LipschitzOnWith K W S) (hM : ∀ y ∈ S, ‖W y‖ ≤ M)
    {γ γ₁ : ℝ → E} (hT : 0 ≤ T) (hTT : T ≤ T') (hT₁ : 0 ≤ T₁) (hT₁T : T₁ ≤ T')
    (hγ : ∀ t ∈ Icc (0 : ℝ) T', HasDerivAt γ (W (γ t)) t)
    (hγ₁ : ∀ t ∈ Icc (0 : ℝ) T', HasDerivAt γ₁ (W (γ₁ t)) t)
    (hγS : ∀ t ∈ Icc (0 : ℝ) T', γ t ∈ S) (hγ₁S : ∀ t ∈ Icc (0 : ℝ) T', γ₁ t ∈ S)
    (h0 : ‖γ 0 - γ₁ 0‖ ≤ ε₁) (hη : |T₁ - T| ≤ η) {z : E} (hz : ‖γ₁ T₁ - z‖ ≤ ε₂) :
    ‖γ T - z‖ ≤ ε₁ * Real.exp (K * T) + M * η + ε₂ := by
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 T' := Icc_subset_Icc le_rfl hTT
  have hIco : ∀ t ∈ Ico (0 : ℝ) T, t ∈ Icc (0 : ℝ) T' := fun t ht => hsub (Ico_subset_Icc_self ht)
  have h1 := dist_le_of_trajectories_ODE_of_mem (v := fun _ => W) (s := fun _ => S) (K := K)
    (f := γ) (g := γ₁) (a := 0) (b := T) (δ := ε₁)
    (fun _ _ => hW)
    (fun t ht => (hγ t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht => (hγ t (hIco t ht)).hasDerivWithinAt)
    (fun t ht => hγS t (hIco t ht))
    (fun t ht => (hγ₁ t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht => (hγ₁ t (hIco t ht)).hasDerivWithinAt)
    (fun t ht => hγ₁S t (hIco t ht))
    (by rw [dist_eq_norm]; exact h0) T ⟨hT, le_rfl⟩
  rw [dist_eq_norm, sub_zero, mul_comm] at h1
  have h2 : ‖γ₁ T - γ₁ T₁‖ ≤ M * ‖T - T₁‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := γ₁) (f' := fun t => W (γ₁ t))
      (s := Icc 0 T') (fun t ht => (hγ₁ t ht).hasDerivWithinAt)
      (fun t ht => hM _ (hγ₁S t ht)) (convex_Icc 0 T') ⟨hT₁, hT₁T⟩ ⟨hT, hTT⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hγS 0 ⟨le_rfl, hT.trans hTT⟩))
  have h2' : ‖γ₁ T - γ₁ T₁‖ ≤ M * η := by
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    rw [Real.norm_eq_abs, abs_sub_comm]; exact hη
  calc ‖γ T - z‖ = ‖(γ T - γ₁ T) + (γ₁ T - γ₁ T₁) + (γ₁ T₁ - z)‖ := by congr 1; abel
    _ ≤ ‖γ T - γ₁ T‖ + ‖γ₁ T - γ₁ T₁‖ + ‖γ₁ T₁ - z‖ := norm_add₃_le
    _ ≤ ε₁ * Real.exp (K * T) + M * η + ε₂ := by rw [mul_comm ε₁]; linarith

/-- **Above the exit.** Under `norm_sub_le_of_lens_join`, let `γ₀` be the background ray with
`γ₀(T) = z`, and suppose that on `[T, T'']` both `γ` and `γ₀` solve `ẏ = W₀(y)` in a set `S₀` where
`W₀` is `K₀`-Lipschitz (in use: after the exit both rays stay outside the perturbation, where
`H_g = H_{g₀}`). Then for `t ∈ [T, T'']`,
`‖γ(t) - γ₀(t)‖ ≤ (ε₁ e^{K T} + M η + ε₂) e^{K₀ (t - T)}`: the gauge `Φ` moves points above the
exit by `O(√η)`. -/
theorem norm_sub_le_above_exit {W W₀ : E → E} {S S₀ : Set E} {K K₀ : ℝ≥0}
    {M T T₁ T' T'' ε₁ ε₂ η : ℝ}
    (hW : LipschitzOnWith K W S) (hM : ∀ y ∈ S, ‖W y‖ ≤ M) (hW₀ : LipschitzOnWith K₀ W₀ S₀)
    {γ γ₁ γ₀ : ℝ → E} (hT : 0 ≤ T) (hTT : T ≤ T') (hT₁ : 0 ≤ T₁) (hT₁T : T₁ ≤ T')
    (hγ : ∀ t ∈ Icc (0 : ℝ) T', HasDerivAt γ (W (γ t)) t)
    (hγ₁ : ∀ t ∈ Icc (0 : ℝ) T', HasDerivAt γ₁ (W (γ₁ t)) t)
    (hγS : ∀ t ∈ Icc (0 : ℝ) T', γ t ∈ S) (hγ₁S : ∀ t ∈ Icc (0 : ℝ) T', γ₁ t ∈ S)
    (h0 : ‖γ 0 - γ₁ 0‖ ≤ ε₁) (hη : |T₁ - T| ≤ η) (hz : ‖γ₁ T₁ - γ₀ T‖ ≤ ε₂)
    (hγW₀ : ∀ t ∈ Icc T T'', HasDerivAt γ (W₀ (γ t)) t)
    (hγ₀W₀ : ∀ t ∈ Icc T T'', HasDerivAt γ₀ (W₀ (γ₀ t)) t)
    (hγS₀ : ∀ t ∈ Icc T T'', γ t ∈ S₀) (hγ₀S₀ : ∀ t ∈ Icc T T'', γ₀ t ∈ S₀) :
    ∀ t ∈ Icc T T'', ‖γ t - γ₀ t‖ ≤
      (ε₁ * Real.exp (K * T) + M * η + ε₂) * Real.exp (K₀ * (t - T)) := by
  have hj := norm_sub_le_of_lens_join hW hM hT hTT hT₁ hT₁T hγ hγ₁ hγS hγ₁S h0 hη hz
  have hI : ∀ t ∈ Ico T T'', t ∈ Icc T T'' := fun t ht => Ico_subset_Icc_self ht
  intro t ht
  have := dist_le_of_trajectories_ODE_of_mem (v := fun _ => W₀) (s := fun _ => S₀) (K := K₀)
    (f := γ) (g := γ₀) (a := T) (b := T'')
    (δ := ε₁ * Real.exp (K * T) + M * η + ε₂)
    (fun _ _ => hW₀)
    (fun t ht => (hγW₀ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hγW₀ t (hI t ht)).hasDerivWithinAt)
    (fun t ht => hγS₀ t (hI t ht))
    (fun t ht => (hγ₀W₀ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hγ₀W₀ t (hI t ht)).hasDerivWithinAt)
    (fun t ht => hγ₀S₀ t (hI t ht))
    (by rw [dist_eq_norm]; exact hj) t ht
  rwa [dist_eq_norm] at this

end Join

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

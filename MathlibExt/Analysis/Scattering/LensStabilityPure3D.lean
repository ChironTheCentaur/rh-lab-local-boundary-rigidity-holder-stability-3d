/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Pure lemmas for the quantitative lens step of boundary-rigidity stability (BR-STAB-3D, S3a-1)

In rigidity (`MetricFirstVariationBall3D`) equal boundary distances give equal arrival covectors:
the tangential part of the covector is the derivative of `d(·, y)` along the sphere, and a unit,
outward covector is fixed by its tangential part (`eq_of_tangential_eq_sphere`). With boundary
distances only `η`-close, both steps become estimates. This file holds the parts that are pure
real analysis and linear algebra.

* `abs_le_of_two_sided`: if `h a ≤ B + A h²` for all `|h| ≤ h₀`, with `B ≤ A h₀²`, then
  `|a| ≤ 2 √(A B)`. Fed with an upper Taylor bound for `d_g` and a lower one for `d_{g₀}`,
  `B = 2η`, it gives a tangential covector error `O(√η)`.
* `abs_sub_le_of_upper_lower`: the combination used: an upper Taylor bound for `F`, a lower one
  for `F₀`, `|F - F₀| ≤ η`, give `|a₀ - a| ≤ 2 √(2 (A + A₀) η)`.
* `eq_deriv_of_le_of_eq`: a function touching another from above at a point has the same
  derivative there (used to read off the first-order term of a competitor bound).
* `norm_sub_le_of_tangential`: two `S`-unit vectors `ξ, η` with `⟨x, S ξ⟩ ≥ m > 0`,
  `⟨x, S η⟫ ≥ 0` whose parts orthogonal to `x` are `ε`-close satisfy
  `‖η - ξ‖ ≤ (1 + 2 ‖x‖ ‖S‖ (2K + 1) / m) ε`, `K ≥ ‖ξ‖`, for `ε ≤ 1`, `‖S‖ ‖x‖ ε ≤ m / 2`.
  At `ε = 0` this is `eq_of_tangential_eq_sphere`.

No novelty is claimed: these are the elementary steps of the Stefanov–Uhlmann stability argument.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.LensStabilityPure3D

open Real

/-! ## Two-sided Taylor bound -/

/-- If `h a ≤ A h²` for all `0 < |h| ≤ h₀`, then `a = 0`. -/
lemma eq_zero_of_two_sided {a A h₀ : ℝ} (hA : 0 < A) (hh₀ : 0 < h₀)
    (H : ∀ h : ℝ, |h| ≤ h₀ → h * a ≤ A * h ^ 2) : a = 0 := by
  by_contra ha
  have hpos : 0 < |a| := abs_pos.2 ha
  set t := min h₀ (|a| / (2 * A)) with ht
  have ht0 : 0 < t := lt_min hh₀ (by positivity)
  have hth : t ≤ h₀ := min_le_left _ _
  have hta : t ≤ |a| / (2 * A) := min_le_right _ _
  have key : t * |a| ≤ A * t ^ 2 := by
    rcases le_or_gt 0 a with h | h
    · have := H t (by rw [abs_of_pos ht0]; exact hth)
      rwa [abs_of_nonneg h]
    · have := H (-t) (by rw [abs_neg, abs_of_pos ht0]; exact hth)
      rw [abs_of_neg h]; nlinarith
  have h1 : |a| ≤ A * t := by nlinarith
  have h2 : A * t ≤ |a| / 2 := by
    calc A * t ≤ A * (|a| / (2 * A)) := mul_le_mul_of_nonneg_left hta hA.le
      _ = |a| / 2 := by field_simp
  linarith

/-- **Two-sided Taylor bound.** If `h a ≤ B + A h²` for every `|h| ≤ h₀`, with `0 ≤ B ≤ A h₀²`
and `A > 0`, then `|a| ≤ 2 √(A B)`. -/
theorem abs_le_of_two_sided {a A B h₀ : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hh₀ : 0 < h₀)
    (hBh : B ≤ A * h₀ ^ 2) (H : ∀ h : ℝ, |h| ≤ h₀ → h * a ≤ B + A * h ^ 2) :
    |a| ≤ 2 * sqrt (A * B) := by
  rcases hB.eq_or_lt with h0 | hBpos
  · subst h0
    have := eq_zero_of_two_sided hA hh₀ (fun h hh => by simpa using H h hh)
    simp [this]
  set t := sqrt (B / A) with ht
  have ht0 : 0 < t := sqrt_pos.2 (div_pos hBpos hA)
  have htsq : t ^ 2 = B / A := sq_sqrt (div_pos hBpos hA).le
  have hth : t ≤ h₀ := by
    rw [ht]; apply sqrt_le_iff.2
    exact ⟨hh₀.le, by rw [div_le_iff₀ hA]; linarith⟩
  have hAt : A * t ^ 2 = B := by rw [htsq]; field_simp
  have key : t * |a| ≤ 2 * B := by
    rcases le_or_gt 0 a with h | h
    · have := H t (by rw [abs_of_pos ht0]; exact hth)
      rw [abs_of_nonneg h]; linarith
    · have := H (-t) (by rw [abs_neg, abs_of_pos ht0]; exact hth)
      rw [abs_of_neg h]; nlinarith
  -- `2 B / t = 2 √(A B)`
  have hsAB : sqrt (A * B) = A * t := by
    rw [ht, show A * B = A ^ 2 * (B / A) by field_simp, sqrt_mul (sq_nonneg _), sqrt_sq hA.le]
  rw [hsAB]
  have : |a| ≤ 2 * B / t := by rw [le_div_iff₀ ht0]; linarith
  calc |a| ≤ 2 * B / t := this
    _ = 2 * (A * t) := by rw [← hAt]; field_simp

/-- **Derivatives of `η`-close functions with opposite one-sided Taylor bounds.** If
`F h ≤ F 0 + h a + A h²` and `F₀ h ≥ F₀ 0 + h a₀ - A₀ h²` for `|h| ≤ h₀`, and `|F - F₀| ≤ η` at
`0` and on `[-h₀, h₀]`, with `2 η ≤ (A + A₀) h₀²`, then `|a₀ - a| ≤ 2 √(2 (A + A₀) η)`.
(`F = d_g(·, y)` and `F₀ = d_{g₀}(·, y)` along a great circle of the sphere.) -/
theorem abs_sub_le_of_upper_lower {F F₀ : ℝ → ℝ} {a a₀ A A₀ η h₀ : ℝ}
    (hAA : 0 < A + A₀) (hη : 0 ≤ η) (hh₀ : 0 < h₀) (hηh : 2 * η ≤ (A + A₀) * h₀ ^ 2)
    (hup : ∀ h : ℝ, |h| ≤ h₀ → F h ≤ F 0 + h * a + A * h ^ 2)
    (hlow : ∀ h : ℝ, |h| ≤ h₀ → F₀ 0 + h * a₀ - A₀ * h ^ 2 ≤ F₀ h)
    (hclose : ∀ h : ℝ, |h| ≤ h₀ → |F h - F₀ h| ≤ η) :
    |a₀ - a| ≤ 2 * sqrt (2 * (A + A₀) * η) := by
  have := abs_le_of_two_sided (a := a₀ - a) hAA (by positivity : (0 : ℝ) ≤ 2 * η) hh₀ hηh
    (fun h hh => by
      have h1 := hup h hh
      have h2 := hlow h hh
      have h3 := abs_le.1 (hclose h hh)
      have h4 := abs_le.1 (hclose 0 (by rw [abs_zero]; exact hh₀.le))
      nlinarith)
  rwa [show (A + A₀) * (2 * η) = 2 * (A + A₀) * η by ring] at this

/-! ## Touching from above -/

/-- **Touching from above.** If `f ≤ φ` near `x₀`, `f x₀ = φ x₀`, and both are differentiable at
`x₀` with derivatives `a` and `b`, then `a = b`. -/
theorem eq_deriv_of_le_of_eq {f φ : ℝ → ℝ} {x₀ a b : ℝ} (hle : ∀ᶠ x in nhds x₀, f x ≤ φ x)
    (heq : f x₀ = φ x₀) (hf : HasDerivAt f a x₀) (hφ : HasDerivAt φ b x₀) : a = b := by
  have hmin : IsLocalMin (fun x => φ x - f x) x₀ := by
    filter_upwards [hle] with x hx
    simp only [heq, sub_self]; linarith
  have := hmin.hasDerivAt_eq_zero (hφ.sub hf)
  linarith

/-! ## A unit outward covector from its tangential part, quantitatively -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" a ", " b "⟫" => @inner ℝ _ _ a b

/-- **Quantitative version of `eq_of_tangential_eq_sphere`.** Let `S` be self-adjoint with
`⟨x, S x⟩ ≥ 0`, `ξ, η` with `⟨ξ, S ξ⟩ = ⟨η, S η⟩ = 1`, `⟨x, S ξ⟩ ≥ m > 0`, `⟨x, S η⟩ ≥ 0`, and
`|⟨η - ξ, w⟩| ≤ ε ‖w‖` for every `w ⟂ x`. If `‖ξ‖ ≤ K`, `ε ≤ 1` and `‖S‖ ‖x‖ ε ≤ m / 2`, then
`‖η - ξ‖ ≤ (1 + 2 ‖x‖ ‖S‖ (2K + 1) / m) ε`. -/
theorem norm_sub_le_of_tangential {S : E →L[ℝ] E} (hS : ∀ a b, ⟪a, S b⟫ = ⟪S a, b⟫)
    {x ξ η : E} {m ε K : ℝ} (hm : 0 < m) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hK : ‖ξ‖ ≤ K)
    (hsmall : ‖S‖ * ‖x‖ * ε ≤ m / 2) (hB : 0 ≤ ⟪x, S x⟫)
    (hξ : ⟪ξ, S ξ⟫ = 1) (hη : ⟪η, S η⟫ = 1) (hout : m ≤ ⟪x, S ξ⟫) (hout' : 0 ≤ ⟪x, S η⟫)
    (htan : ∀ w, ⟪x, w⟫ = 0 → |⟪η - ξ, w⟫| ≤ ε * ‖w‖) :
    ‖η - ξ‖ ≤ (1 + 2 * ‖x‖ * ‖S‖ * (2 * K + 1) / m) * ε := by
  have hx : x ≠ 0 := by
    rintro rfl; simp at hout; linarith
  have hxx : 0 < ‖x‖ ^ 2 := by positivity
  set v := η - ξ with hv
  set l := ⟪v, x⟫ / ‖x‖ ^ 2 with hl
  set u := v - l • x with hu
  have hxu : ⟪x, u⟫ = 0 := by
    simp only [u, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, l,
      real_inner_comm x v]
    field_simp; ring
  -- the tangential part is small
  have hvu : ⟪v, u⟫ = ⟪u, u⟫ := by
    have e : v = u + l • x := by simp [u]
    conv_lhs => rw [e]
    rw [inner_add_left, real_inner_smul_left, hxu, mul_zero, add_zero]
  have huε : ‖u‖ ≤ ε := by
    have h1 := htan u hxu
    rw [hvu, real_inner_self_eq_norm_sq] at h1
    rcases (norm_nonneg u).eq_or_lt with h0 | hpos
    · rw [← h0]; exact hε
    · rw [abs_of_nonneg (sq_nonneg _)] at h1
      nlinarith
  have hηe : η = (ξ + u) + l • x := by
    simp only [u, v]; abel
  set ζ := ξ + u
  set A' := ⟪x, S ζ⟫
  set B := ⟪x, S x⟫
  have hSx : ‖S x‖ ≤ ‖S‖ * ‖x‖ := S.le_opNorm x
  have hSu : |⟪x, S u⟫| ≤ ‖S‖ * ‖x‖ * ε := by
    calc |⟪x, S u⟫| ≤ ‖x‖ * ‖S u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖S‖ * ‖u‖) := mul_le_mul_of_nonneg_left (S.le_opNorm u) (norm_nonneg _)
      _ ≤ ‖x‖ * (‖S‖ * ε) := by gcongr
      _ = ‖S‖ * ‖x‖ * ε := by ring
  have hA'eq : A' = ⟪x, S ξ⟫ + ⟪x, S u⟫ := by
    simp only [A', ζ, map_add, inner_add_right]
  have hA' : m / 2 ≤ A' := by
    rw [hA'eq]; have := (abs_le.1 hSu).1; linarith
  have hA'pos : 0 < A' := by linarith
  -- the defect of `ζ` from being unit
  set δ := 1 - ⟪ζ, S ζ⟫ with hδ
  have hζζ : ⟪ζ, S ζ⟫ = ⟪ξ, S ξ⟫ + 2 * ⟪u, S ξ⟫ + ⟪u, S u⟫ := by
    simp only [ζ, map_add, inner_add_left, inner_add_right]
    rw [hS ξ u, real_inner_comm (S ξ) u]; ring
  have huSξ : |⟪u, S ξ⟫| ≤ ‖S‖ * K * ε := by
    calc |⟪u, S ξ⟫| ≤ ‖u‖ * ‖S ξ‖ := abs_real_inner_le_norm _ _
      _ ≤ ε * (‖S‖ * K) := by
          gcongr
          exact (S.le_opNorm ξ).trans (mul_le_mul_of_nonneg_left hK (norm_nonneg _))
      _ = ‖S‖ * K * ε := by ring
  have huSu : |⟪u, S u⟫| ≤ ‖S‖ * ε := by
    calc |⟪u, S u⟫| ≤ ‖u‖ * ‖S u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖S‖ * ‖u‖) := mul_le_mul_of_nonneg_left (S.le_opNorm u) (norm_nonneg _)
      _ ≤ ε * (‖S‖ * ε) := by gcongr
      _ ≤ ‖S‖ * ε := by
          have : ‖S‖ * ε * ε ≤ ‖S‖ * ε * 1 :=
            mul_le_mul_of_nonneg_left hε1 (mul_nonneg (norm_nonneg _) hε)
          nlinarith
  have hδb : |δ| ≤ ‖S‖ * (2 * K + 1) * ε := by
    rw [hδ, hζζ, hξ]
    have h1 := abs_le.1 huSξ; have h2 := abs_le.1 huSu
    rw [abs_le]; constructor <;> nlinarith
  -- the normal coefficient
  have hexp : ⟪η, S η⟫ = ⟪ζ, S ζ⟫ + 2 * l * A' + l ^ 2 * B := by
    rw [hηe]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [hS ζ x, real_inner_comm x (S ζ)]; simp only [A', B]; ring
  have hlin : ⟪x, S η⟫ = A' + l * B := by
    rw [hηe]; simp only [map_add, map_smul, inner_add_right, real_inner_smul_right]; rfl
  have hvul : η - ξ = u + l • x := by simp [u, v]
  rw [hlin] at hout'
  rw [hη] at hexp
  clear_value δ A' B ζ u l v
  have hquad : l * (2 * A' + l * B) = δ := by rw [hδ]; linear_combination -hexp
  have hlb : |l| * A' ≤ |δ| := by
    rcases le_or_gt 0 l with h | h
    · rw [abs_of_nonneg h]
      have h1 : l * (2 * A') ≤ l * (2 * A' + l * B) :=
        mul_le_mul_of_nonneg_left (by have := mul_nonneg h hB; linarith) h
      rw [hquad] at h1
      have := mul_nonneg h hA'pos.le
      linarith [le_abs_self δ]
    · rw [abs_of_neg h]
      have h2 : A' ≤ 2 * A' + l * B := by linarith
      have h1 : -l * A' ≤ -l * (2 * A' + l * B) := mul_le_mul_of_nonneg_left h2 (by linarith)
      have h3 : -l * (2 * A' + l * B) = -δ := by rw [← hquad]; ring
      rw [h3] at h1
      linarith [neg_abs_le δ]
  have hl2 : |l| ≤ 2 * (‖S‖ * (2 * K + 1) * ε) / m := by
    rw [le_div_iff₀ hm]
    have := mul_le_mul_of_nonneg_left hA' (abs_nonneg l)
    linarith
  calc ‖v‖ = ‖u + l • x‖ := by rw [hv, hvul]
    _ ≤ ‖u‖ + |l| * ‖x‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ε + 2 * (‖S‖ * (2 * K + 1) * ε) / m * ‖x‖ := by gcongr
    _ = (1 + 2 * ‖x‖ * ‖S‖ * (2 * K + 1) / m) * ε := by ring

end MathlibExt.Analysis.Scattering.LensStabilityPure3D

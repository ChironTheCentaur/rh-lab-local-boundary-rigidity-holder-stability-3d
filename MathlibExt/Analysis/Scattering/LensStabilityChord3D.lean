/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LensStabilityFlow3D

/-!
# One chord of the quantitative lens: close distances give close geodesics (BR-STAB-3D, S3a-4b)

`MetricFirstVariationBall3D.metricFlow_eq_of_boundaryDist_eq` says: if two cometrics agree on the
sphere `‖z‖ = ρ` and have equal boundary distances there, a `G₂`-chord `a → a'` crossing the ball
is also a `G₁`-chord, with the same endpoint and covector. Here the boundary distances are only
`η`-close, and the conclusion becomes `‖φ^{G₁}_T(a, θ) - φ^{G₂}_T(a, θ)‖ = O(√η)`.

* `SphereUpperPair`, `SphereTwoSidedPair`: the second-order Taylor bounds of `d_g(·, y)` along the
  great circles through `x`, with first-order term the arrival covector. The upper one is
  `MetricSemiconcave3D.exists_riemDist_upper_sphere` (S3a-3, uniform over the metric), the
  two-sided one `MetricPolarJoint3D.exists_riemDist_taylor2_sphere` (S3a-2, for the background).
* `norm_metricFlow_sub_le_of_boundaryDist_close`: the quantitative lens step along one chord.
  Exit end: the arrival covectors are `Lε`-close (`norm_sub_le_of_sphere`); entry end: the same
  for the reversed chords, so the `G₁`-chord to `a'` starts `Lε`-close to `θ`; lengths differ by
  `η`; the Grönwall join (`exists_metricFlow_join`) closes the argument. Here
  `ε = 2 √(2 (A + A₀) η) / ρ` and `L = 1 + 2 ρ S (2K + 1) / m`.

No novelty is claimed: this is the lens step of the Stefanov–Uhlmann stability argument.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set
open scoped NNReal
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.LensStabilityPure3D

variable {d : ℕ}

/-- **Upper Taylor bound on the sphere for one pair** `(y, x)`: along every great circle through
`x` with tangent `w`, `d_g(z_h, y) ≤ d_g(x, y) + h ⟨ξ_end, w⟩ + A h²`, for every polar ray
`ζ` from `y` to `x`. -/
def SphereUpperPair {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)
    (U : Set (Ed d)) (g : AnisoMatR d) (ρ A h₀ : ℝ) (y x : Ed d) : Prop :=
  ∀ ζ ∈ metricPolarDomain hG hR y U, metricExp hG hR y ζ = x →
    ∀ w : Ed d, ⟪x, w⟫ = 0 → ‖w‖ = ρ → ∀ h : ℝ, |h| ≤ h₀ →
      riemDist (closedBall (0 : Ed d) ρ) g (sphereCurve x w h) y ≤
        riemDist (closedBall (0 : Ed d) ρ) g x y + h * ⟪metricEndCovector hG hR y ζ, w⟫ +
          A * h ^ 2

/-- **Two-sided Taylor bound on the sphere for one pair** `(y, x)`. -/
def SphereTwoSidedPair {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)
    (U : Set (Ed d)) (g : AnisoMatR d) (ρ A₀ h₀ : ℝ) (y x : Ed d) : Prop :=
  ∀ ζ ∈ metricPolarDomain hG hR y U, metricExp hG hR y ζ = x →
    ∀ w : Ed d, ⟪x, w⟫ = 0 → ‖w‖ = ρ → ∀ h : ℝ, |h| ≤ h₀ →
      |riemDist (closedBall (0 : Ed d) ρ) g (sphereCurve x w h) y -
        riemDist (closedBall (0 : Ed d) ρ) g x y -
          h * ⟪metricEndCovector hG hR y ζ, w⟫| ≤ A₀ * h ^ 2

lemma inner_cometric_self_nonneg {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) (x : Ed d) :
    0 ≤ ⟪x, G x x⟫ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (hG.pos x x hx).le

lemma inner_cometric_eq_one {G : Ed d → Ed d →L[ℝ] Ed d} {q : Phase d}
    (h : metricHam G q = 1 / 2) : ⟪q.2, G q.1 q.2⟫ = 1 := by
  unfold metricHam at h; linarith

lemma norm_phase_fst_eq {x u v : Ed d} : ‖((x, u) : Phase d) - (x, v)‖ = ‖u - v‖ := by
  rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero]
  exact max_eq_right (norm_nonneg _)

section Chord

variable {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d} (hG₁ : IsCometric G₁) (hG₂ : IsCometric G₂)
  {R : ℝ} (hR : 0 < R)

/-- **The quantitative lens step along one chord.** Let `G₁, G₂` agree on the sphere
`‖z‖ = ρ`, have the sphere first variation, and boundary distances `η`-close on the sphere. Let
`θ` be a unit `G₂`-datum at a sphere point `a`, inward with margin `m`, whose `G₂`-geodesic stays
in `U` and reaches the sphere point `a' ≠ a` at time `T`, outward with margin `m`. With the upper
Taylor bound (constant `A`) for `g₁` and the two-sided one (constant `A₀`) for `g₂` at the pairs
`(a, a')` and `(a', a)`, and the uniform Grönwall join of `G₁` (constant `B`):
`‖φ^{G₁}_T(a, θ) - φ^{G₂}_T(a, θ)‖ ≤ L ε e^{B T} + B η + L ε`,
`ε = 2 √(2 (A + A₀) η) / ρ`, `L = 1 + 2 ρ S (2K + 1) / m`. -/
theorem norm_metricFlow_sub_le_of_boundaryDist_close {U : Set (Ed d)}
    (hU₁ : IsMetricSimpleOn hG₁ hR U) {ρ : ℝ} (hρ : 0 < ρ) {g₁ g₂ : AnisoMatR d}
    (hfv₁ : HasSphereFirstVariation hG₁ hR U g₁ ρ) (hfv₂ : HasSphereFirstVariation hG₂ hR U g₂ ρ)
    (hGs : ∀ z : Ed d, ‖z‖ = ρ → G₁ z = G₂ z) {η : ℝ} (hη : 0 ≤ η)
    (hclose : ∀ p : Ed d, ‖p‖ = ρ → ∀ p' : Ed d, ‖p'‖ = ρ →
      |riemDist (closedBall (0 : Ed d) ρ) g₁ p p' - riemDist (closedBall (0 : Ed d) ρ) g₂ p p'| ≤ η)
    {a θ : Ed d} (ha : ‖a‖ = ρ) (haU : a ∈ U) (hθ : metricHam G₂ (a, θ) = 1 / 2)
    {T : ℝ} (hT : 0 < T) (hin : ∀ t ∈ Ioc 0 T, (metricFlow hG₂ hR t (a, θ)).1 ∈ U)
    (hend : ‖(metricFlow hG₂ hR T (a, θ)).1‖ = ρ) (hne : (metricFlow hG₂ hR T (a, θ)).1 ≠ a)
    {A A₀ h₀ m K S B : ℝ}
    (hup₁ : SphereUpperPair hG₁ hR U g₁ ρ A h₀ a (metricFlow hG₂ hR T (a, θ)).1)
    (hup₂ : SphereUpperPair hG₁ hR U g₁ ρ A h₀ (metricFlow hG₂ hR T (a, θ)).1 a)
    (hlow₁ : SphereTwoSidedPair hG₂ hR U g₂ ρ A₀ h₀ a (metricFlow hG₂ hR T (a, θ)).1)
    (hlow₂ : SphereTwoSidedPair hG₂ hR U g₂ ρ A₀ h₀ (metricFlow hG₂ hR T (a, θ)).1 a)
    (hm : 0 < m) (hstart : ⟪a, G₂ a θ⟫ ≤ -m)
    (hout : m ≤ ⟪(metricFlow hG₂ hR T (a, θ)).1,
      G₂ (metricFlow hG₂ hR T (a, θ)).1 (metricFlow hG₂ hR T (a, θ)).2⟫)
    (hKθ : ‖θ‖ ≤ K) (hKθ' : ‖(metricFlow hG₂ hR T (a, θ)).2‖ ≤ K)
    (hSa : ‖G₂ a‖ ≤ S) (hSa' : ‖G₂ (metricFlow hG₂ hR T (a, θ)).1‖ ≤ S)
    (hAA : 0 < A + A₀) (hh₀ : 0 < h₀) (hηh : 2 * η ≤ (A + A₀) * h₀ ^ 2)
    (hε1 : 2 * sqrt (2 * (A + A₀) * η) / ρ ≤ 1)
    (hsmall : S * ρ * (2 * sqrt (2 * (A + A₀) * η) / ρ) ≤ m / 2)
    (hjoin : ∀ (q q₁ z : Phase d) (T T₁ ε₁ ε₂ η : ℝ), 0 ≤ T → 0 ≤ T₁ → ‖q - q₁‖ ≤ ε₁ →
      |T₁ - T| ≤ η → ‖metricFlow hG₁ hR T₁ q₁ - z‖ ≤ ε₂ →
      ‖metricFlow hG₁ hR T q - z‖ ≤ ε₁ * Real.exp (B * T) + B * η + ε₂) :
    ‖metricFlow hG₁ hR T (a, θ) - metricFlow hG₂ hR T (a, θ)‖ ≤
      (1 + 2 * ρ * S * (2 * K + 1) / m) * (2 * sqrt (2 * (A + A₀) * η) / ρ) *
          Real.exp (B * T) + B * η +
        (1 + 2 * ρ * S * (2 * K + 1) / m) * (2 * sqrt (2 * (A + A₀) * η) / ρ) := by
  set a' := (metricFlow hG₂ hR T (a, θ)).1 with ha'def
  set θ' := (metricFlow hG₂ hR T (a, θ)).2 with hθ'def
  set ε := 2 * sqrt (2 * (A + A₀) * η) / ρ with hεdef
  set L := 1 + 2 * ρ * S * (2 * K + 1) / m with hLdef
  have hε0 : 0 ≤ ε := by positivity
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hKθ
  -- the constant with `‖S'‖ ≤ S` in place of `S`
  have hLmono : ∀ S' : Ed d →L[ℝ] Ed d, ‖S'‖ ≤ S →
      (1 + 2 * ρ * ‖S'‖ * (2 * K + 1) / m) * ε ≤ L * ε := fun S' hS' => by
    refine mul_le_mul_of_nonneg_right ?_ hε0
    have : 2 * ρ * ‖S'‖ * (2 * K + 1) ≤ 2 * ρ * S * (2 * K + 1) := by gcongr
    have := div_le_div_of_nonneg_right this hm.le
    linarith
  have hsmall' : ∀ S' : Ed d →L[ℝ] Ed d, ‖S'‖ ≤ S → ‖S'‖ * ρ * ε ≤ m / 2 := fun S' hS' =>
    le_trans (by gcongr) hsmall
  have hθ0 : θ ≠ 0 := by rintro rfl; simp [metricHam] at hθ
  have haB : a ∈ closedBall (0 : Ed d) ρ := by rw [mem_closedBall_zero_iff, ha]
  have ha'B : a' ∈ closedBall (0 : Ed d) ρ := by rw [mem_closedBall_zero_iff, hend]
  -- the `G₂`-chord as a polar ray
  have hN2 : metricNorm G₂ a (T • θ) = T := by
    rw [metricNorm_smul _ _ hT.le, metricNorm_eq_one hθ, mul_one]
  have hD2 : metricDir G₂ a (T • θ) = θ := by
    rw [metricDir_smul hG₂ _ _ hT, metricDir_eq_self hθ]
  have hζ₂ : T • θ ∈ metricPolarDomain hG₂ hR a U := by
    refine ⟨smul_ne_zero hT.ne' hθ0, fun s hs => ?_⟩
    rw [metricExp_smul hG₂ hR _ _ hs.1, hN2, hD2]
    exact hin _ ⟨mul_pos hs.1 hT, by nlinarith [hs.2]⟩
  have he₂ : metricExp hG₂ hR a (T • θ) = a' := by rw [metricExp, hN2, hD2]
  have hend₂ : metricEndCovector hG₂ hR a (T • θ) = θ' := by rw [metricEndCovector, hN2, hD2]
  have ha'U : a' ∈ U := hin T ⟨hT, le_rfl⟩
  obtain ⟨ζ₁, hζ₁, he₁⟩ := (hU₁.bijOn a haU).surjOn ⟨ha'U, hne⟩
  -- lengths
  obtain ⟨hN₁, hout₁, -⟩ := hfv₁ a haB ζ₁ hζ₁ (by rw [he₁, hend]) (by rw [he₁]; exact hne)
  obtain ⟨hN₂, -, -⟩ := hfv₂ a haB (T • θ) hζ₂ (by rw [he₂, hend]) (by rw [he₂]; exact hne)
  rw [he₁] at hN₁ hout₁
  rw [he₂, hN2] at hN₂
  set N₁ := metricNorm G₁ a ζ₁ with hN₁def
  set θ₁ := metricDir G₁ a ζ₁ with hθ₁def
  set e₁ := metricEndCovector hG₁ hR a ζ₁ with he₁def
  have hlen : |N₁ - T| ≤ η := by rw [hN₁, hN₂]; exact hclose a' hend a ha
  have hN₁pos : 0 < N₁ := metricNorm_pos hG₁ hζ₁.1
  have hθ₁ : metricHam G₁ (a, θ₁) = 1 / 2 := metricHam_metricDir hG₁ hζ₁.1
  have hflow₁ : metricFlow hG₁ hR N₁ (a, θ₁) = (a', e₁) := Prod.ext he₁ rfl
  have hGa' : G₁ a' = G₂ a' := hGs a' hend
  have hGa : G₁ a = G₂ a := hGs a ha
  -- exit end: the arrival covectors
  have hE₁ := metricHam_endCovector hG₁ hR (p := a) hζ₁.1
  rw [he₁] at hE₁
  have hexit : ‖e₁ - θ'‖ ≤ L * ε := by
    refine le_trans ?_ (hLmono _ hSa')
    refine norm_sub_le_of_sphere (D := fun z => riemDist (closedBall (0 : Ed d) ρ) g₁ z a)
      (D₀ := fun z => riemDist (closedBall (0 : Ed d) ρ) g₂ z a) (S := G₂ a') hρ hend hAA hη hh₀
      hηh (fun v hv hvn h hh => hup₁ ζ₁ hζ₁ he₁ v hv hvn h hh)
      (fun v hv hvn h hh => by
        have := hlow₁ (T • θ) hζ₂ he₂ v hv hvn h hh
        rwa [hend₂] at this)
      (fun z hz => hclose z hz a ha) (fun u w => (hG₂.symm a' u w).symm)
      (inner_cometric_self_nonneg hG₂ a') hm hKθ'
      (by
        have := metricFlow_ham hG₂ hR (a, θ) T
        rw [hθ] at this
        exact inner_cometric_eq_one this)
      (by
        have := inner_cometric_eq_one hE₁
        simpa [hGa'] using this)
      hout (by rw [← hGa']; exact hout₁) hε1 (hsmall' _ hSa')
  -- entry end: the reversed chords
  have hin₂ : ∀ u ∈ Ico 0 T, (metricFlow hG₂ hR u (a, θ)).1 ∈ U := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · rw [← h, metricFlow_zero]; exact haU
    · exact hin u ⟨h, hu.2.le⟩
  have hin₁ : ∀ u ∈ Ico 0 N₁, (metricFlow hG₁ hR u (a, θ₁)).1 ∈ U := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · rw [← h, metricFlow_zero]; exact haU
    · have hs : u / N₁ ∈ Ioc (0 : ℝ) 1 := ⟨div_pos h hN₁pos, (div_le_one hN₁pos).2 hu.2.le⟩
      have := hζ₁.2 _ hs
      rw [metricExp_smul hG₁ hR _ _ hs.1, div_mul_cancel₀ _ hN₁pos.ne'] at this
      exact this
  have hP₂ := reverse_mem_metricPolarDomain hR hG₂ hθ hT hin₂
  have hP₁ := reverse_mem_metricPolarDomain hR hG₁ hθ₁ hN₁pos hin₁
  obtain ⟨-, -, her₂, hendr₂⟩ := metricExp_reverse hG₂ hR hθ hT
  obtain ⟨-, -, her₁, hendr₁⟩ := metricExp_reverse hG₁ hR hθ₁ hN₁pos
  rw [hflow₁] at hP₁ her₁ hendr₁
  simp only at hP₁ her₁ hendr₁
  have hc₂ : metricEndCovector hG₂ hR a' (T • -θ') = -θ := hendr₂
  have hc₁ : metricEndCovector hG₁ hR a' (N₁ • -e₁) = -θ₁ := hendr₁
  have ha'B' : a' ∈ closedBall (0 : Ed d) ρ := ha'B
  obtain ⟨-, houtr₁, -⟩ := hfv₁ a' ha'B' (N₁ • -e₁) hP₁ (by rw [her₁, ha]) (by rw [her₁]; exact hne.symm)
  rw [her₁, hc₁] at houtr₁
  have hentry : ‖-θ₁ - -θ‖ ≤ L * ε := by
    refine le_trans ?_ (hLmono _ hSa)
    refine norm_sub_le_of_sphere (D := fun z => riemDist (closedBall (0 : Ed d) ρ) g₁ z a')
      (D₀ := fun z => riemDist (closedBall (0 : Ed d) ρ) g₂ z a') (S := G₂ a) hρ ha hAA hη hh₀
      hηh (fun v hv hvn h hh => by
        have := hup₂ (N₁ • -e₁) hP₁ her₁ v hv hvn h hh
        rwa [hc₁] at this)
      (fun v hv hvn h hh => by
        have := hlow₂ (T • -θ') hP₂ her₂ v hv hvn h hh
        rwa [hc₂] at this)
      (fun z hz => hclose z hz a' hend) (fun u w => (hG₂.symm a u w).symm)
      (inner_cometric_self_nonneg hG₂ a) hm (by rwa [norm_neg])
      (by
        have := inner_cometric_eq_one hθ
        simpa [map_neg, inner_neg_left, inner_neg_right] using this)
      (by
        have := inner_cometric_eq_one hθ₁
        simpa [hGa, map_neg, inner_neg_left, inner_neg_right] using this)
      (by rw [map_neg, inner_neg_right]; linarith)
      (by rw [← hGa]; exact houtr₁) hε1 (hsmall' _ hSa)
  have hentry' : ‖((a, θ) : Phase d) - (a, θ₁)‖ ≤ L * ε := by
    rw [norm_phase_fst_eq, ← neg_sub_neg, norm_sub_rev]; rwa [norm_sub_rev] at hentry
  have hz : ‖metricFlow hG₁ hR N₁ (a, θ₁) - (a', θ')‖ ≤ L * ε := by
    rw [hflow₁, norm_phase_fst_eq]; exact hexit
  have key := hjoin (a, θ) (a, θ₁) (a', θ') T N₁ (L * ε) (L * ε) η hT.le hN₁pos.le hentry' hlen hz
  have hpair : metricFlow hG₂ hR T (a, θ) = (a', θ') := rfl
  rw [hpair]
  exact key

end Chord

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

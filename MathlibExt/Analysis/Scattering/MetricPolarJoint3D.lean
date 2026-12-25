/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricFirstVariationBall3D

/-!
# The polar radius is jointly smooth, with a uniform Taylor bound (BR-STAB-3D, S3a-2)

For a metric `g = G⁻¹` simple on an open `U`, the polar radius `r_p(y) = d_g(p, y)`
(`metricPolarCalib`) is `C¹` in `y` for fixed `p` (`metricPolarCalib_hasFDeriv`). For the
quantitative lens step of boundary-rigidity stability we need a second-order bound for
`y ↦ d_{g₀}(p, y)` that is uniform in the base point `p`; by compactness this follows once
`(p, y) ↦ r_p(y)` is jointly `Cⁿ` on `{p ∈ U, y ∈ U \ {p}}`.

* `contDiffAt_metricExpJ`: `(p, ξ) ↦ exp_p(ξ)` is jointly `Cⁿ` off `ξ = 0`.
* `isOpen_metricPolarDomainJ`: the joint punctured domain `{(p, ξ) | p ∈ U, ξ ∈ D_p}` is open.
* `contDiffAt_metricPolarCalib_joint`: the inverse function theorem for `(p, ξ) ↦ (p, exp_p ξ)`
  (its derivative is block triangular with the onto `D exp_p(ξ)` on the diagonal) gives that
  `(p, y) ↦ r_p(y)` is `Cⁿ` near every `(p, exp_p ξ)`, `ξ ∈ D_p`.
* `contDiffOn_metricPolarCalib_joint`: hence `Cⁿ` on `{(p, y) | p ∈ U, y ∈ U, y ≠ p}`.
* `abs_taylor2_le`: `|F b - F a - DF(a)(b - a)| ≤ M ‖b - a‖²` on a convex set where `‖D²F‖ ≤ M`.
* `exists_taylor2_sphereCurve`: a second-order Taylor bound for `h ↦ r_y(cos h x + sin h v)`,
  uniform over a compact set of off-diagonal pairs `(y, x)`.
* `exists_riemDist_taylor2_sphere`: the same for `d_g(·, y)` on a sphere of a convex ball, with
  the first-order term `h ⟨ξ_end, w⟩` (S3a-2 of BR-STAB-3D: the lower bound `hlow` of
  `LensStabilityPure3D.abs_sub_le_of_upper_lower` for the background metric).

No novelty is claimed (inverse function theorem with parameters).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D

variable {d : ℕ}

section Joint

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- The joint polar exponential `(p, ξ) ↦ exp_p(ξ)`. -/
def metricExpJ (z : Ed d × Ed d) : Ed d := metricExp hG hR z.1 z.2

include hG in
lemma contDiff_inner_cometric_joint :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Ed d × Ed d => ⟪z.2, G z.1 z.2⟫) :=
  contDiff_snd.inner ℝ ((hG.smooth.comp contDiff_fst).clm_apply contDiff_snd)

include hG in
lemma contDiffAt_metricNorm_joint {z : Ed d × Ed d} (hz : z.2 ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (fun z : Ed d × Ed d => metricNorm G z.1 z.2) z :=
  ((contDiff_inner_cometric_joint hG).contDiffAt.of_le (by exact_mod_cast le_top)).sqrt
    (hG.pos z.1 z.2 hz).ne'

include hG in
lemma contDiffAt_metricDir_joint {z : Ed d × Ed d} (hz : z.2 ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (fun z : Ed d × Ed d => metricDir G z.1 z.2) z :=
  ((contDiffAt_metricNorm_joint hG hz n).inv (metricNorm_pos hG hz).ne').smul contDiffAt_snd

/-- `(p, ξ) ↦ exp_p(ξ)` is jointly `Cⁿ` away from `ξ = 0`. -/
lemma contDiffAt_metricExpJ {z : Ed d × Ed d} (hz : z.2 ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (metricExpJ hG hR) z := by
  have hin : ContDiffAt ℝ n
      (fun z : Ed d × Ed d => ((z.1, metricDir G z.1 z.2), metricNorm G z.1 z.2)) z :=
    (contDiffAt_fst.prodMk (contDiffAt_metricDir_joint hG hz n)).prodMk
      (contDiffAt_metricNorm_joint hG hz n)
  exact (contDiff_metricFlow_fst hG hR n).contDiffAt.comp z hin

/-- The joint punctured domain is open. -/
lemma isOpen_metricPolarDomainJ {U : Set (Ed d)} (hUo : IsOpen U) :
    IsOpen {z : Ed d × Ed d | z.1 ∈ U ∧ z.2 ∈ metricPolarDomain hG hR z.1 U} := by
  set X := {z : Ed d × Ed d // z.2 ≠ 0}
  set F : X × ℝ → Ed d := fun w =>
    (metricFlow hG hR (w.2 * metricNorm G w.1.1.1 w.1.1.2)
      (w.1.1.1, metricDir G w.1.1.1 w.1.1.2)).1
  have hdir : Continuous fun x : X => metricDir G x.1.1 x.1.2 :=
    continuous_iff_continuousAt.2 fun x =>
      (contDiffAt_metricDir_joint hG x.2 0).continuousAt.comp continuous_subtype_val.continuousAt
  have hrad : Continuous fun x : X => metricNorm G x.1.1 x.1.2 :=
    continuous_iff_continuousAt.2 fun x =>
      (contDiffAt_metricNorm_joint hG x.2 0).continuousAt.comp continuous_subtype_val.continuousAt
  have hF : Continuous F := by
    have hin : Continuous fun w : X × ℝ =>
        (((w.1.1.1, metricDir G w.1.1.1 w.1.1.2) : Phase d),
          w.2 * metricNorm G w.1.1.1 w.1.1.2) :=
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (hdir.comp continuous_fst)).prodMk (continuous_snd.mul (hrad.comp continuous_fst))
    exact (contDiff_metricFlow_fst hG hR 0).continuous.comp hin
  have hA := isOpen_setOf_forall_Icc hF hUo 0 1
  have heq : {z : Ed d × Ed d | z.1 ∈ U ∧ z.2 ∈ metricPolarDomain hG hR z.1 U} =
      Subtype.val '' {x : X | ∀ l ∈ Icc (0 : ℝ) 1, F (x, l) ∈ U} := by
    ext z
    constructor
    · rintro ⟨hz1, hv, hs⟩
      refine ⟨⟨z, hv⟩, fun l hl => ?_, rfl⟩
      rcases hl.1.lt_or_eq with h | h
      · have := hs l ⟨h, hl.2⟩
        rwa [metricExp_smul hG hR _ _ h] at this
      · simp only [F, ← h, zero_mul, metricFlow_zero]; exact hz1
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, x.2, fun s hs => ?_⟩
      · have := hx 0 ⟨le_rfl, zero_le_one⟩
        simpa [F, metricFlow_zero] using this
      · rw [metricExp_smul hG hR _ _ hs.1]
        exact hx s ⟨hs.1.le, hs.2⟩
  rw [heq]
  exact (isOpen_ne_fun continuous_snd continuous_const).isOpenMap_subtype_val _ hA

/-- `D_{(p,ξ)} exp` restricted to the `ξ` slot is `D exp_p(ξ)`. -/
lemma fderiv_metricExpJ_inr {p ξ : Ed d} (hξ : ξ ≠ 0) (b : Ed d) :
    fderiv ℝ (metricExpJ hG hR) (p, ξ) (0, b) = fderiv ℝ (metricExp hG hR p) ξ b := by
  have hJ : DifferentiableAt ℝ (metricExpJ hG hR) (p, ξ) :=
    (contDiffAt_metricExpJ hG hR (z := (p, ξ)) hξ 1).differentiableAt one_ne_zero
  have hi : HasFDerivAt (fun η : Ed d => ((p, η) : Ed d × Ed d))
      (ContinuousLinearMap.inr ℝ (Ed d) (Ed d)) ξ :=
    (hasFDerivAt_const p ξ).prodMk (hasFDerivAt_id ξ)
  have hc := hJ.hasFDerivAt.comp ξ hi
  have hfun : (metricExpJ hG hR ∘ fun η : Ed d => ((p, η) : Ed d × Ed d)) = metricExp hG hR p :=
    rfl
  rw [hfun] at hc
  rw [hc.fderiv]
  rfl

/-- **Joint smoothness of the polar radius.** If `g` is simple on `U`, `p ∈ U` and `ξ ∈ D_p`,
then `(p', y) ↦ r_{p'}(y)` is `Cⁿ` near `(p, exp_p ξ)`. -/
theorem contDiffAt_metricPolarCalib_joint {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {p : Ed d} (hp : p ∈ U) {ξ : Ed d} (hξ : ξ ∈ metricPolarDomain hG hR p U) (n : ℕ)
    (hn : n ≠ 0) :
    ContDiffAt ℝ n (fun w : Ed d × Ed d => metricPolarCalib hG hR U w.1 w.2)
      (p, metricExp hG hR p ξ) := by
  set z₀ : Ed d × Ed d := (p, ξ)
  have hv : ξ ≠ 0 := hξ.1
  set Ψ : Ed d × Ed d → Ed d × Ed d := fun z => (z.1, metricExpJ hG hR z)
  have hJ := contDiffAt_metricExpJ hG hR (z := z₀) hv n
  have hΨ : ContDiffAt ℝ n Ψ z₀ := contDiffAt_fst.prodMk hJ
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  set DJ := fderiv ℝ (metricExpJ hG hR) z₀
  set L : Ed d × Ed d →L[ℝ] Ed d × Ed d := (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).prod DJ
  have hsurj0 : Surjective (fderiv ℝ (metricExp hG hR p) ξ) := hU.surj p hp ξ hξ
  have hinj0 : Injective (fderiv ℝ (metricExp hG hR p) ξ) :=
    (LinearMap.injective_iff_surjective
      (f := ((fderiv ℝ (metricExp hG hR p) ξ : Ed d →L[ℝ] Ed d) : Ed d →ₗ[ℝ] Ed d))).2 hsurj0
  have hinj : Injective L := by
    intro a b hab
    have h1 : a.1 = b.1 := by have := congrArg Prod.fst hab; exact this
    have h2 : DJ a = DJ b := by have := congrArg Prod.snd hab; exact this
    have hsplit : ∀ c : Ed d × Ed d, c = (c.1, 0) + (0, c.2) := fun c => by simp
    have h3 : DJ (0, a.2) = DJ (0, b.2) := by
      have ea := hsplit a; have eb := hsplit b
      rw [ea, eb, map_add, map_add, h1] at h2
      exact add_left_cancel h2
    rw [fderiv_metricExpJ_inr hG hR hv, fderiv_metricExpJ_inr hG hR hv] at h3
    have h4 := hinj0 h3
    exact Prod.ext h1 h4
  have hsurj : Surjective L :=
    (LinearMap.injective_iff_surjective (f := (L : Ed d × Ed d →ₗ[ℝ] Ed d × Ed d))).1 hinj
  set e : (Ed d × Ed d) ≃L[ℝ] (Ed d × Ed d) :=
    (LinearEquiv.ofBijective (L : Ed d × Ed d →ₗ[ℝ] Ed d × Ed d)
      ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have he : (e : Ed d × Ed d →L[ℝ] Ed d × Ed d) = L := by ext <;> rfl
  have hΨd : HasFDerivAt Ψ (e : Ed d × Ed d →L[ℝ] Ed d × Ed d) z₀ := by
    rw [he]
    exact hasFDerivAt_fst.prodMk (hJ.differentiableAt hn').hasFDerivAt
  have hs := hΨ.hasStrictFDerivAt hΨd hn'
  set Li := hs.localInverse Ψ e z₀
  have hLc : ContDiffAt ℝ n Li (Ψ z₀) := hΨ.to_localInverse hΨd hn'
  have hLv : Li (Ψ z₀) = z₀ := hs.localInverse_apply_image
  have hΨz : Ψ z₀ = (p, metricExp hG hR p ξ) := rfl
  -- near `Ψ z₀`, the local inverse lands in the joint domain and inverts `Ψ`
  have hPD := isOpen_metricPolarDomainJ hG hR hU.isOpen
  have hz₀ : z₀ ∈ {z : Ed d × Ed d | z.1 ∈ U ∧ z.2 ∈ metricPolarDomain hG hR z.1 U} := ⟨hp, hξ⟩
  have hLcont : ContinuousAt Li (Ψ z₀) := hLc.continuousAt
  have hev1 : ∀ᶠ w in 𝓝 (Ψ z₀),
      Li w ∈ {z : Ed d × Ed d | z.1 ∈ U ∧ z.2 ∈ metricPolarDomain hG hR z.1 U} :=
    hLcont.preimage_mem_nhds (by rw [hLv]; exact hPD.mem_nhds hz₀)
  have hev2 : ∀ᶠ w in 𝓝 (Ψ z₀), Ψ (Li w) = w := hs.eventually_right_inverse
  have hNc : ContDiffAt ℝ n (fun z : Ed d × Ed d => metricNorm G z.1 z.2) (Li (Ψ z₀)) := by
    rw [hLv]; exact contDiffAt_metricNorm_joint hG (z := z₀) hv n
  have hcomp : ContDiffAt ℝ n ((fun z : Ed d × Ed d => metricNorm G z.1 z.2) ∘ Li) (Ψ z₀) :=
    hNc.comp _ hLc
  rw [← hΨz]
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hev1, hev2] with w hw1 hw2
  have hfst : (Li w).1 = w.1 := by have := congrArg Prod.fst hw2; exact this
  have hsnd : metricExp hG hR (Li w).1 (Li w).2 = w.2 := by
    have := congrArg Prod.snd hw2; exact this
  rw [hfst] at hw1 hsnd
  have hbij := hU.bijOn w.1 hw1.1
  have hinv : invFunOn (metricExp hG hR w.1) (metricPolarDomain hG hR w.1 U) w.2 = (Li w).2 := by
    rw [← hsnd]; exact hbij.injOn.leftInvOn_invFunOn hw1.2
  simp only [comp_apply, metricPolarCalib, hinv, hfst]

/-- **The polar radius is jointly `Cⁿ` off the diagonal** of a simple region. -/
theorem contDiffOn_metricPolarCalib_joint {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    (n : ℕ) (hn : n ≠ 0) :
    ContDiffOn ℝ n (fun w : Ed d × Ed d => metricPolarCalib hG hR U w.1 w.2)
      {w : Ed d × Ed d | w.1 ∈ U ∧ w.2 ∈ U ∧ w.2 ≠ w.1} := by
  rintro ⟨p, y⟩ ⟨hp, hy, hne⟩
  obtain ⟨ξ, hξ, rfl⟩ := (hU.bijOn p hp).surjOn ⟨hy, hne⟩
  exact (contDiffAt_metricPolarCalib_joint hG hR hU hp hξ n hn).contDiffWithinAt

end Joint

/-! ## A second-order Taylor bound, uniform over a compact family -/

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Second-order Taylor bound on a convex set.** If `F` is `C²` on an open `O` and
`‖D²F‖ ≤ M` on a convex `s ⊆ O`, then `|F b - F a - DF(a)(b - a)| ≤ M ‖b - a‖²` for `a, b ∈ s`. -/
lemma abs_taylor2_le {F : E → ℝ} {O : Set E} (hO : IsOpen O) (hF : ContDiffOn ℝ 2 F O)
    {s : Set E} (hs : Convex ℝ s) (hsO : s ⊆ O) {M : ℝ}
    (hM : ∀ z ∈ s, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M) {a b : E} (ha : a ∈ s) (hb : b ∈ s) :
    |F b - F a - fderiv ℝ F a (b - a)| ≤ M * ‖b - a‖ ^ 2 := by
  have hF1 : ContDiffOn ℝ 1 (fun y => fderiv ℝ F y) O := hF.fderiv_of_isOpen hO (by norm_num)
  have hdF : ∀ z ∈ O, DifferentiableAt ℝ F z := fun z hz =>
    ((hF z hz).contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
  have hddF : ∀ z ∈ O, DifferentiableAt ℝ (fderiv ℝ F) z := fun z hz =>
    ((hF1 z hz).contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
  -- `DF` is `M`-Lipschitz on `s`
  have hlip : ∀ z ∈ s, ‖fderiv ℝ F z - fderiv ℝ F a‖ ≤ M * ‖z - a‖ := fun z hz =>
    hs.norm_image_sub_le_of_norm_fderiv_le (fun w hw => hddF w (hsO hw)) hM ha hz
  have hseg : segment ℝ a b ⊆ s := hs.segment_subset ha hb
  have hM0 : ∀ z ∈ segment ℝ a b, ‖fderiv ℝ F z - fderiv ℝ F a‖ ≤ M * ‖b - a‖ := by
    intro z hz
    refine (hlip z (hseg hz)).trans ?_
    have hM' : 0 ≤ M := (norm_nonneg (fderiv ℝ (fderiv ℝ F) a)).trans (hM a ha)
    have : ‖z - a‖ ≤ ‖b - a‖ := by
      obtain ⟨t, ht0, ht1, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = a + t • (b - a) := by
        rcases hz with ⟨u, t, hu, ht, hut, rfl⟩
        refine ⟨t, ht, by linarith, ?_⟩
        rw [show u = 1 - t by linarith]; simp only [sub_smul, one_smul, smul_sub]; abel
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      nlinarith [norm_nonneg (b - a)]
    exact mul_le_mul_of_nonneg_left this hM'
  have key := (convex_segment a b).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := F) (f' := fun z => fderiv ℝ F z) (φ := fderiv ℝ F a)
    (fun z hz => (hdF z (hsO (hseg hz))).hasFDerivAt.hasFDerivWithinAt) hM0
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  rw [Real.norm_eq_abs] at key
  calc _ ≤ M * ‖b - a‖ * ‖b - a‖ := key
    _ = M * ‖b - a‖ ^ 2 := by ring

end Taylor

section Uniform

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- The great-circle variation `(y, x, v, h) ↦ r_y(cos h x + sin h v)`. -/
def polarCircle (U : Set (Ed d)) (q : (Ed d × Ed d × Ed d) × ℝ) : ℝ :=
  metricPolarCalib hG hR U q.1.1 (sphereCurve q.1.2.1 q.1.2.2 q.2)

lemma contDiff_sphereCurveJ :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : (Ed d × Ed d × Ed d) × ℝ =>
      (q.1.1, sphereCurve q.1.2.1 q.1.2.2 q.2)) := by
  refine (contDiff_fst.comp contDiff_fst).prodMk ?_
  unfold sphereCurve
  exact ((Real.contDiff_cos.comp contDiff_snd).smul
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).add
    ((Real.contDiff_sin.comp contDiff_snd).smul
      (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))

/-- The off-diagonal region of a simple `U` is open. -/
lemma isOpen_offDiag_simple {U : Set (Ed d)} (hUo : IsOpen U) :
    IsOpen {w : Ed d × Ed d | w.1 ∈ U ∧ w.2 ∈ U ∧ w.2 ≠ w.1} :=
  (hUo.preimage continuous_fst).inter ((hUo.preimage continuous_snd).inter
    (isOpen_ne_fun continuous_snd continuous_fst))

/-- **Uniform second-order Taylor bound for the polar radius along great circles.** Let `g` be
simple on `U` and `K` a compact set of pairs `(y, x)` with `y, x ∈ U`, `x ≠ y`. There are
`A ≥ 0`, `h₀ > 0` such that for `(y, x) ∈ K`, `‖v‖ ≤ ‖x‖`, `|h| ≤ h₀`:
`|r_y(cos h x + sin h v) - r_y(x) - h D r_y(x) v| ≤ A h²`. -/
theorem exists_taylor2_sphereCurve {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {K : Set (Ed d × Ed d)} (hK : IsCompact K)
    (hKU : ∀ w ∈ K, w.1 ∈ U ∧ w.2 ∈ U ∧ w.2 ≠ w.1) :
    ∃ A h₀ : ℝ, 0 ≤ A ∧ 0 < h₀ ∧ ∀ w ∈ K, ∀ v : Ed d, ‖v‖ ≤ ‖w.2‖ → ∀ h : ℝ, |h| ≤ h₀ →
      (sphereCurve w.2 v h ∈ U ∧ sphereCurve w.2 v h ≠ w.1) ∧
      |metricPolarCalib hG hR U w.1 (sphereCurve w.2 v h) - metricPolarCalib hG hR U w.1 w.2 -
        h * fderiv ℝ (metricPolarCalib hG hR U w.1) w.2 v| ≤ A * h ^ 2 := by
  set Ω2 := {w : Ed d × Ed d | w.1 ∈ U ∧ w.2 ∈ U ∧ w.2 ≠ w.1}
  set ι := fun q : (Ed d × Ed d × Ed d) × ℝ => (q.1.1, sphereCurve q.1.2.1 q.1.2.2 q.2)
  set P := fun w : Ed d × Ed d => metricPolarCalib hG hR U w.1 w.2
  set O := ι ⁻¹' Ω2
  have hΩ2 : IsOpen Ω2 := isOpen_offDiag_simple hU.isOpen
  have hO : IsOpen O := hΩ2.preimage contDiff_sphereCurveJ.continuous
  have hP : ContDiffOn ℝ 2 P Ω2 := contDiffOn_metricPolarCalib_joint hG hR hU 2 (by norm_num)
  have hΦ : ContDiffOn ℝ 2 (P ∘ ι) O :=
    hP.comp (contDiff_sphereCurveJ.of_le (m := ((2 : ℕ) : WithTop ℕ∞))
      (WithTop.coe_le_coe.2 le_top)).contDiffOn
      (fun q hq => hq)
  -- the compact family at `h = 0`
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  set T := (fun z : (Ed d × Ed d) × Ed d =>
    (((z.1.1, z.1.2, z.2) : Ed d × Ed d × Ed d), (0 : ℝ)))
    '' (K ×ˢ closedBall (0 : Ed d) B)
  have hTc : IsCompact T := (hK.prod (isCompact_closedBall _ _)).image (by fun_prop)
  have hTO : T ⊆ O := by
    rintro _ ⟨⟨⟨y, x⟩, v⟩, ⟨hw, -⟩, rfl⟩
    change ι _ ∈ Ω2
    simp only [ι, sphereCurve_zero]
    exact hKU _ hw
  obtain ⟨δ, hδ, hδO⟩ := hTc.exists_cthickening_subset_open hO hTO
  set K2 := cthickening δ T
  have hK2c : IsCompact K2 := hTc.cthickening
  -- a bound on the second derivative over `K2`
  have hcont : ContinuousOn (fun q => fderiv ℝ (fderiv ℝ (P ∘ ι)) q) O :=
    ((hΦ.fderiv_of_isOpen hO (m := 1) (by norm_num)).fderiv_of_isOpen hO
      (m := 0) (by norm_num)).continuousOn
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn
    (E := (Ed d × Ed d × Ed d) × ℝ →L[ℝ] (Ed d × Ed d × Ed d) × ℝ →L[ℝ] ℝ) hK2c (hcont.mono hδO)
  refine ⟨max M 0, δ, le_max_right _ _, hδ, fun w hw v hv h hh => ?_⟩
  set a : (Ed d × Ed d × Ed d) × ℝ := ((w.1, w.2, v), 0) with ha_def
  set e : (Ed d × Ed d × Ed d) × ℝ := ((0, 0, 0), 1) with he_def
  set b := a + h • e with hb_def
  have hvB : v ∈ closedBall (0 : Ed d) B := by
    rw [mem_closedBall_zero_iff]; exact hv.trans ((norm_snd_le w).trans (hB w hw))
  have haT : a ∈ T := ⟨(w, v), ⟨hw, hvB⟩, rfl⟩
  have hba : b - a = h • e := by rw [hb_def]; abel
  have he1 : ‖e‖ = 1 := by simp [e]
  have hnorm : ‖b - a‖ = |h| := by rw [hba, norm_smul, Real.norm_eq_abs, he1, mul_one]
  have hsegK : segment ℝ a b ⊆ K2 :=
    ((convex_closedBall a δ).segment_subset (mem_closedBall_self hδ.le)
      (by rw [mem_closedBall, dist_eq_norm, hnorm]; exact hh)).trans
      (closedBall_subset_cthickening haT δ)
  have key := abs_taylor2_le hO hΦ (convex_segment a b) (hsegK.trans hδO) (M := max M 0)
    (fun z hz => (hM z (hsegK hz)).trans (le_max_left _ _)) (left_mem_segment ℝ a b)
    (right_mem_segment ℝ a b)
  rw [hnorm, sq_abs] at key
  have hbv : b = ((w.1, w.2, v), h) := by
    rw [hb_def, ha_def, he_def]; ext <;> simp
  have hΦb : (P ∘ ι) b = metricPolarCalib hG hR U w.1 (sphereCurve w.2 v h) := by
    rw [hbv]; rfl
  have hΦa : (P ∘ ι) a = metricPolarCalib hG hR U w.1 w.2 := by
    simp only [comp_apply, P, ι, a, sphereCurve_zero]
  -- the first-order term
  obtain ⟨hy, hx, hne⟩ := hKU w hw
  obtain ⟨ξ, hξ, hξx⟩ := (hU.bijOn w.1 hy).surjOn ⟨hx, hne⟩
  have hPy : DifferentiableAt ℝ (metricPolarCalib hG hR U w.1) w.2 := by
    have := (metricPolarCalib_hasFDeriv hG hR hU hy hξ).1
    rw [hξx] at this
    exact this.differentiableAt one_ne_zero
  have haO : a ∈ O := hδO (self_subset_cthickening T haT)
  have hΦd : DifferentiableAt ℝ (P ∘ ι) a :=
    ((hΦ a haO).contDiffAt (hO.mem_nhds haO)).differentiableAt (by norm_num)
  have hline : HasDerivAt (fun t : ℝ => a + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add a
  have h1 : HasDerivAt ((P ∘ ι) ∘ fun t : ℝ => a + t • e) (fderiv ℝ (P ∘ ι) a e) 0 := by
    have := hΦd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    simpa using this
  have h2 : HasDerivAt (fun t => metricPolarCalib hG hR U w.1 (sphereCurve w.2 v t))
      (fderiv ℝ (metricPolarCalib hG hR U w.1) w.2 v) 0 :=
    hPy.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_sphereCurve w.2 v)
      (sphereCurve_zero w.2 v).symm
  have hfun : ((P ∘ ι) ∘ fun t : ℝ => a + t • e) =
      fun t => metricPolarCalib hG hR U w.1 (sphereCurve w.2 v t) := by
    funext t
    have : a + t • e = ((w.1, w.2, v), t) := by rw [ha_def, he_def]; ext <;> simp
    rw [comp_apply, this]; rfl
  rw [hfun] at h1
  have hD : fderiv ℝ (P ∘ ι) a (b - a) = h * fderiv ℝ (metricPolarCalib hG hR U w.1) w.2 v := by
    rw [hba, map_smul, smul_eq_mul, h1.unique h2]
  rw [hΦb, hΦa, hD] at key
  have hbO : b ∈ O := hδO (hsegK (right_mem_segment ℝ a b))
  have hbΩ : ι b ∈ Ω2 := hbO
  rw [hbv] at hbΩ
  exact ⟨⟨hbΩ.2.1, hbΩ.2.2⟩, key⟩

/-- **Second-order Taylor bound for `d_g(·, y)` along great circles of a sphere**, uniform over
a compact set `K` of pairs `(y, x)` on the sphere `‖·‖ = ρ` with `x ≠ y`, in end-covector form:
`|d(z_h, y) - d(x, y) - h ⟨ξ_end, w⟩| ≤ A h²`, `z_h = cos h x + sin h w`, `w ⟂ x`, `‖w‖ = ρ`,
`x = exp_y ζ`. The lower half is the `hlow` input of
`LensStabilityPure3D.abs_sub_le_of_upper_lower` for the background metric. -/
theorem exists_riemDist_taylor2_sphere {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {ρ : ℝ} (hBU : closedBall (0 : Ed d) ρ ⊆ U) (hconv : IsMetricBallConvex hG hR ρ)
    {g : AnisoMatR d} (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    {K : Set (Ed d × Ed d)} (hK : IsCompact K)
    (hKs : ∀ w ∈ K, ‖w.1‖ = ρ ∧ ‖w.2‖ = ρ ∧ w.2 ≠ w.1) :
    ∃ A h₀ : ℝ, 0 ≤ A ∧ 0 < h₀ ∧ ∀ w ∈ K, ∀ ζ ∈ metricPolarDomain hG hR w.1 U,
      metricExp hG hR w.1 ζ = w.2 → ∀ v : Ed d, ⟪w.2, v⟫ = 0 → ‖v‖ = ρ → ∀ h : ℝ, |h| ≤ h₀ →
      |riemDist (closedBall (0 : Ed d) ρ) g (sphereCurve w.2 v h) w.1 -
        riemDist (closedBall (0 : Ed d) ρ) g w.2 w.1 -
        h * ⟪metricEndCovector hG hR w.1 ζ, v⟫| ≤ A * h ^ 2 := by
  have hmem : ∀ z : Ed d, ‖z‖ = ρ → z ∈ closedBall (0 : Ed d) ρ := fun z hz => by
    rw [mem_closedBall_zero_iff, hz]
  have hKU : ∀ w ∈ K, w.1 ∈ U ∧ w.2 ∈ U ∧ w.2 ≠ w.1 := fun w hw => by
    obtain ⟨h1, h2, h3⟩ := hKs w hw
    exact ⟨hBU (hmem _ h1), hBU (hmem _ h2), h3⟩
  obtain ⟨A, h₀, hA, hh₀, H⟩ := exists_taylor2_sphereCurve hG hR hU hK hKU
  refine ⟨A, h₀, hA, hh₀, fun w hw ζ hζ hζx v hxv hv h hh => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hKs w hw
  obtain ⟨⟨-, hne⟩, key⟩ := H w hw v (by rw [hv, h2]) h hh
  have hzn : ‖sphereCurve w.2 v h‖ = ρ := by
    rw [norm_sphereCurve hxv (by rw [hv, h2]), h2]
  rw [riemDist_eq_metricPolarCalib_ball hG hR hU hBU hconv hg (hmem _ hzn) (hmem _ h1) hne,
    riemDist_eq_metricPolarCalib_ball hG hR hU hBU hconv hg (hmem _ h2) (hmem _ h1) h3]
  have hD := (metricPolarCalib_hasFDeriv hG hR hU (hBU (hmem _ h1)) hζ).2 v
  rw [hζx] at hD
  rw [← hD]
  exact key

end Uniform

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

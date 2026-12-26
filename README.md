# Local 3D Boundary Rigidity Hölder Stability Near Hyperbolic (`K = -1`) and Non-Constant-Curvature (`e^{2a x₀} δ`) Metrics (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of **local 3D boundary rigidity Hölder stability** (special cases, in weaker form, of Stefanov–Uhlmann, *JAMS* 2005, Theorem 5):

1. **`local_boundary_stability_hyperbolic_ball_3d`** & **`_nonvacuous_3d`**: Near the 3D hyperbolic ball metric `e^{2 hypMu} δ` (`K = -1`), `η`-close boundary distances on `∂B(0, ρ)` (`η ≤ 1`, `0 < r < ρ ≤ 1/4`) imply `|Φ^* g - g₀|_{C⁰} ≤ C η^{1/80}`, plus a conformal bump witness with strictly different boundary distances (`0 < η ≤ η₀`).
2. **`local_boundary_stability_tilt_ball_3d`** & **`_nonvacuous_3d`**: Same `C η^{1/80}` entrywise `C⁰` Hölder stability + positive-defect conformal bump witness near the **non-constant-curvature** tilted background `g₀ = e^{2a x₀} δ` (`0 ≤ a ≤ 1/18`).
3. **`tilt_not_constant_curvature_3d`**: Proves `e^{2a x₀} δ` does not have constant sectional curvature for any `a ≠ 0`.

> **Scope notes (vs. Stefanov–Uhlmann, *JAMS* 2005, Theorem 5):** (1) One-sided stability comparing `g` against the fixed concrete background `g₀` (`e^{2 hypMu} δ` or `e^{2a x₀} δ`), with perturbations compactly supported inside the strictly smaller interior ball `closedBall 0 r` (`0 < r < ρ ≤ 1/4`); (2) requires `C¹⁸` closeness of the inverse cometric `G - G₀` and establishes an entrywise **`C⁰`** bound `|(Φ^* g - g₀)_{ij}(x)| ≤ C η^{1/80}` (whereas Stefanov–Uhlmann prove `C²` stability with exponent `< 1`); (3) the smooth diffeomorphism `Φ` equals the identity outside the slightly larger ball `ball 0 (ρ + 8((3/8 - ρ)/12))`, so **`Φ` need not fix the boundary sphere `∂B(0, ρ)` pointwise** (whereas Stefanov–Uhlmann's gauge fixes `∂M`).

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```

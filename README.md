# Local 3D Boundary Rigidity Hölder Stability Near Hyperbolic (`K = -1`) and Non-Constant-Curvature (`e^{2a x₀} δ`) Metrics (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of **local 3D boundary rigidity Hölder stability** (special cases of Stefanov–Uhlmann, *JAMS* 2005, Theorem 5):

1. **`local_boundary_stability_hyperbolic_ball_3d`** & **`_nonvacuous_3d`**: Near the 3D hyperbolic ball metric `e^{2 hypMu} δ` (`K = -1`), `η`-close boundary distances on `∂B(0, ρ)` (`η ≤ 1`, `ρ ≤ 1/4`) imply `|Φ^* g - g₀|_{C⁰} ≤ C η^{1/80}`, plus a conformal bump witness with strictly different boundary distances (`0 < η ≤ η₀`).
2. **`local_boundary_stability_tilt_ball_3d`** & **`_nonvacuous_3d`**: Same `C η^{1/80}` Hölder stability + positive-defect conformal bump witness near the **non-constant-curvature** tilted background `g₀ = e^{2a x₀} δ` (`0 ≤ a ≤ 1/18`).
3. **`tilt_not_constant_curvature_3d`**: Proves `e^{2a x₀} δ` does not have constant sectional curvature for any `a ≠ 0`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```

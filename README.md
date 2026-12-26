# 3D Unbounded Real Magnetic Calderón Problem: Logarithmic Stability in Haberman's `W^{s,3}` Class (Lean 4.36.0)

Standalone, axiom-clean, 296-module Lean 4.36.0 + Mathlib formalization establishing **unconditional logarithmic stability (Theorem A)** for the 3D magnetic Schrödinger Calderón inverse boundary value problem
```text
L_{A,q} u = -(∇ + i A)² u + q u = 0   in B = ball(0, 1) ⊂ ℝ³,
```
for **unbounded real magnetic potentials** `A ∈ W^{s,3}(ℝ³; ℝ³)` (`1/3 < s < 1`, small Slobodeckij norm `≤ ε₀(s)`) and **distributional electric potentials** `q = g₀ + ∑ⱼ ∂ⱼ gⱼ ∈ W^{-1+t,3}(ℝ³; ℂ)` (`0 < t < 1`, density norm `≤ M`):

1. **`unbounded_magnetic_calderon_log_stability_3d` (Theorem A):** For every `1/3 < s < 1`, there exists `ε₀ = ε₀(s) > 0` such that for every `0 < t < 1` and `1 ≤ M`, there exist `C, δ₀, θ₁, θ₂ > 0` (`δ₀ < 1`, depending only on `s, t, M`) such that weak DtN pairing proximity `MagDataErrLe ... δ` (`0 < δ ≤ δ₀`) implies simultaneous logarithmic stability:
   - `‖curl(A₁ - A₂)‖_{Ḣ⁻¹(ℝ³)} ≤ C (log(1/δ))^{-θ₁}`
   - `‖q₁ - q₂‖_{H⁻¹(ℝ³)} ≤ C (log(1/δ))^{-θ₂}`
2. **`unbounded_magnetic_calderon_nonvacuous_witness_3d`:** Strong non-vacuity witness — for all `ε₀, M > 0`, `s, t ∈ (0, 1)`, and `δ > 0`, produces potentials in `HabMagClass ε₀ s t M` with data error `≤ δ` whose curls differ (`curlHm1Sq ≠ 0`) and whose electric potentials differ (`qHm1Sq ≠ 0`).
3. **`unbounded_magnetic_step_zero_alessandrini_3d`:** Step 0 unbounded `L³` Alessandrini integral identity with weak data error (zero `L^∞` bound, zero smallness).

> **Scope notes:** `A` is real-valued with small `W^{s,3}` Slobodeckij norm (`1/3 < s < 1`) supported in `closedBall 0 (1/2)`; `q = g₀ + ∑ⱼ ∂ⱼ gⱼ` has `W^{t,3}` densities supported in `closedBall 0 (3/4)` with distributional support in `closedBall 0 (1/2)`; `0` is not a Dirichlet eigenvalue on `B`; data proximity is stated in the weak `H¹(B)` pairing sense; `C, δ₀, θ₁, θ₂` are existential. Zero `sorry`, zero `native_decide`, strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```

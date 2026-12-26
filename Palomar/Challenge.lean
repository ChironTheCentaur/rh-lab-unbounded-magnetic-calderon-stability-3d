/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ENNReal FourierTransform

namespace UnboundedMagneticCalderon3DChallenge

/-- Euclidean `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)
/-- The unit ball domain `B = ball 0 1`, as a restricted Lebesgue measure. -/
abbrev μB : Measure R3 := volume.restrict (ball (0 : R3) 1)
/-- Classical partial derivative `∂ⱼ φ` along the `j`-th standard basis vector. -/
def pd (j : Fin 3) (φ : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))
/-- Smooth test functions compactly supported inside `ball 0 R'`. -/
def IsTestIn (R' : ℝ) (φ : R3 → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ ball (0 : R3) R'
/-- Smooth compactly supported test functions on `ℝ³`. -/
def IsTest (φ : R3 → ℂ) : Prop := ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ
/-- `u ∈ H¹(ball 0 R')` with `L²` weak gradient `G`. -/
def HasWeakGradIn (R' : ℝ) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) : Prop :=
  MemLp u 2 (volume.restrict (ball (0 : R3) R')) ∧
  (∀ j, MemLp (G j) 2 (volume.restrict (ball (0 : R3) R'))) ∧
  ∀ φ, IsTestIn R' φ → ∀ j, ∫ x, u x * pd j φ x = -∫ x, G j x * φ x
/-- Distributional electric potential `⟨q, φ⟩ = ∫ g₀ φ - ∑ⱼ ∫ gⱼ ∂ⱼ φ` (`q = g₀ + ∑ⱼ ∂ⱼ gⱼ`). -/
def qDist (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (φ : R3 → ℂ) : ℂ :=
  (∫ x, g0 x * φ x) - ∑ j, ∫ x, g j x * pd j φ x
/-- Sobolev–Slobodeckij norm of `W^{s,3}(ℝ³)` (equivalent to Besov `B^s_{3,3}` for `0 < s < 1`). -/
def slobNorm (s : ℝ) (f : R3 → ℂ) : ℝ≥0∞ :=
  eLpNorm f 3 volume +
    (∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * s)) ^ (1 / 3 : ℝ)
/-- `u ∈ H¹(B) ∩ L⁶(B)` with weak gradient `G`. -/
def IsH1B (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) : Prop := HasWeakGradIn 1 u G ∧ MemLp u 6 μB
/-- `w ∈ H¹₀(B)`: `w ∈ H¹(ℝ³) ∩ L⁶(ℝ³)` vanishing a.e. off `B = ball 0 1`. -/
def IsH10B (w : R3 → ℂ) (G : Fin 3 → R3 → ℂ) : Prop :=
  MemLp w 2 volume ∧ MemLp w 6 volume ∧ (∀ j, MemLp (G j) 2 volume) ∧
    (∀ φ, IsTest φ → ∀ j, ∫ x, w x * pd j φ x = -∫ x, G j x * φ x) ∧
    ∀ᵐ x ∂volume, x ∉ ball (0 : R3) 1 → w x = 0
/-- Integrand of the magnetic Schrödinger bilinear form `Q_{A,q}(u, w)`. -/
def magIntegrand (A : Fin 3 → R3 → ℝ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ)
    (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (w : R3 → ℂ) (Gw : Fin 3 → R3 → ℂ) (x : R3) : ℂ :=
  (∑ j, (G j x + Complex.I * (A j x : ℂ) * u x) * (Gw j x - Complex.I * (A j x : ℂ) * w x)) +
    g0 x * u x * w x - ∑ j, g j x * (G j x * w x + u x * Gw j x)
/-- Magnetic Schrödinger sesquilinear/bilinear form `Q_{A,q}(u, w) = ∫_B magIntegrand`. -/
def magForm (A : Fin 3 → R3 → ℝ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ)
    (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (w : R3 → ℂ) (Gw : Fin 3 → R3 → ℂ) : ℂ :=
  ∫ x, magIntegrand A g0 g u G w Gw x ∂μB
/-- Weak `H¹(B)` solution of `L_{A,q} u = -(∇ + iA)² u + q u = 0` tested against `H¹₀(B)`. -/
def IsMagSolB (A : Fin 3 → R3 → ℝ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ)
    (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) : Prop :=
  IsH1B u G ∧ ∀ w Gw, IsH10B w Gw → magForm A g0 g u G w Gw = 0
/-- `H¹(B)` norm `‖u‖_{H¹(B)} = (‖u‖²_{L²(B)} + ∑ⱼ ‖Gⱼ‖²_{L²(B)})^{1/2}`. -/
def h1NormB (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) : ℝ :=
  Real.sqrt ((eLpNorm u 2 μB).toReal ^ 2 + ∑ j, (eLpNorm (G j) 2 μB).toReal ^ 2)
/-- Matching boundary traces on `∂B`: `u₁ - v₂ ∈ H¹₀(B)` with weak gradient `G₁ - G₂`. -/
def SameTraceB (u₁ : R3 → ℂ) (G₁ : Fin 3 → R3 → ℂ) (v₂ : R3 → ℂ) (G₂ : Fin 3 → R3 → ℂ) : Prop :=
  ∃ w Gw, IsH10B w Gw ∧ (∀ᵐ x ∂μB, w x = u₁ x - v₂ x) ∧ ∀ j, ∀ᵐ x ∂μB, Gw j x = G₁ j x - G₂ j x
/-- Weak DtN pairing proximity `|⟨(Λ₁ - Λ₂)(u₁|∂B), w|∂B⟩| ≤ δ ‖u₁‖_{H¹(B)} ‖w‖_{H¹(B)}`. -/
def MagDataErrLe (A₁ : Fin 3 → R3 → ℝ) (g0₁ : R3 → ℂ) (g₁ : Fin 3 → R3 → ℂ)
    (A₂ : Fin 3 → R3 → ℝ) (g0₂ : R3 → ℂ) (g₂ : Fin 3 → R3 → ℂ) (δ : ℝ) : Prop :=
  ∀ u₁ G₁, IsMagSolB A₁ g0₁ g₁ u₁ G₁ → ∃ v₂ G₂, IsMagSolB A₂ g0₂ g₂ v₂ G₂ ∧ SameTraceB u₁ G₁ v₂ G₂ ∧
    ∀ w Gw, IsH1B w Gw →
      ‖magForm A₁ g0₁ g₁ u₁ G₁ w Gw - magForm A₂ g0₂ g₂ v₂ G₂ w Gw‖ ≤ δ * h1NormB u₁ G₁ * h1NormB w Gw
/-- Haberman's unbounded real magnetic class `𝒜(ε₀, s, t, M)`: `A ∈ W^{s,3}` real with `‖A‖_{W^{s,3}} ≤ ε₀`,
`q = g₀ + ∑ⱼ ∂ⱼ gⱼ ∈ W^{-1+t,3}` with `∑ ‖gᵢ‖_{W^{t,3}} ≤ M`, compactly supported in `B(0, 1/2)`,
and `0` not a Dirichlet eigenvalue on `B`. -/
def HabMagClass (ε₀ s t M : ℝ) (A : Fin 3 → R3 → ℝ) (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : Prop :=
  (∀ j, MemLp (A j) 3 volume) ∧
  (∀ j, ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (1 / 2) → A j x = 0) ∧
  ∑ j, slobNorm s (fun x => (A j x : ℂ)) ≤ ENNReal.ofReal ε₀ ∧
  MemLp g0 3 volume ∧ (∀ j, MemLp (g j) 3 volume) ∧
  (∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (3 / 4) → g0 x = 0) ∧
  (∀ j, ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (3 / 4) → g j x = 0) ∧
  slobNorm t g0 + ∑ j, slobNorm t (g j) ≤ ENNReal.ofReal M ∧
  (∀ φ, IsTest φ → Disjoint (tsupport φ) (closedBall (0 : R3) (1 / 2)) → qDist g0 g φ = 0) ∧
  ∀ u Gu, IsH10B u Gu → IsMagSolB A g0 g u Gu → u =ᵐ[volume] 0
/-- Homogeneous `Ḣ⁻¹(ℝ³)` squared norm of `curl H`: `∫ |k × Ĥ(k)|² / |k|² dk` (`= ‖H_sol‖²_{L²}`). -/
def curlHm1Sq (H : Fin 3 → R3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ k, (‖(k 1 : ℂ) * 𝓕 (fun x => (H 2 x : ℂ)) k - (k 2 : ℂ) * 𝓕 (fun x => (H 1 x : ℂ)) k‖ₑ ^ 2 +
      ‖(k 2 : ℂ) * 𝓕 (fun x => (H 0 x : ℂ)) k - (k 0 : ℂ) * 𝓕 (fun x => (H 2 x : ℂ)) k‖ₑ ^ 2 +
      ‖(k 0 : ℂ) * 𝓕 (fun x => (H 1 x : ℂ)) k - (k 1 : ℂ) * 𝓕 (fun x => (H 0 x : ℂ)) k‖ₑ ^ 2) /
    ‖k‖ₑ ^ 2
/-- `H⁻¹(ℝ³)` squared norm of `q = g₀ + ∑ⱼ ∂ⱼ gⱼ`: `∫ |ĝ₀(k) + ∑ⱼ 2πi kⱼ ĝⱼ(k)|² / (1 + 4π²|k|²) dk`. -/
def qHm1Sq (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : ℝ≥0∞ :=
  ∫⁻ k, ‖𝓕 g0 k + ∑ j, 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * 𝓕 (g j) k‖ₑ ^ 2 /
    ENNReal.ofReal (1 + 4 * Real.pi ^ 2 * ‖k‖ ^ 2)
/-- Step 0 Alessandrini integrand for two magnetic–electric potentials `(A₁, q₁)` and `(A₂, q₂)`. -/
def stepZeroIntegrand (A₁ : Fin 3 → R3 → ℝ) (g0₁ : R3 → ℂ) (g₁ : Fin 3 → R3 → ℂ)
    (A₂ : Fin 3 → R3 → ℝ) (g0₂ : R3 → ℂ) (g₂ : Fin 3 → R3 → ℂ)
    (u₁ : R3 → ℂ) (G₁ : Fin 3 → R3 → ℂ) (u₂ : R3 → ℂ) (G₂ : Fin 3 → R3 → ℂ) (x : R3) : ℂ :=
  (∑ j, Complex.I * ((A₁ j x : ℂ) - A₂ j x) * (u₁ x * G₂ j x - u₂ x * G₁ j x)) +
    (∑ j, ((A₁ j x : ℂ) ^ 2 - (A₂ j x : ℂ) ^ 2) * u₁ x * u₂ x) +
    (g0₁ x - g0₂ x) * u₁ x * u₂ x -
    ∑ j, (g₁ j x - g₂ j x) * (G₁ j x * u₂ x + u₁ x * G₂ j x)

/-- **Theorem 1 (Theorem A — Unbounded Real Magnetic Calderón Logarithmic Stability in 3D):**
For every `1/3 < s < 1`, there exists `ε₀ = ε₀(s) > 0` such that for every `0 < t < 1` and `1 ≤ M`,
there exist `C, δ₀, θ₁, θ₂ > 0` (`δ₀ < 1`, depending only on `s, t, M`) such that for all pairs of
unbounded real magnetic–electric potentials `(A₁, q₁), (A₂, q₂) ∈ 𝒜(ε₀, s, t, M)` and every
`0 < δ ≤ δ₀`, weak DtN data proximity `MagDataErrLe A₁ g0₁ g₁ A₂ g0₂ g₂ δ` implies simultaneous
logarithmic stability of both the gauge-invariant magnetic field `curl(A₁ - A₂)` in `Ḣ⁻¹(ℝ³)` and
the distributional electric potential `q₁ - q₂` in `H⁻¹(ℝ³)`:
`‖curl(A₁ - A₂)‖_{Ḣ⁻¹} ≤ C (log(1/δ))^{-θ₁}` and `‖q₁ - q₂‖_{H⁻¹} ≤ C (log(1/δ))^{-θ₂}`. -/
theorem unbounded_magnetic_calderon_log_stability_3d
    {s : ℝ} (hs0 : 1 / 3 < s) (hs1 : s < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ t M : ℝ, 0 < t → t < 1 → 1 ≤ M → ∃ C δ₀ θ₁ θ₂ : ℝ,
      0 < C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧ 0 < θ₁ ∧ 0 < θ₂ ∧
      ∀ (A₁ : Fin 3 → R3 → ℝ) (g0₁ : R3 → ℂ) (g₁ : Fin 3 → R3 → ℂ)
        (A₂ : Fin 3 → R3 → ℝ) (g0₂ : R3 → ℂ) (g₂ : Fin 3 → R3 → ℂ),
        HabMagClass ε₀ s t M A₁ g0₁ g₁ → HabMagClass ε₀ s t M A₂ g0₂ g₂ →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → MagDataErrLe A₁ g0₁ g₁ A₂ g0₂ g₂ δ →
          curlHm1Sq (fun j x => A₁ j x - A₂ j x) ^ (1 / 2 : ℝ) ≤
              ENNReal.ofReal (C * Real.log (1 / δ) ^ (-θ₁)) ∧
            qHm1Sq (fun x => g0₁ x - g0₂ x) (fun j x => g₁ j x - g₂ j x) ^ (1 / 2 : ℝ) ≤
              ENNReal.ofReal (C * Real.log (1 / δ) ^ (-θ₂)) := by
  sorry

/-- **Theorem 2 (Strong Non-Vacuity Witness — Distinct Magnetic Curls & Electric Potentials):**
For all `ε₀, M > 0`, `s, t ∈ (0, 1)`, and `δ > 0`, there exist two potentials in Haberman's class
`HabMagClass ε₀ s t M` satisfying `MagDataErrLe ... δ` whose gauge-invariant curls differ
(`curlHm1Sq ≠ 0`) and whose electric potentials differ (`qHm1Sq ≠ 0`). -/
theorem unbounded_magnetic_calderon_nonvacuous_witness_3d
    {ε₀ s t M δ : ℝ} (hε : 0 < ε₀) (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ (A₁ : Fin 3 → R3 → ℝ) (g0₁ : R3 → ℂ) (g₁ : Fin 3 → R3 → ℂ)
      (A₂ : Fin 3 → R3 → ℝ) (g0₂ : R3 → ℂ) (g₂ : Fin 3 → R3 → ℂ),
      HabMagClass ε₀ s t M A₁ g0₁ g₁ ∧ HabMagClass ε₀ s t M A₂ g0₂ g₂ ∧
      MagDataErrLe A₁ g0₁ g₁ A₂ g0₂ g₂ δ ∧
      curlHm1Sq (fun j x => A₁ j x - A₂ j x) ≠ 0 ∧
      qHm1Sq (fun x => g0₁ x - g0₂ x) (fun j x => g₁ j x - g₂ j x) ≠ 0 := by
  sorry

/-- **Theorem 3 (Step 0 Unbounded `L³` Magnetic Alessandrini Identity with Weak Data Error):**
Without any `L^∞` bound or smallness hypothesis, for any real `A₁, A₂ ∈ L³(B)` and distributional
densities `g0ᵢ, gᵢⱼ ∈ L³(B)` with data error `≤ δ`, every weak solution `u₁` of `L_{A₁,q₁} u₁ = 0`
and `u₂` of `L_{-A₂,q₂} u₂ = 0` satisfies
`‖∫_B stepZeroIntegrand‖ ≤ δ ‖u₁‖_{H¹(B)} ‖u₂‖_{H¹(B)}`. -/
theorem unbounded_magnetic_step_zero_alessandrini_3d
    {A₁ : Fin 3 → R3 → ℝ} {g0₁ : R3 → ℂ} {g₁ : Fin 3 → R3 → ℂ}
    {A₂ : Fin 3 → R3 → ℝ} {g0₂ : R3 → ℂ} {g₂ : Fin 3 → R3 → ℂ} {δ : ℝ}
    (hA₁ : ∀ j, MemLp (fun x => (A₁ j x : ℂ)) 3 μB)
    (hA₂ : ∀ j, MemLp (fun x => (A₂ j x : ℂ)) 3 μB)
    (hg0₁ : MemLp g0₁ 3 μB) (hg₁ : ∀ j, MemLp (g₁ j) 3 μB)
    (hg0₂ : MemLp g0₂ 3 μB) (hg₂ : ∀ j, MemLp (g₂ j) 3 μB)
    (hδ : MagDataErrLe A₁ g0₁ g₁ A₂ g0₂ g₂ δ) {u₁ u₂ : R3 → ℂ} {G₁ G₂ : Fin 3 → R3 → ℂ}
    (hu₁ : IsMagSolB A₁ g0₁ g₁ u₁ G₁)
    (hu₂ : IsMagSolB (fun j x => -A₂ j x) g0₂ g₂ u₂ G₂) :
    ‖∫ x, stepZeroIntegrand A₁ g0₁ g₁ A₂ g0₂ g₂ u₁ G₁ u₂ G₂ x ∂μB‖ ≤
      δ * h1NormB u₁ G₁ * h1NormB u₂ G₂ := by
  sorry

end UnboundedMagneticCalderon3DChallenge

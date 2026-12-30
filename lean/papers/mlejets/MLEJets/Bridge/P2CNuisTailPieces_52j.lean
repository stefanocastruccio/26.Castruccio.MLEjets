import MLEJets.Bridge.P2CNuisDerU_52j

/-!
# The directional derivative of `Σₙ(u, Lp + η₀)` as spectral matrices; cylinders; a trace split

* `affF_eq_exp_52j`, `affB_eq_b_52j`: on `Δ₁u₁ ≥ −h`, `f_{u,η} = e^{T(u) − B(u)log(a(η)+|ω|²)}`;
* `integrable_cexpD_52j`: the derivative integrand is Bochner integrable;
* **`affSigDerP_dirMat_52j`**: `dirMat(∂Σₙ)(v,h) = Σ[f_{u,η}Sη(v)] + Δₑvₑe^{Δₑuₑ/σ₀²}I + Σ[−b t/(a(η)+|ω|²)·f_{u,η}]`,
  `t = Da(η)(Lh)` (the `u`-part of `affModelK_hderU_near4H_52j` plus the `η`-part of `affModelK_hderEta_core_52j`);
* `affCyl_subset_near4_52j`: the cylinders around the lattice centres with any nuisance factor lie in
  `P2near(1, L, 4, 2·box)` (as `affCyl_subset_near4`, trivial nuisance);
* `trace_inv_add_sq_le_52j`: `tr(G⁻¹(A+B)G⁻¹(A+B)) ≤ 2tr(G⁻¹AG⁻¹A) + 2tr(G⁻¹BG⁻¹B)` for symmetric `A`, `B`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R52j

open MeasureTheory Filter Topology Set Metric Matrix MLEJets.NlBeta

/-- `tr(G⁻¹(A+B)G⁻¹(A+B)) ≤ 2tr(G⁻¹AG⁻¹A) + 2tr(G⁻¹BG⁻¹B)` for symmetric `A`, `B` and `W G Wᵀ = I`. -/
lemma trace_inv_add_sq_le_52j {k : ℕ} {G W A B : Matrix (Fin k) (Fin k) ℝ} (hW : W * G * Wᵀ = 1)
    (hA : Aᵀ = A) (hB : Bᵀ = B) :
    (G⁻¹ * (A + B) * G⁻¹ * (A + B)).trace ≤ 2 * (G⁻¹ * A * G⁻¹ * A).trace + 2 * (G⁻¹ * B * G⁻¹ * B).trace := by
  have hWsym : ∀ X : Matrix (Fin k) (Fin k) ℝ, Xᵀ = X → (W * X * Wᵀ)ᵀ = W * X * Wᵀ := fun X hX => by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX, Matrix.mul_assoc]
  rw [GaussianLean.trace_whiten₂ hW, GaussianLean.trace_whiten₂ hW, GaussianLean.trace_whiten₂ hW]
  have hsplit : W * (A + B) * Wᵀ = W * A * Wᵀ + W * B * Wᵀ := by rw [Matrix.mul_add, Matrix.add_mul]
  rw [hsplit, ← hs2_of_symm (by rw [Matrix.transpose_add, hWsym _ hA, hWsym _ hB]),
    ← hs2_of_symm (hWsym _ hA), ← hs2_of_symm (hWsym _ hB)]
  exact hs2_add_le _ _

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative integrand is Bochner integrable at a point (`A(w) > 0`, `2B(w) > d`, `|c| ≤ 1`). -/
lemma integrable_cexpD_52j {c : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous c) (hc1 : ∀ ω, |c ω| ≤ 1)
    {T Bt A : V → ℝ} {T' Bt' : V →L[ℝ] ℝ} {A' : V → V →L[ℝ] ℝ} {w : V} (hA : 0 < A w)
    (hB : (d : ℝ) < 2 * Bt w) :
    Integrable (cexpD_52j c T Bt A T' Bt' A' w) := by
  have hblo0 : 0 ≤ Bt w := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hp : ∀ ω : EuclideanSpace ℝ (Fin d), A w + ‖ω‖ ^ 2 ≠ 0 := fun ω => by positivity
  have hY : Continuous fun ω : EuclideanSpace ℝ (Fin d) => A w + ‖ω‖ ^ 2 :=
    continuous_const.add (continuous_norm.pow 2)
  have hlg : Continuous fun ω : EuclideanSpace ℝ (Fin d) => Real.log (A w + ‖ω‖ ^ 2) := hY.log hp
  have hi : Continuous fun ω : EuclideanSpace ℝ (Fin d) => (A w + ‖ω‖ ^ 2)⁻¹ := hY.inv₀ hp
  have hi2 : Continuous fun ω : EuclideanSpace ℝ (Fin d) => (A w + ‖ω‖ ^ 2)⁻¹ • A' w :=
    hi.smul continuous_const
  have h1 : Continuous fun ω : EuclideanSpace ℝ (Fin d) => Bt w • ((A w + ‖ω‖ ^ 2)⁻¹ • A' w) :=
    hi2.const_smul (Bt w)
  have h2 : Continuous fun ω : EuclideanSpace ℝ (Fin d) => Real.log (A w + ‖ω‖ ^ 2) • Bt' :=
    hlg.smul (continuous_const (y := Bt'))
  have h3 : Continuous fun ω : EuclideanSpace ℝ (Fin d) =>
      T' - (Bt w • ((A w + ‖ω‖ ^ 2)⁻¹ • A' w) + Real.log (A w + ‖ω‖ ^ 2) • Bt') :=
    (continuous_const (y := T')).sub (h1.add h2)
  have h4 : Continuous fun ω : EuclideanSpace ℝ (Fin d) => Real.exp (T w - Bt w * Real.log (A w + ‖ω‖ ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul hlg))
  have hcexpC : Continuous (cexpD_52j c T Bt A T' Bt' A' w) := hc.smul (h4.smul h3)
  have hbi : Integrable (fun ω : EuclideanSpace ℝ (Fin d) =>
      (1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-(2 * Bt w))) := integrable_logPow_mul 1 hB
  refine (hbi.const_mul (Real.exp (T w) * (min (A w) 1 / 2) ^ (-(Bt w)) *
      (‖T'‖ + Bt w * ((min (A w) 1 / 2)⁻¹ * ‖A' w‖) +
        (|Real.log (min (A w) 1 / 2)| + |Real.log (max (A w) 1)| + 2) * ‖Bt'‖))).mono'
    hcexpC.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  exact norm_cexpD_le_52j (T' := T') (Bt' := Bt') (A' := A') hc1 hA ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ hblo0 le_rfl
    le_rfl ω

/-- `cexpD_52j` applied to a direction. -/
lemma cexpD_apply_52j (c : EuclideanSpace ℝ (Fin d) → ℝ) (T Bt A : V → ℝ) (T' Bt' : V →L[ℝ] ℝ)
    (A' : V → V →L[ℝ] ℝ) (w : V) (ω : EuclideanSpace ℝ (Fin d)) (v : V) :
    cexpD_52j c T Bt A T' Bt' A' w ω v = c ω * (Real.exp (T w - Bt w * Real.log (A w + ‖ω‖ ^ 2)) *
      (T' v - (Bt w * ((A w + ‖ω‖ ^ 2)⁻¹ * A' w v) + Real.log (A w + ‖ω‖ ^ 2) * Bt' v))) := rfl

end MLEJets.Bridge.R52j

namespace MLEJets.NlBetaW

open MLEJets.NlBeta MLEJets.Bridge.R52j
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Matrix
open AsymptoticStats (dirMat MatC1On MatDerivWithin)
open GaussianLean.Skeleton.LK (cubeHull)
open scoped InnerProductSpace

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- On `Δ₁u₁ ≥ −h`, `b(θ₁(u)) = θ₁(u) = affB`. -/
lemma affB_eq_b_52j (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (n : ℕ) (u : Fin (2 + 1) → ℝ) (η : P2Vec r)
    (hu : -Wq.h ≤ (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1) :
    Wq.data.b ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).cpt L
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) n (WithLp.toLp 2 u) 1) =
      affB_52j (β0 := β0) ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) n (u, η) := by
  have h1 := linkNlBeta_cpt_one a ha hdm hmβ Wq τ0 η0 L
    ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) n (WithLp.toLp 2 u)
  rw [h1]
  exact Wq.data_b_of_le (by show β0 - Wq.h ≤ β0 + _ * u 1; linarith)

/-- On `Δ₁u₁ ≥ −h`, `f_{u,η}(ω) = exp(T(u) − B(u)log(a(η)+|ω|²))`. -/
lemma affF_eq_exp_52j (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (n : ℕ) (u : Fin (2 + 1) → ℝ) (η : P2Vec r)
    (hu : -Wq.h ≤ (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1)
    (ω : EuclideanSpace ℝ (Fin d)) :
    (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).F n (WithLp.toLp 2 u) η ω =
      Real.exp (affT_52j τ0 L ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) n (u, η) -
        affB_52j (β0 := β0) ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) n (u, η) *
          Real.log (a η + ‖ω‖ ^ 2)) := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  have hFe : (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).F n (WithLp.toLp 2 u) η ω =
      Real.exp (P.ℓ (P.cpt L Δ n (WithLp.toLp 2 u)) η ω) := rfl
  have h0 : P.cpt L Δ n (WithLp.toLp 2 u) 0 = affT_52j τ0 L Δ n (u, η) := by
    simp [NlBetaFamily.cpt, cmap, uncentreCLM_apply, linkNlBeta, P1ScoreFamily.jetΔ, affT_52j, P]; ring
  have hb := affB_eq_b_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq n u η hu
  rw [hFe]
  show Real.exp (P.cpt L Δ n (WithLp.toLp 2 u) 0 -
    Wq.data.b (P.cpt L Δ n (WithLp.toLp 2 u) 1) * Real.log (a η + ‖ω‖ ^ 2)) = _
  rw [hb, h0]

/-- The entries of `dirMat (affSigDerP_52j …)`. -/
lemma affSigDerP_apply_52j (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (Da : P2Vec r → P2Vec r →L[ℝ] ℝ) {rH : ℕ}
    (Lp : EuclideanSpace ℝ (Fin rH) →L[ℝ] P2Vec r) (n : ℕ) (z : (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin rH))
    (v : Fin (2 + 1) → ℝ) (h : EuclideanSpace ℝ (Fin rH)) (i l : Fin (K n)) :
    dirMat (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z) (v, h) i l =
      (∫ ω, cexpD_52j (fun ω => Real.cos ⟪ω, xd n i - xd n l⟫_ℝ)
          (affT_52j τ0 L ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) n)
          (affB_52j (β0 := β0) ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) n) (fun w => a w.2)
          (affT'_52j L ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) n)
          (affB'_52j ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) n)
          (fun w => (Da w.2).comp (ContinuousLinearMap.snd ℝ (Fin (2 + 1) → ℝ) (P2Vec r)))
          (z.1, Lp z.2 + η0) ω) (v, Lp h) +
        σ0sq * Real.exp ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * z.1 2 / σ0sq) *
          ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 / σ0sq) *
          (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) i l * v 2 := rfl

set_option maxHeartbeats 4000000 in
/-- **The directional derivative of `(u,p) ↦ Σₙ(u, Lp + η₀)` as spectral matrices** (on `Δ₁u₁ ≥ −h`). -/
theorem affSigDerP_dirMat_52j (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (Da : P2Vec r → P2Vec r →L[ℝ] ℝ) {rH : ℕ}
    (Lp : EuclideanSpace ℝ (Fin rH) →L[ℝ] P2Vec r) (n : ℕ) (z : (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin rH))
    (hz : -Wq.h ≤ (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * z.1 1)
    (v : Fin (2 + 1) → ℝ) (h : EuclideanSpace ℝ (Fin rH)) :
    let C := affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
    let P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
    let Δ := P.natΔ L K xd σ0sq
    dirMat (affSigDerP_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da Lp n z) (v, h) =
      (specCov volume (C.x n) (fun ω => C.F n (WithLp.toLp 2 z.1) (Lp z.2 + η0) ω *
          (Δ n 0 * v 0 + Δ n 1 * v 1 * (2 * L n - Real.log (a (Lp z.2 + η0) + ‖ω‖ ^ 2)))) +
        (Δ n 2 * v 2 * Real.exp (Δ n 2 * z.1 2 / σ0sq)) • (1 : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ)) +
      specCov volume (C.x n) (fun ω => -(Wq.data.b (P.cpt L Δ n (WithLp.toLp 2 z.1) 1) *
          (Da (Lp z.2 + η0) (Lp h)) / (a (Lp z.2 + η0) + ‖ω‖ ^ 2)) *
        C.F n (WithLp.toLp 2 z.1) (Lp z.2 + η0) ω) := by
  intro C P Δ
  set η := Lp z.2 + η0 with hη
  set t := Da η (Lp h) with ht
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => C.F n (WithLp.toLp 2 z.1) η ω with hFdef
  set bb := Wq.data.b (P.cpt L Δ n (WithLp.toLp 2 z.1) 1) with hbb
  have hβm0 : 0 < βm := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hB : (d : ℝ) < 2 * affB_52j (β0 := β0) Δ n (z.1, η) := by
    have := Wq.lt
    simp only [affB_52j]
    linarith
  have hbeq : bb = affB_52j (β0 := β0) Δ n (z.1, η) := affB_eq_b_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq n z.1 η hz
  have hFeq : ∀ ω, F ω = Real.exp (affT_52j τ0 L Δ n (z.1, η) -
      affB_52j (β0 := β0) Δ n (z.1, η) * Real.log (a η + ‖ω‖ ^ 2)) := fun ω =>
    affF_eq_exp_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n z.1 η hz ω
  have e1 : affT'_52j L Δ n (v, Lp h) = Δ n 0 * v 0 + 2 * L n * Δ n 1 * v 1 := rfl
  have e2 : affB'_52j Δ n (v, Lp h) = Δ n 1 * v 1 := rfl
  ext i l
  have hintij := integrable_cexpD_52j (T := affT_52j τ0 L Δ n) (Bt := affB_52j (β0 := β0) Δ n)
    (A := fun w : (Fin (2 + 1) → ℝ) × P2Vec r => a w.2) (T' := affT'_52j L Δ n) (Bt' := affB'_52j Δ n)
    (A' := fun w => (Da w.2).comp (ContinuousLinearMap.snd ℝ (Fin (2 + 1) → ℝ) (P2Vec r)))
    (c := fun ω : EuclideanSpace ℝ (Fin d) => Real.cos ⟪ω, xd n i - xd n l⟫_ℝ)
    (by fun_prop) (fun ω => Real.abs_cos_le_one _) (w := (z.1, η)) (ha η) hB
  rw [affSigDerP_apply_52j, ContinuousLinearMap.integral_apply hintij]
  have hpt : ∀ ω, cexpD_52j (fun ω => Real.cos ⟪ω, xd n i - xd n l⟫_ℝ) (affT_52j τ0 L Δ n)
      (affB_52j (β0 := β0) Δ n) (fun w => a w.2) (affT'_52j L Δ n) (affB'_52j Δ n)
      (fun w => (Da w.2).comp (ContinuousLinearMap.snd ℝ (Fin (2 + 1) → ℝ) (P2Vec r))) (z.1, η) ω (v, Lp h) =
      Real.cos ⟪ω, xd n i - xd n l⟫_ℝ * (F ω *
        (Δ n 0 * v 0 + Δ n 1 * v 1 * (2 * L n - Real.log (a η + ‖ω‖ ^ 2)))) +
      Real.cos ⟪ω, xd n i - xd n l⟫_ℝ * (-(bb * t / (a η + ‖ω‖ ^ 2)) * F ω) := fun ω => by
    rw [cexpD_apply_52j, e1, e2, hFeq ω, hbeq]
    have e3 : ((Da (z.1, η).2).comp (ContinuousLinearMap.snd ℝ (Fin (2 + 1) → ℝ) (P2Vec r))) (v, Lp h) = t := rfl
    rw [e3, div_eq_mul_inv]
    ring
  rw [integral_congr_ae (Eventually.of_forall hpt)]
  have hi1 : Integrable (fun ω => Real.cos ⟪ω, xd n i - xd n l⟫_ℝ * (F ω *
      (Δ n 0 * v 0 + Δ n 1 * v 1 * (2 * L n - Real.log (a η + ‖ω‖ ^ 2))))) := by
    have hI := affF_score_integrable_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n (WithLp.toLp 2 z.1) η
      (Δ n 0 * v 0 + Δ n 1 * v 1 * (2 * L n)) (-(Δ n 1 * v 1))
    have hI' : Integrable (fun ω => F ω *
        (Δ n 0 * v 0 + Δ n 1 * v 1 * (2 * L n - Real.log (a η + ‖ω‖ ^ 2)))) :=
      hI.congr (Eventually.of_forall fun ω => by simp only [hFdef]; ring)
    refine hI'.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hi2 : Integrable (fun ω => Real.cos ⟪ω, xd n i - xd n l⟫_ℝ * (-(bb * t / (a η + ‖ω‖ ^ 2)) * F ω)) := by
    have hF : Integrable F := C.F_int n (WithLp.toLp 2 z.1) η
    have hp : ∀ ω : EuclideanSpace ℝ (Fin d), a η + ‖ω‖ ^ 2 ≠ 0 := fun ω => by
      have := ha η; positivity
    have hm : AEStronglyMeasurable (fun ω : EuclideanSpace ℝ (Fin d) =>
        Real.cos ⟪ω, xd n i - xd n l⟫_ℝ * (-(bb * t / (a η + ‖ω‖ ^ 2)))) :=
      ((by fun_prop : Continuous fun ω : EuclideanSpace ℝ (Fin d) => Real.cos ⟪ω, xd n i - xd n l⟫_ℝ).mul
        ((continuous_const.div (continuous_const.add (continuous_norm.pow 2)) hp).neg)).aestronglyMeasurable
    have haη := ha η
    have hb := hF.bdd_mul (c := |bb * t| / a η) hm (Eventually.of_forall fun ω => by
      have hpos : a η ≤ a η + ‖ω‖ ^ 2 := by nlinarith [norm_nonneg ω]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < a η + ‖ω‖ ^ 2)]
      calc |Real.cos ⟪ω, xd n i - xd n l⟫_ℝ| * (|bb * t| / (a η + ‖ω‖ ^ 2)) ≤ 1 * (|bb * t| / a η) :=
            mul_le_mul (Real.abs_cos_le_one _) (div_le_div_of_nonneg_left (abs_nonneg _) haη hpos)
              (by positivity) zero_le_one
        _ = |bb * t| / a η := one_mul _)
    exact hb.congr (Eventually.of_forall fun ω => by ring)
  rw [integral_add hi1 hi2]
  have hσ' : σ0sq ≠ 0 := hσ.ne'
  calc _ = ((∫ ω, Real.cos ⟪ω, xd n i - xd n l⟫_ℝ * (F ω *
        (Δ n 0 * v 0 + Δ n 1 * v 1 * (2 * L n - Real.log (a η + ‖ω‖ ^ 2))))) +
        ∫ ω, Real.cos ⟪ω, xd n i - xd n l⟫_ℝ * (-(bb * t / (a η + ‖ω‖ ^ 2)) * F ω)) +
        σ0sq * Real.exp (Δ n 2 * z.1 2 / σ0sq) * (Δ n 2 / σ0sq) *
          (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) i l * v 2 := rfl
    _ = (∫ ω, Real.cos ⟪ω, xd n i - xd n l⟫_ℝ * (F ω *
        (Δ n 0 * v 0 + Δ n 1 * v 1 * (2 * L n - Real.log (a η + ‖ω‖ ^ 2))))) +
        (Δ n 2 * v 2 * Real.exp (Δ n 2 * z.1 2 / σ0sq)) * (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) i l +
        ∫ ω, Real.cos ⟪ω, xd n i - xd n l⟫_ℝ * (-(bb * t / (a η + ‖ω‖ ^ 2)) * F ω) := by
          have hk : σ0sq * Real.exp (Δ n 2 * z.1 2 / σ0sq) * (Δ n 2 / σ0sq) =
              Δ n 2 * Real.exp (Δ n 2 * z.1 2 / σ0sq) := by field_simp
          linear_combination ((1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) i l * v 2) * hk
    _ = _ := rfl

end MLEJets.NlBetaW

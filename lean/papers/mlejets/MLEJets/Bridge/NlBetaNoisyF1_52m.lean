import MLEJets.Bridge.NlBetaNoisyC_52m
import MLEJets.NlBetaAffNearF1
import MLEJets.Bridge.L2SpecSplit
import MLEJets.Bridge.P2L2BaseAtoms

/-!
# `prop:nlbeta`(c), near region, general family: (F1) at one `(n,u,η)` (truncated case)

Paper: `supp/part2.tex`, proof of (b) and of the near region in (c), "Spectral ratio" (l.599–601: on `𝒰ₙ × H`,
`log(f_p/f₀)` is bounded for `|ω| ≤ A` and `f_p/f₀ ≤ C(1+|ω|)^{κₙ}` everywhere) and (F1) by `thm:lk-verify`, truncated
case (the Christoffel weight is at most `Kₙf₀/σ₀²`, so the part beyond `A` costs `≲ KₙA^{d−s}`).

For a GENERAL `NlBetaFamily`, the spectral atoms read on `noisyRepB_52m` (`P2Atoms.withL2Spec`):

* **`nlbeta_F1_at_52m`**: at `(n,u,η)` with `u` in the noisy near region `noisyCalU` and `η ∈ H`, from `QuNearF`
  (ass:F(i) on `Θ_c × H` and the nuisance bracket: `range_calU`), `A ≥ 1`, `bₙlog(1+A) ≤ B_b`, `2bₙ ≤ β₀ − d/2` and the
  tail inequality `2(Kₙ/σ₀²)·C₀(2+e^{B₀})·d|B₁|A^{d−s}/(s−d) ≤ ε` (`s = β₀ + d/2`):
  `e^{−G}(1−ε) ≤ specLo`, `specHi ≤ e^G + ε`, `sigR ≤ max(e^G−1, 1−e^{−G}) + ε`, `G = max(B₀ + 2B_b, κ)`.
  This is `affF1_at` (49–51) with the affine link replaced by the general family.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.L2Noisy
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (b : ℕ → ℝ) (κ Cs : ℝ)

/-- The field symbol: `1 + R = f_{u,η}/f₀ = exp(ℓ_{ϑ(n,u),η} − ℓ₀)`. -/
lemma noisyRepB_one_add_r_inl_52m (n : ℕ) (u : Fin (q + 1) → ℝ) (η : P2Vec r) (p : EuclideanSpace ℝ (Fin d) × Fin 2) :
    1 + (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).r n u η (Sum.inl p) =
      Real.exp (P.ℓ (P.cptN L (jetΔ Δ) n (jetRest q u)) η p.1 - P.ℓ P.ϑ0 P.η0 p.1) := by
  rw [P.noisyRepB_r_inl_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs n u η p, ← P.one_add_rE L K xd (jetΔ Δ) n]
  rfl

/-- The noise symbol: `1 + R = exp(cₙuₑ)`. -/
lemma noisyRepB_one_add_r_inr_52m (n : ℕ) (u : Fin (q + 1) → ℝ) (η : P2Vec r) (j : ℕ) :
    1 + (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).r n u η (Sum.inr j) =
      Real.exp (nc Δ σ0sq n * u (Fin.last q)) := by
  show 1 + (σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) / σ0sq - 1) = _
  rw [mul_div_cancel_left₀ _ hσ.ne', nc]
  ring_nf

set_option maxHeartbeats 1600000 in
/-- **(F1) at one `(n,u,η)`, general family** (truncated case, split at `|ω| = A`). -/
theorem nlbeta_F1_at_52m (A0 : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)}
    {R CF BH : ℝ} (hN : P.QuNearF Θc H w R CF BH) (n : ℕ) (hKn : 0 < K n) {u : P2Vec (q + 1)}
    (hu : u.ofLp ∈ P.noisyCalU_52m L Δ σ0sq Θc b κ n) {η : P2Vec r} (hη : η ∈ H) {A Bb ε : ℝ} (hA : 1 ≤ A)
    (hbA : b n * Real.log (1 + A) ≤ Bb) (hb2 : 2 * b n ≤ P.β0 - d / 2)
    (hε : 2 * ((K n : ℝ) / σ0sq) * ((P.C0 * (2 + Real.exp ((1 + CF) * R + BH))) *
      (d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) *
        (A ^ ((d : ℝ) - (P.β0 + d / 2)) / ((P.β0 + d / 2) - d)))) ≤ ε) :
    let Rb := P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs
    let G := max (((1 + CF) * R + BH) + 2 * Bb) κ
    Real.exp (-G) * (1 - ε) ≤ (A0.withL2Spec Rb).specLo n u η ∧ (A0.withL2Spec Rb).specHi n u η ≤ Real.exp G + ε ∧
      (A0.withL2Spec Rb).sigR n u η ≤ max (Real.exp G - 1) (1 - Real.exp (-G)) + ε := by
  intro Rb G
  set B0 := (1 + CF) * R + BH with hB0
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans hu.2
  have hb0 : 0 ≤ b n := (abs_nonneg _).trans hu.1.2
  have hdlt : (d : ℝ) < 2 * P.β0 := P.dim_lt
  have hA0 : 0 < A := by linarith
  set θ := P.cptN L (jetΔ Δ) n (jetRest q u.ofLp)
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => P.ℓ θ η ω - P.ℓ P.ϑ0 P.η0 ω with hgdef
  obtain ⟨-, hgrow, hband⟩ := P.range_calU L K xd (jetΔ Δ) hN b hu.1 hη
  have hr_inl : ∀ p : EuclideanSpace ℝ (Fin d) × Fin 2, 1 + Rb.r n u.ofLp η (Sum.inl p) = Real.exp (g p.1) :=
    fun p => P.noisyRepB_one_add_r_inl_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs n u.ofLp η p
  have hr_inr : ∀ j : ℕ, 1 + Rb.r n u.ofLp η (Sum.inr j) = Real.exp (nc Δ σ0sq n * u (Fin.last q)) :=
    fun j => P.noisyRepB_one_add_r_inr_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs n u.ofLp η j
  have hexpg : ∀ ω, Real.exp (g ω) = 1 + (P.p1CovC L K xd (jetΔ Δ)).rE n (jetRest q u.ofLp) η ω := fun ω => by
    rw [P.one_add_rE]
  -- the split set: field part `|ω| ≤ A`, every noise atom
  set S : Set ((EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ) :=
    Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => ‖p.1‖) (fun _ : ℕ => (0 : ℝ)) ⁻¹' Set.Iic A with hSdef
  have hS : MeasurableSet S :=
    (Measurable.sumElim (measurable_norm.comp measurable_fst) measurable_const) measurableSet_Iic
  have hGG : B0 + 2 * Bb ≤ G := le_max_left _ _
  have hκG : κ ≤ G := le_max_right _ _
  have hin : ∀ z ∈ S, Real.exp (-G) ≤ 1 + Rb.r n u.ofLp η z ∧ 1 + Rb.r n u.ofLp η z ≤ Real.exp G := by
    intro z hz
    cases z with
    | inl p =>
      have hp : ‖p.1‖ ≤ A := hz
      obtain ⟨h1, h2⟩ := hband A Bb hbA p.1 hp
      rw [hr_inl p, hexpg]
      exact ⟨(Real.exp_le_exp.2 (by linarith)).trans h1, h2.trans (Real.exp_le_exp.2 hGG)⟩
    | inr j =>
      rw [hr_inr j]
      have := abs_le.1 hu.2
      exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  have hout : ∀ z ∉ S, 0 ≤ 1 + Rb.r n u.ofLp η z := by
    intro z hz
    cases z with
    | inl p => rw [hr_inl p]; exact (Real.exp_pos _).le
    | inr j => rw [hr_inr j]; exact (Real.exp_pos _).le
  have hgm : Measurable g := (P.meas _ _).sub (P.meas _ _)
  have hr_eq : Rb.r n u.ofLp η = Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => Real.exp (g p.1) - 1)
      (fun _ : ℕ => Real.exp (nc Δ σ0sq n * u (Fin.last q)) - 1) := by
    funext z
    cases z with
    | inl p => have := hr_inl p; simp only [Sum.elim_inl]; linarith
    | inr j => have := hr_inr j; simp only [Sum.elim_inr]; linarith
  have hrm : AEStronglyMeasurable (Rb.r n u.ofLp η) (Rb.ν n) := by
    rw [hr_eq]
    exact (Measurable.sumElim ((hgm.comp measurable_fst).exp.sub_const 1) measurable_const).aestronglyMeasurable
  -- Christoffel bounds
  set B := P.noisyBase L K xd Δ hΔ σ0sq hσ
  set f0 := B.f0
  set Pf : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => (K n : ℝ) * f0 ω / σ0sq
  have hf0 : ∀ ω, 0 < f0 ω := B.f0_pos
  have hPf : ∀ p, chrW (Rb.φ n) (Sum.inl p) ≤ Pf p.1 := fun p =>
    chrW_noisyBasisN_inl_le_noise (fun ω => (hf0 ω).le) B.f0_int (xd n) (B.W n) hσ (B.eq' n) p
  have hPn : ∀ j, chrW (Rb.φ n) (Sum.inr j) ≤ 1 := fun j =>
    chrW_noisyBasisN_inr_le (fun ω => (hf0 ω).le) B.f0_int (xd n) (B.W n) hσ (B.eq' n) j
  -- the tail function
  set sS : ℝ := P.β0 + d / 2
  have hsd : (d : ℝ) < sS := by simp only [sS]; linarith
  set Cst : ℝ := P.C0 * (2 + Real.exp B0)
  have hCst : 0 ≤ Cst := mul_nonneg P.C0_pos.le (by positivity)
  set h1 : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ω => ((fun ω : EuclideanSpace ℝ (Fin d) => ‖ω‖) ⁻¹' Set.Ioi A).indicator (fun ω => 2 + Real.exp (g ω)) ω
  have hh1m : Measurable h1 :=
    (measurable_const.add hgm.exp).indicator (measurableSet_lt measurable_const measurable_norm)
  have hh10 : ∀ ω, 0 ≤ h1 ω := fun ω => by
    simp only [h1, Set.indicator]; split_ifs
    · positivity
    · exact le_rfl
  have htail := tail_int hd hsd hA0 hCst (h := fun ω => h1 ω * f0 ω)
    ((hh1m.mul B.f0_meas).aestronglyMeasurable) (fun ω => mul_nonneg (hh10 ω) (hf0 ω).le)
    (fun ω hω => by
      simp only [h1, Set.indicator_of_notMem (show ω ∉ (fun ω : EuclideanSpace ℝ (Fin d) => ‖ω‖) ⁻¹' Set.Ioi A
        from not_lt.2 hω), zero_mul])
    (fun ω hω => by
      have hmem : ω ∈ (fun ω : EuclideanSpace ℝ (Fin d) => ‖ω‖) ⁻¹' Set.Ioi A := hω
      simp only [h1, Set.indicator_of_mem hmem]
      have hx1 : 1 ≤ ‖ω‖ := hA.trans hω.le
      set X := 1 + ‖ω‖ with hX
      have hX1 : 1 ≤ X := by linarith
      have hX0 : 0 < X := by linarith
      have hXb : 1 ≤ X ^ (2 * b n) := Real.one_le_rpow hX1 (by linarith)
      have heg : Real.exp (g ω) ≤ Real.exp B0 * X ^ (2 * b n) := by rw [hexpg]; exact hgrow ω
      have hfo : f0 ω ≤ P.C0 * X ^ (-(2 * P.β0)) := P.hi ω
      have h2 : 2 + Real.exp (g ω) ≤ (2 + Real.exp B0) * X ^ (2 * b n) := by nlinarith [Real.exp_pos B0]
      have h3 : X ^ (2 * b n) * X ^ (-(2 * P.β0)) ≤ X ^ (-sS) := by
        rw [← Real.rpow_add hX0]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by simp only [sS]; linarith)
      have h4 : X ^ (-sS) ≤ ‖ω‖ ^ (-sS) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by simp only [sS]; linarith)
      calc (2 + Real.exp (g ω)) * f0 ω ≤ ((2 + Real.exp B0) * X ^ (2 * b n)) * (P.C0 * X ^ (-(2 * P.β0))) :=
            mul_le_mul h2 hfo (hf0 ω).le (by positivity)
        _ = Cst * (X ^ (2 * b n) * X ^ (-(2 * P.β0))) := by simp only [Cst]; ring
        _ ≤ Cst * ‖ω‖ ^ (-sS) := mul_le_mul_of_nonneg_left (h3.trans h4) hCst)
  obtain ⟨hint1, hI1⟩ := htail
  have hintP : Integrable (fun ω => h1 ω * Pf ω) := by
    refine (hint1.const_mul ((K n : ℝ) / σ0sq)).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pf]; ring
  have hIP : ∫ ω, h1 ω * Pf ω = (K n : ℝ) / σ0sq * ∫ ω, h1 ω * f0 ω := by
    rw [← integral_const_mul]; congr 1; ext ω; simp only [Pf]; ring
  set J : (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ := fun z =>
    Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => h1 p.1) (fun _ : ℕ => (0 : ℝ)) z * chrW (Rb.φ n) z
  have hJi : Integrable J (Rb.ν n) := by
    have hG : Integrable (Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => h1 p.1 * Pf p.1)
        (fun _ : ℕ => (0 : ℝ))) (noisyMeasN volume (K n)) :=
      integrable_sumMeas (L2CosSin.integrable_csMeas hintP hintP) (integrable_natMeas _)
    refine hG.mono' (((Measurable.sumElim (hh1m.comp measurable_fst) measurable_const).aestronglyMeasurable).mul
      (integrable_chrW (Rb.ortho n)).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    simp only [J]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (chrW_nonneg _ _)]
    cases z with
    | inl p =>
      simp only [Sum.elim_inl, abs_of_nonneg (hh10 p.1)]
      exact mul_le_mul_of_nonneg_left (hPf p) (hh10 p.1)
    | inr j => simp
  have hJle : ∫ z, J z ∂Rb.ν n ≤ ε := by
    have h2 := integral_elim_mul_chrW_noisyMeasN_le (μ := volume) (N := K n) (Rb.φ n) hh10 le_rfl hPf hPn hintP
    have h3 : 2 * (∫ ω, h1 ω * Pf ω) + 0 * (K n : ℝ) ≤ ε := by
      rw [hIP, zero_mul, add_zero]
      refine le_trans ?_ hε
      have hK0 : 0 ≤ (K n : ℝ) / σ0sq := by positivity
      have := mul_le_mul_of_nonneg_left hI1 hK0
      nlinarith
    exact h2.trans h3
  have hcomp : ∀ F : (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ, (∀ z ∉ S, 0 ≤ F z) →
      (∀ p : EuclideanSpace ℝ (Fin d) × Fin 2, A < ‖p.1‖ → F (Sum.inl p) ≤ (2 + Real.exp (g p.1)) *
        chrW (Rb.φ n) (Sum.inl p)) → ∫ z in Sᶜ, F z ∂Rb.ν n ≤ ε := by
    intro F hF0 hFle
    rw [← integral_indicator hS.compl]
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun z => ?_) hJi (ae_of_all _ fun z => ?_)) hJle
    · by_cases hz : z ∈ Sᶜ
      · rw [Set.indicator_of_mem hz]; exact hF0 z hz
      · simp [Set.indicator_of_notMem hz]
    · by_cases hz : z ∈ Sᶜ
      · rw [Set.indicator_of_mem hz]
        cases z with
        | inl p =>
          have hp : A < ‖p.1‖ := lt_of_not_ge hz
          have hmem : p.1 ∈ (fun ω : EuclideanSpace ℝ (Fin d) => ‖ω‖) ⁻¹' Set.Ioi A := hp
          simp only [J, Sum.elim_inl, h1, Set.indicator_of_mem hmem]
          exact hFle p hp
        | inr j => exact absurd (show Sum.inr j ∈ S from hA0.le) hz
      · rw [Set.indicator_of_notMem hz]
        simp only [J]
        exact mul_nonneg (by cases z <;> simp [hh10]) (chrW_nonneg _ _)
  have hchr0 : ∀ z, 0 ≤ chrW (Rb.φ n) z := fun z => chrW_nonneg _ _
  have hε1 := hcomp (fun z => chrW (Rb.φ n) z) (fun z _ => hchr0 z) fun p _ =>
    le_mul_of_one_le_left (hchr0 _) (by linarith [Real.exp_pos (g p.1)])
  have hε2 := hcomp (fun z => (1 + Rb.r n u.ofLp η z) * chrW (Rb.φ n) z)
    (fun z hz => mul_nonneg (hout z hz) (hchr0 z)) fun p _ => by
      rw [hr_inl p]; exact mul_le_mul_of_nonneg_right (by linarith) (hchr0 _)
  have hε3 := hcomp (fun z => |Rb.r n u.ofLp η z| * chrW (Rb.φ n) z)
    (fun z _ => mul_nonneg (abs_nonneg _) (hchr0 z)) fun p _ => by
      have hr : Rb.r n u.ofLp η (Sum.inl p) = Real.exp (g p.1) - 1 := by have := hr_inl p; linarith
      rw [hr]
      have : |Real.exp (g p.1) - 1| ≤ 2 + Real.exp (g p.1) := by
        rw [abs_le]; constructor <;> linarith [Real.exp_pos (g p.1)]
      exact mul_le_mul_of_nonneg_right this (hchr0 _)
  have hgi : Integrable (fun z => |Rb.r n u.ofLp η z| * chrW (Rb.φ n) z) (Rb.ν n) := by
    have hb : Integrable (fun ω => ((1 + Real.exp G) * f0 ω + h1 ω * f0 ω) * ((K n : ℝ) / σ0sq)) :=
      (((B.f0_int.const_mul _)).add hint1).mul_const _
    have hG : Integrable (Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 =>
        ((1 + Real.exp G) * f0 p.1 + h1 p.1 * f0 p.1) * ((K n : ℝ) / σ0sq))
        (fun _ : ℕ => |Real.exp (nc Δ σ0sq n * u (Fin.last q)) - 1|)) (noisyMeasN volume (K n)) :=
      integrable_sumMeas (L2CosSin.integrable_csMeas hb hb) (integrable_natMeas _)
    refine hG.mono' (hrm.norm.mul (integrable_chrW (Rb.ortho n)).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hchr0 z)]
    cases z with
    | inl p =>
      show |Rb.r n u.ofLp η (Sum.inl p)| * chrW (Rb.φ n) (Sum.inl p) ≤
        ((1 + Real.exp G) * f0 p.1 + h1 p.1 * f0 p.1) * ((K n : ℝ) / σ0sq)
      have hr : Rb.r n u.ofLp η (Sum.inl p) = Real.exp (g p.1) - 1 := by have := hr_inl p; linarith
      rw [hr]
      have hP := hPf p
      have hrb : |Real.exp (g p.1) - 1| ≤ (1 + Real.exp G) + h1 p.1 := by
        by_cases hp : A < ‖p.1‖
        · have hmem : p.1 ∈ (fun ω : EuclideanSpace ℝ (Fin d) => ‖ω‖) ⁻¹' Set.Ioi A := hp
          simp only [h1, Set.indicator_of_mem hmem]
          rw [abs_le]; constructor <;> linarith [Real.exp_pos (g p.1), Real.exp_pos G]
        · have hin' := hin (Sum.inl p) (not_lt.1 hp)
          rw [hr_inl p] at hin'
          have := hh10 p.1
          rw [abs_le]; constructor <;> linarith [Real.exp_pos (g p.1), Real.exp_pos G, hin'.2]
      calc |Real.exp (g p.1) - 1| * chrW (Rb.φ n) (Sum.inl p)
          ≤ ((1 + Real.exp G) + h1 p.1) * Pf p.1 :=
            mul_le_mul hrb hP (hchr0 _) (by have := hh10 p.1; positivity)
        _ = ((1 + Real.exp G) * f0 p.1 + h1 p.1 * f0 p.1) * ((K n : ℝ) / σ0sq) := by simp only [Pf]; ring
    | inr j =>
      show |Rb.r n u.ofLp η (Sum.inr j)| * chrW (Rb.φ n) (Sum.inr j) ≤
        |Real.exp (nc Δ σ0sq n * u (Fin.last q)) - 1|
      have hr : Rb.r n u.ofLp η (Sum.inr j) = Real.exp (nc Δ σ0sq n * u (Fin.last q)) - 1 := by
        have := hr_inr j; linarith
      rw [hr]
      exact (mul_le_mul_of_nonneg_left (hPn j) (abs_nonneg _)).trans (le_of_eq (mul_one _))
  have hc : 0 ≤ Real.exp (-G) := (Real.exp_pos _).le
  have hcC : Real.exp (-G) ≤ Real.exp G := Real.exp_le_exp.2 (by linarith)
  exact P2Atoms.l2Spec_split A0 Rb hKn hrm hgi hS hc hcC hin hout hε1 hε2 hε3

/-- **(F1) on the near region at the model level, general family** (`thm:lk-verify`, truncated case): for the model
whose spectral atoms are read on `noisyRepB_52m` (`A = A₀.withL2Spec R`, local atoms on the same `R`), (F1) holds on
`P2near(2C₀, noisyRawU κ Θ_c) × H` (the image of `(Θ_c ∩ {|β−β₀| < 2C₀/L}) × S'`), from `QuNearF` on `Θ_c × H` and
a truncation level `Aₙ ≥ 1` with `bₙlog(1+Aₙ) ≤ B_b`, `KₙAₙ^{d−s} → 0` (`s = β₀ + d/2`) and `bₙ → 0`,
`bₙ = max(2C₀/Lₙ, 0)`. -/
theorem nlbeta_hypF1_near_52m (A0 : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)}
    {R CF BH : ℝ} (hN : P.QuNearF Θc H w R CF BH) (C0 : ℝ) (hκ : 0 ≤ κ)
    (Atr : ℕ → ℝ) (hA1 : ∀ᶠ n in atTop, 1 ≤ Atr n) {Bb : ℝ}
    (hbA : ∀ᶠ n in atTop, max (C0 / L n) 0 * Real.log (1 + Atr n) ≤ Bb)
    (hKA : Tendsto (fun n => (K n : ℝ) * Atr n ^ ((d : ℝ) - (P.β0 + d / 2))) atTop (𝓝 0))
    (hbt : Tendsto (fun n => max (C0 / L n) 0) atTop (𝓝 0)) (hK : ∀ᶠ n in atTop, 0 < K n) :
    let Rb := P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (C0 / L n) 0) κ Cs
    let M := (P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel ((A0.withL2Spec Rb).withL2Local Rb d)
    M.HypF1 (P2near M (Fin.castSucc P.iβ) L C0 (P.noisyRawU_52m L Δ σ0sq κ Θc)) H := by
  intro Rb M
  set B0 := (1 + CF) * R + BH
  set G := max (B0 + 2 * Bb) κ
  have hdlt : (d : ℝ) < 2 * P.β0 := P.dim_lt
  have hβd : 0 < P.β0 - d / 2 := by linarith
  set Cst := 2 / σ0sq * ((P.C0 * (2 + Real.exp B0)) *
    (d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) / ((P.β0 + d / 2) - d)))
  have hε : Tendsto (fun n => Cst * ((K n : ℝ) * Atr n ^ ((d : ℝ) - (P.β0 + d / 2)))) atTop (𝓝 0) := by
    simpa using hKA.const_mul Cst
  refine ⟨Real.exp (-G) * (1 - 1 / 2), max (Real.exp G + 1 / 2) (max (Real.exp G - 1) (1 - Real.exp (-G)) + 1 / 2),
    by positivity, ?_⟩
  filter_upwards [hA1, hbA, hε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hbt.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < (P.β0 - d / 2) / 2)), hK] with n hA hbn hεn hb2 hKn u hu η hη
  have hu' := P.P2near_subset_noisyCalU_52m L K xd Δ hΔ σ0sq hσ κ ((A0.withL2Spec Rb).withL2Local Rb d) Θc C0 n hu
  have hε' : 2 * ((K n : ℝ) / σ0sq) * ((P.C0 * (2 + Real.exp B0)) *
      (d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) *
        (Atr n ^ ((d : ℝ) - (P.β0 + d / 2)) / ((P.β0 + d / 2) - d)))) ≤ 1 / 2 := by
    refine le_trans (le_of_eq ?_) hεn
    simp only [Cst]; ring
  obtain ⟨h1, h2, h3⟩ := P.nlbeta_F1_at_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (C0 / L n) 0) κ Cs A0 hd hN n
    hKn hu' hη hA hbn (by linarith) hε'
  exact ⟨h1, h2.trans (le_max_left _ _), h3.trans (le_max_right _ _)⟩

end NlBetaFamily

end MLEJets.NlBeta

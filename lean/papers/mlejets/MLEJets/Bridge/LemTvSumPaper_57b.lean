import MLEJets.Bridge.TvSumUnif_57b

/-!
# `lem:tv-sum` (supp/tool_test.tex), every clause, on `L²(f) ⊕ ℂ^β`

`𝒦 = Λ ∩ {ρ ≤ |k| ≤ K}` (`annIdx d (2π/L) ρ K`, points `lcPt d (2π/L) n = (2π/L)n`), `ũ_k = q_k/‖q_k‖ ∈ L²(f)` (`qL_57b`),
`V ⊂ L²(f) ⊕ ℂ^β` any finite-dimensional subspace containing the `U_k` (for the paper's designs: `VD_57b f σ_ε t`), `g = c + g'`
an unbounded real symbol with `gV₁ ⊂ L²(f)` and `∫g²f < ∞`, `σ_k(g) = ⟨gu_k,u_k⟩ = ∫g|u_k|²f`, `d_k(g)` = `dK_57b`.
The bound on `e_k(g)` is proved from the envelope system (`tv_sum_ek_unif_57b`), not assumed.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.TV57b

open MeasureTheory Set Filter Topology GaussianLean.Taper GaussianLean GaussianLean.R1
open scoped InnerProductSpace ComplexConjugate ENNReal

variable {d : ℕ}

/-- **`lem:tv-sum`.** `χ ∈ C_c^∞` real, `χ ≢ 0`, supported in a cube of side `L`; `C_a, C_b, C_c` depend only on `C_f, M_f, C_*, d, χ`
(and `L`); `f` with `ass:tr-density`(i) (`DensityRatio`); `ρ ≥ max{2R, 2r_L, 1}`; `(m,o)` an envelope system for `g = c+g'` on `𝒦`;
`d_k(g) ≤ ε'm(k)`. (a), (b) (`E_diag` = `EdiagC d C_b ...`), (c) (`E_lat` = `ElatC d C_c ...`), (d) for `η ∈ (0,1]`, with
`τ_R = (∫_{|ζ|>R}(1+|ζ|)^{2M_f+2d}|𝓕χ|²)^{1/2}` (`tauR`); then the lower bound on `κ_Uϖ⁻¹` under `ass:tr-density`(ii) (`SlowVar`);
then the power-envelope clause (`K ≥ 2`) with the orders of `ϑ_a`. -/
theorem lem_tv_sum_paper_57b {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (x₀ : Fin d → ℝ)
    {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube x₀ L) {Cf Mf : ℝ} (hCf : 0 < Cf) (Cs : ℝ) :
    ∃ Ca Cb Cc : ℝ, 0 ≤ Ca ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧
    (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, DensityRatio f Cf Mf →
      ∀ {β : Type} [Fintype β] (V : Submodule ℂ (HS_57b (nuF_57b f) β)) [FiniteDimensional ℂ V] (ρ Kb R : ℝ),
      0 ≤ R → 2 * R ≤ ρ → 2 * (√d * (2 * Real.pi / L)) ≤ ρ → 1 ≤ ρ →
      let kp : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → EuclideanSpace ℝ (Fin d) := fun k => lcPt d (2 * Real.pi / L) k
      let ϖ : ℝ := (2 * Real.pi / L) ^ d
      let τ : ℝ := tauR (angFT (cplx χ)) (2 * Mf + 2 * d) R
      ∀ (r : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℝ) (u : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → Lp ℂ 2 (nuF_57b f))
        (w : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → EuclideanSpace ℂ β) (εW : ℝ), TestVec_57b V r u w εW →
      ∀ (c ε' : ℝ) (g' m o : EuclideanSpace ℝ (Fin d) → ℝ), Measurable g' → Measurable m → Measurable o →
      Integrable (fun ω => (c + g' ω) ^ 2 * f ω) → Adm_57b V (fun ω => c + g' ω) →
      EnvSys (latK d (2 * Real.pi / L) ρ Kb) g' m o Cs →
      (∀ k, dK_57b (fun ω => c + g' ω) (c + g' (kp k)) (u k) (qL_57b f χ (kp k)) ≤ ε' * m (kp k)) →
      -- (a)
      (∀ k, |sigK_57b (fun ω => c + g' ω) (u k) - (c + g' (kp k))| ≤ Ca * (R * o (kp k) + τ * m (kp k)) + ε' * m (kp k)) ∧
      -- (b)
      ϖ * ∑ k, (sigK_57b (fun ω => c + g' ω) (u k) - (c + g' (kp k))) ^ 2 ≤ EdiagC d Cb R τ ε' ρ Kb m o ∧
      -- (c)
      (∫ ω in closedAnnulus ρ Kb, (c + g' ω) ^ 2) - ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb c m o ≤
        ϖ * ∑ k, (c + g' (kp k)) ^ 2 ∧
      -- (d)
      ∀ η : ℝ, 0 < η → η ≤ 1 →
        kappaU εW ‖syn_57b u - syn_57b (fun k => qL_57b f χ (kp k))‖ ‖gramOp_57b fun k => qL_57b f χ (kp k)‖ * ϖ⁻¹ *
          ((1 - η) * ((∫ ω in closedAnnulus ρ Kb, (c + g' ω) ^ 2) - ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb c m o) -
            η⁻¹ * EdiagC d Cb R τ ε' ρ Kb m o) ≤ trSq_57b (symOp_57b V (fun ω => c + g' ω) 0)) ∧
    -- (d), the constant
    (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, DensityRatio f Cf Mf → SlowVar f → ∃ C : ℝ, 0 ≤ C ∧ ∀ η > 0, ∃ ρ₀ : ℝ,
      ∀ ρ Kb : ℝ, ρ₀ ≤ ρ → (annIdx d (2 * Real.pi / L) ρ Kb).Nonempty → ∀ εW εU : ℝ, 0 ≤ εW → 0 ≤ εU →
      (∫ x, χ x ^ 2) / ((2 * Real.pi) ^ d * ⨆ x, χ x ^ 2) * (1 - C * (εU + εW) - η) ≤
        kappaU εW εU ‖gramOp_57b fun k : ↥(annIdx d (2 * Real.pi / L) ρ Kb) => qL_57b f χ (lcPt d (2 * Real.pi / L) k)‖ *
          ((2 * Real.pi / L) ^ d)⁻¹) ∧
    -- power envelopes
    (∀ C₀ : ℝ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (q : ℕ) (B γ : Fin q → ℝ), (∀ a, 0 ≤ γ a ∧ γ a ≤ (d : ℝ) / 2) →
      ∀ (R τ ε' ρ K : ℝ), 1 ≤ ρ → 2 ≤ K →
      EdiagC d Cb R τ ε' ρ K (powM C₀ B γ) (powO C₀ B γ) ≤
        C' * q * ∑ a, B a ^ 2 * (R ^ 2 * varthetaP d (γ a) K + (τ ^ 2 + ε' ^ 2) * bSqP d (γ a) K)) ∧
    (0 < d → ∃ Cϑ : ℝ, ∀ K, varthetaP d ((d : ℝ) / 2) K ≤ Cϑ) ∧
    ∀ γ : ℝ, 0 ≤ γ → γ < (d : ℝ) / 2 → Tendsto (fun K => varthetaP d γ K / bSqP d γ K) atTop (𝓝 0) := by
  obtain ⟨Ca, Cb, Cc, hCa, hCb, hCc, H⟩ := tv_core_57b (d := d) (Mf := Mf) hCf hχ hne Cs L hL
  refine ⟨Ca, Cb, Cc, hCa, hCb, hCc, ?_, fun f hf hii => kappa_asymp_57b hf hχ hne hii x₀ hL hsupp,
    fun C₀ => lem_tv_sum_power Cb C₀ hCb, fun hd => ⟨_, vartheta_bdd_crit hd⟩, fun γ h1 h2 => vartheta_isLittleO h1 h2⟩
  intro f hf β _ V _ ρ Kb R hR hRρ hrρ hρ1 kp ϖ τ r u w εW h c ε' g' m o hgm hmm hom hg2 hA henv hdk
  have hgt : ∀ k, MemLp (mulF_57b (fun ω => c + g' ω) (qL_57b f χ (kp k))) 2 (nuF_57b f) := fun k =>
    mem_qL_57b hf hχ hne (hgm.const_add c) hg2 _
  have hσ : ∀ k, |sigK_57b (fun ω => c + g' ω) (u k) - (c + g' (kp k))| ≤
      ekC f χ (fun ω => c + g' ω) (kp k) + ε' * m (kp k) := fun k => by
    have h1 := sigK_sub_le_57b (c + g' (kp k)) (h.uunit k) (mem_testU_57b h hA k) (hgt k)
    have h2 := eK_qL_57b hf hχ hne (fun ω => c + g' ω) (kp k)
    rw [h2] at h1
    linarith [hdk k]
  obtain ⟨ha, hBC⟩ := H f hf ρ Kb R hR hRρ hrρ hρ1 c ε' g' m o hgm hmm hom henv
    (fun k => sigK_57b (fun ω => c + g' ω) (u k)) hσ
  refine ⟨ha, hBC.diag, hBC.lat, fun η hη hη1 => ?_⟩
  have hg := (lem_tv_generic_paper_57b h (fun k => qL_57b f χ (kp k)) (fun k => norm_qL_57b hf hχ hne _)).2
    (fun ω => c + g' ω) hA hgt (fun k => c + g' (kp k))
  refine le_trans ?_ (hg.2 η hη hη1)
  have hϖ : 0 < ϖ := by positivity
  have hκ : 0 ≤ kappaU εW ‖syn_57b u - syn_57b (fun k => qL_57b f χ (kp k))‖ ‖gramOp_57b fun k => qL_57b f χ (kp k)‖ := by
    unfold kappaU; positivity
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  rw [inv_mul_le_iff₀ hϖ]
  have h1 := mul_le_mul_of_nonneg_left hBC.lat (by linarith : 0 ≤ 1 - η)
  have h2 := mul_le_mul_of_nonneg_left hBC.diag (inv_nonneg.2 hη.le)
  refine le_trans (sub_le_sub h1 h2) (le_of_eq ?_)
  ring

end MLEJets.TV57b

#print axioms MLEJets.TV57b.lem_tv_sum_paper_57b

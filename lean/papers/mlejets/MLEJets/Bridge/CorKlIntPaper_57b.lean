import MLEJets.Bridge.TvSumUnif_57b
import MLEJets.Bridge.LemKlMainPaper_57b

/-!
# `cor:kl-int` (supp/tool_kl.tex) on `L²(f₀) ⊕ ℂ^β` and for the paper's designs

* `kl_int_57b`: any finite-dimensional `V ⊂ L²(f₀) ⊕ ℂ^β`, any `R = (c_p+g_p) ⊕ r_n` with `r_pV₁ ⊂ L²(f₀)`, `∫r_p²f₀ < ∞`;
* **`cor_kl_int_paper_57b`**: `P_p` with `∫f_p²/f₀ < ∞`, `V = span{v_k}`, `r_p = f_p/f₀-1`; the constant; `ϖ#𝒦 ≤ CK^d`.

The test vectors of Constructions 2, 3, 4 enter through their structure (`TestVec_57b`: unit vectors `U_k = (r_k^{1/2}u_k,w_k) ∈ V`,
`ε_W`), the model `ũ_k = q_k/‖q_k‖` (`qL_57b`) and `ε_U = ‖U-Ũ‖_op`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.TV57b

open MeasureTheory Set Filter Topology GaussianLean.Taper GaussianLean GaussianLean.R1
open scoped InnerProductSpace ComplexConjugate ENNReal

variable {d : ℕ}

/-- `cor:kl-int` for a general `V`; the constants are uniform in `f₀` (`C_f`, `M_f`), `V`, the test vectors and `p`. -/
theorem kl_int_57b {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    {L : ℝ} (hL : 0 < L) {Cf Mf : ℝ} (hCf : 0 < Cf) (Cs : ℝ) :
    ∃ Cb Cc : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ f₀ : EuclideanSpace ℝ (Fin d) → ℝ, DensityRatio f₀ Cf Mf →
      ∀ {β : Type} [Fintype β] (V : Submodule ℂ (HS_57b (nuF_57b f₀) β)) [FiniteDimensional ℂ V] (ρ Kb R : ℝ),
      0 ≤ R → 2 * R ≤ ρ → 2 * (√d * (2 * Real.pi / L)) ≤ ρ → 1 ≤ ρ →
      let kp : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → EuclideanSpace ℝ (Fin d) := fun k => lcPt d (2 * Real.pi / L) k
      let ϖ : ℝ := (2 * Real.pi / L) ^ d
      let τ : ℝ := tauR (angFT (cplx χ)) (2 * Mf + 2 * d) R
      ∀ (r : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℝ) (u : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → Lp ℂ 2 (nuF_57b f₀))
        (w : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → EuclideanSpace ℂ β) (εW : ℝ), TestVec_57b V r u w εW →
      ∀ (cp rn ε' : ℝ) (gp m o : EuclideanSpace ℝ (Fin d) → ℝ), Measurable gp → Measurable m → Measurable o →
      Integrable (fun ω => (cp + gp ω) ^ 2 * f₀ ω) → Adm_57b V (fun ω => cp + gp ω) →
      EnvSys (latK d (2 * Real.pi / L) ρ Kb) gp m o Cs →
      (∀ k, dK_57b gp (gp (kp k)) (u k) (qL_57b f₀ χ (kp k)) ≤ ε' * m (kp k)) →
      let κU := kappaU εW ‖syn_57b u - syn_57b (fun k => qL_57b f₀ χ (kp k))‖ ‖gramOp_57b fun k => qL_57b f₀ χ (kp k)‖
      let Elat := ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb cp m o
      let Ediag := EdiagC d Cb R τ ε' ρ Kb m o
      0 ≤ Ediag ∧ (κU ≤ 1 ∨ Fintype.card ↥(annIdx d (2 * Real.pi / L) ρ Kb) = 0) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 →
        (1 + εW ^ 2) ^ 2 * κU * ϖ⁻¹ * ((1 - η) / (1 + εW ^ 2) ^ 2 * ((∫ ω in closedAnnulus ρ Kb, (cp + gp ω) ^ 2) - Elat) -
          2 / η * Ediag - 2 / η * εW ^ 4 * (ϖ * Fintype.card ↥(annIdx d (2 * Real.pi / L) ρ Kb)) * rn ^ 2) ≤
        trSq_57b (symOp_57b V (fun ω => cp + gp ω) rn) := by
  obtain ⟨_, Cb, Cc, _, hCb, hCc, H⟩ := tv_core_57b (d := d) (Mf := Mf) hCf hχ hne Cs L hL
  refine ⟨Cb, Cc, hCb, hCc, ?_⟩
  intro f₀ hf β _ V _ ρ Kb R hR hRρ hrρ hρ1 kp ϖ τ r u w εW h cp rn ε' gp m o hgm hmm hom hg2 hA henv hdk κU Elat Ediag
  have hϖ : 0 < ϖ := by positivity
  have hgt : ∀ k, MemLp (mulF_57b (fun ω => cp + gp ω) (qL_57b f₀ χ (kp k))) 2 (nuF_57b f₀) := fun k =>
    mem_qL_57b hf hχ hne (hgm.const_add cp) hg2 _
  have hAg : Adm_57b V gp := by
    have := hA.sub (adm_const_57b (V := V) cp)
    simpa only [add_sub_cancel_left] using this
  have hdk' : ∀ k, dK_57b (fun ω => cp + gp ω) (cp + gp (kp k)) (u k) (qL_57b f₀ χ (kp k)) ≤ ε' * m (kp k) := fun k => by
    refine le_trans (le_of_eq ?_) (hdk k)
    unfold dK_57b
    simp only [add_sub_add_left_eq_sub]
  have hσ : ∀ k, |sigK_57b (fun ω => cp + gp ω) (u k) - (cp + gp (kp k))| ≤
      ekC f₀ χ (fun ω => cp + gp ω) (kp k) + ε' * m (kp k) := fun k => by
    have h1 := sigK_sub_le_57b (cp + gp (kp k)) (h.uunit k) (mem_testU_57b h hA k) (hgt k)
    have h2 := eK_qL_57b hf hχ hne (fun ω => cp + gp ω) (kp k)
    rw [h2] at h1
    linarith [hdk' k]
  obtain ⟨-, hBC⟩ := H f₀ hf ρ Kb R hR hRρ hrρ hρ1 cp ε' gp m o hgm hmm hom henv
    (fun k => sigK_57b (fun ω => cp + gp ω) (u k)) hσ
  set A := √‖gramOp_57b fun k => qL_57b f₀ χ (kp k)‖ + ‖syn_57b u - syn_57b (fun k => qL_57b f₀ χ (kp k))‖ + εW with hAdef
  have hεW := h.εW_nonneg
  have hκ : (1 + εW ^ 2) ^ 2 * κU = (A ^ 2)⁻¹ := by
    show (1 + εW ^ 2) ^ 2 * kappaU εW _ _ = _
    unfold kappaU
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  refine ⟨?_, ?_, fun η hη hη1 => ?_⟩
  · exact mul_nonneg hCb (integral_nonneg fun ω => by positivity)
  · rcases isEmpty_or_nonempty ↥(annIdx d (2 * Real.pi / L) ρ Kb) with hK | ⟨⟨k0⟩⟩
    · exact Or.inr Fintype.card_eq_zero
    · refine Or.inl ?_
      have h1 : 1 ≤ ‖syn_57b fun k => qL_57b f₀ χ (kp k)‖ := by
        classical
        have h2 := (syn_57b fun k => qL_57b f₀ χ (kp k)).le_opNorm (EuclideanSpace.single k0 1)
        rw [syn_apply_57b, Finset.sum_eq_single k0 (fun l _ hl => by simp [hl]) (by simp)] at h2
        simpa [norm_qL_57b hf hχ hne] using h2
      have h3 : 1 ≤ A := by
        have := norm_nonneg (syn_57b u - syn_57b (fun k => qL_57b f₀ χ (kp k)))
        rw [hAdef, sqrt_gramOp_57b]; linarith
      show ((1 + εW ^ 2) ^ 2)⁻¹ * (A ^ 2)⁻¹ ≤ 1
      have h5 : ((1 + εW ^ 2) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg εW]))
      have h6 : (A ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h3)
      exact (mul_le_of_le_one_right (by positivity) h6).trans h5
  · have hb := kl_b_57b h hAg cp rn (Or.inl (h.gram_le fun k => qL_57b f₀ χ (kp k))) (fun k => gp (kp k)) hη hη1
    refine le_trans ?_ hb
    rw [hκ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_mul_le_iff₀ hϖ]
    have hη' : 0 ≤ 1 - η := by linarith
    have h1 := mul_le_mul_of_nonneg_left hBC.lat (by positivity : 0 ≤ (1 - η) / (1 + εW ^ 2) ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hBC.diag (by positivity : 0 ≤ 2 / η)
    have e : ∀ k, sigK_57b gp (u k) - gp (kp k) = sigK_57b (fun ω => cp + gp ω) (u k) - (cp + gp (kp k)) := fun k => by
      rw [sigK_add_const_57b (h.uunit k) (mem_testU_57b h hAg k)]; ring
    simp only [e]
    refine le_trans (sub_le_sub_right (sub_le_sub h1 h2) _) (le_of_eq ?_)
    ring

/-- **`cor:kl-int`** for `P_p = N(0, Σ[f_p]+σ_ε²(p)I)`, `∫f_p²/f₀ < ∞`, `n` locations (`s = σ_ε`; `s = 0`: no noise), `f₀` with
`ass:tr-density`(i); `C_b, C_c` depend only on `C_f, M_f, C_*, d, χ`. Conjuncts: the bound for every `η ∈ (0,1]`, with
`κ_U = (1+ε_W²)⁻²(‖G̃‖^{1/2}+ε_U+ε_W)⁻²` (`kappaU`); the bound on `(1+ε_W²)²κ_Uϖ⁻¹` under `ass:tr-density`(ii); `ϖ#𝒦 ≤ CK^d`. -/
theorem cor_kl_int_paper_57b {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (x₀ : Fin d → ℝ)
    {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube x₀ L) {Cf Mf : ℝ} (hCf : 0 < Cf) (Cs : ℝ) :
    ∃ Cb Cc : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧
    (∀ f₀ : EuclideanSpace ℝ (Fin d) → ℝ, DensityRatio f₀ Cf Mf → Integrable f₀ → (∀ ω, f₀ (-ω) = f₀ ω) →
      ∀ {n : ℕ} (t : Fin n → EuclideanSpace ℝ (Fin d)) (s sp : ℝ), (s = 0 → sp = 0) → (s ≠ 0 ∨ Function.Injective t) →
      ∀ fp : EuclideanSpace ℝ (Fin d) → ℝ, DensP_57b f₀ fp → ∀ (ρ Kb R : ℝ),
      0 ≤ R → 2 * R ≤ ρ → 2 * (√d * (2 * Real.pi / L)) ≤ ρ → 1 ≤ ρ →
      let kp : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → EuclideanSpace ℝ (Fin d) := fun k => lcPt d (2 * Real.pi / L) k
      let ϖ : ℝ := (2 * Real.pi / L) ^ d
      let τ : ℝ := tauR (angFT (cplx χ)) (2 * Mf + 2 * d) R
      ∀ (r : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℝ) (u : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → Lp ℂ 2 (nuF_57b f₀))
        (w : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → EuclideanSpace ℂ (Fin n)) (εW : ℝ),
        TestVec_57b (VD_57b f₀ s t) r u w εW →
      ∀ (cp ε' : ℝ) (gp m o : EuclideanSpace ℝ (Fin d) → ℝ), (∀ ω, rP_57b f₀ fp ω = cp + gp ω) → Measurable m → Measurable o →
      EnvSys (latK d (2 * Real.pi / L) ρ Kb) gp m o Cs →
      (∀ k, dK_57b gp (gp (kp k)) (u k) (qL_57b f₀ χ (kp k)) ≤ ε' * m (kp k)) →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
        (1 + εW ^ 2) ^ 2 *
          kappaU εW ‖syn_57b u - syn_57b (fun k => qL_57b f₀ χ (kp k))‖ ‖gramOp_57b fun k => qL_57b f₀ χ (kp k)‖ * ϖ⁻¹ *
          ((1 - η) / (1 + εW ^ 2) ^ 2 *
            ((∫ ω in closedAnnulus ρ Kb, rP_57b f₀ fp ω ^ 2) - ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb cp m o) -
          2 / η * EdiagC d Cb R τ ε' ρ Kb m o -
          2 / η * εW ^ 4 * (ϖ * Fintype.card ↥(annIdx d (2 * Real.pi / L) ρ Kb)) * rN_57b s sp ^ 2) ≤
        trSq_57b (symOp_57b (VD_57b f₀ s t) (rP_57b f₀ fp) (rN_57b s sp))) ∧
    (∀ f₀ : EuclideanSpace ℝ (Fin d) → ℝ, DensityRatio f₀ Cf Mf → SlowVar f₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ η > 0, ∃ ρ₀ : ℝ,
      ∀ ρ Kb : ℝ, ρ₀ ≤ ρ → (annIdx d (2 * Real.pi / L) ρ Kb).Nonempty → ∀ εW εU : ℝ, 0 ≤ εW → 0 ≤ εU →
      (∫ x, χ x ^ 2) / ((2 * Real.pi) ^ d * ⨆ x, χ x ^ 2) * (1 - C * (εU + εW) - η) ≤ (1 + εW ^ 2) ^ 2 *
        kappaU εW εU ‖gramOp_57b fun k : ↥(annIdx d (2 * Real.pi / L) ρ Kb) => qL_57b f₀ χ (lcPt d (2 * Real.pi / L) k)‖ *
          ((2 * Real.pi / L) ^ d)⁻¹) ∧
    ∃ C : ℝ, ∀ ρ Kb : ℝ, 2 * (√d * (2 * Real.pi / L)) ≤ ρ → 0 ≤ Kb →
      (2 * Real.pi / L) ^ d * Fintype.card ↥(annIdx d (2 * Real.pi / L) ρ Kb) ≤ C * Kb ^ d := by
  obtain ⟨Cb, Cc, hCb, hCc, H⟩ := kl_int_57b (Mf := Mf) hχ hne hL hCf Cs
  refine ⟨Cb, Cc, hCb, hCc, ?_, ?_, 2 ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1), ?_⟩
  · intro f₀ hf hI hev n t s sp hs hst fp hp ρ Kb R hR hRρ hrρ hρ1 kp ϖ τ r u w εW h cp ε' gp m o hcg hmm hom henv hdk η hη hη1
    obtain ⟨hrm, -, hr2⟩ := hp.rP_facts hI hf.pos hev hf.meas
    have er : rP_57b f₀ fp = fun ω => cp + gp ω := funext hcg
    have hA := adm_design_57b (s := s) (t := t) hI hf.pos hf.meas hrm hr2
    have hgm : Measurable gp := by
      have : gp = fun ω => rP_57b f₀ fp ω - cp := funext fun ω => by rw [hcg]; ring
      rw [this]; exact hrm.sub_const _
    rw [er] at hA hr2 ⊢
    exact (H f₀ hf (VD_57b f₀ s t) ρ Kb R hR hRρ hrρ hρ1 r u w εW h cp (rN_57b s sp) ε' gp m o hgm hmm hom hr2 hA henv hdk).2.2
      η hη hη1
  · intro f₀ hf hii
    obtain ⟨C, hC, h⟩ := kappa_asymp_57b hf hχ hne hii x₀ hL hsupp
    refine ⟨C, hC, fun η hη => ?_⟩
    obtain ⟨ρ₀, h⟩ := h η hη
    refine ⟨ρ₀, fun ρ Kb h1 h2 εW εU h3 h4 => (h ρ Kb h1 h2 εW εU h3 h4).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_mul_of_one_le_left (by unfold kappaU; positivity) (one_le_pow₀ (by nlinarith [sq_nonneg εW]))
  · intro ρ Kb hρ hK
    rw [Fintype.card_coe]
    refine (card_latK_le' hL hρ hK).trans (le_of_eq ?_)
    rw [mul_pow]; ring

end MLEJets.TV57b

#print axioms MLEJets.TV57b.cor_kl_int_paper_57b

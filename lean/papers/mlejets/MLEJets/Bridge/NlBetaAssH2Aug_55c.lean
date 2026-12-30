import MLEJets.Bridge.SemiparIvAss_53l
import MLEJets.Bridge.NlBetaAssH2_53o

/-!
# the extended package `NlBetaAssH2_53o` for the augmented family (`lem:semiaug`)

Paper: `supp/semipar.tex`, `lem:semiaug`: if the working family satisfies `ass:scorebounds` with nuisance order `γ'`, so
does the augmented family `f_{ϑ,η}(1+th_⋆)`, with nuisance `(η,t)`, on `Θ' × H' × (−δ,1+δ)`:
`∂_t log f = h_⋆/(1+th_⋆)`, `∂²_t log f = −h_⋆²/(1+th_⋆)²`, and the mixed derivatives in `(ϑ,t)`, `(η,t)` vanish.

* `augDη_55c`: the nuisance score `(∂_ηℓ, h_⋆/(1+th_⋆))` of the augmented family;
* **`NlBetaAssH2_53o.aug_55c`**: `NlBetaAssH2_53o` for `P.aug_52o hs hγ t₀ ht₀`, every reference `t₀ ∈ [0,1]`. The only
  conditions on `h_⋆` are those of the Setting: `HStar d γ'` and `|∇_ω h_⋆| ≤ C_g w_{γ'} w₁`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.Bridge.SemiparGrid52e (augJ augP augL augSet augP_J augL_J augJ_mem_augSet augSet_open
  opNorm_augP_le opNorm_augL_le norm_augP_le norm_augL_le)

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) {γ' : ℝ} (hs : HStar d γ') (hγ : 0 ≤ γ') (t0 : ℝ)
  (ht0 : t0 ∈ Icc (0 : ℝ) 1)

/-- The nuisance score of the augmented family: `(∂_ηℓ, h_⋆/(1+th_⋆))`. -/
def augDη_55c (Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ))
    (θ : Fin q → ℝ) (e : P2Vec (r + 1)) (ω : EuclideanSpace ℝ (Fin d)) : P2Vec (r + 1) →L[ℝ] ℝ :=
  (Dηℓ θ (augP e) ω).comp augP + (hs.h ω / (1 + augL e * hs.h ω)) • augL

variable {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)} {c C : ℝ}

/-- `t ↦ h/(1+th)` has derivative `−(h/(1+th))²`. -/
lemma hasDerivAt_ratio_55c (a t : ℝ) (hp : 1 + t * a ≠ 0) :
    HasDerivAt (fun s : ℝ => a / (1 + s * a)) (-(a / (1 + t * a)) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + s * a) a t := by
    simpa using ((hasDerivAt_id t).mul_const a).const_add 1
  have h2 := (hasDerivAt_const t a).div h1 hp
  refine h2.congr_deriv ?_
  field_simp
  ring

set_option maxHeartbeats 2000000 in
/-- **`lem:semiaug` for the extended package** (`ass:nlbeta` + `ass:scorebounds` on `Θ' × H'`): `NlBetaAssH2_53o` for the
working family gives it for the augmented family, on `H × [0,1] ⊆ H' × (−δ,1+δ)`, for every reference `t₀ ∈ [0,1]`. -/
theorem NlBetaAssH2_53o.aug_55c (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C) {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹)) :
    (P.aug_52o hs hγ t0 ht0).NlBetaAssH2_53o Θ Θ' (augSet H (Icc (0 : ℝ) 1))
      (augSet H' (Ioo (-hs.δ) (1 + hs.δ))) βlo βhi γ γ' (augD2ℓ_52o D2ℓ) (augDη_55c hs Dηℓ) (c * (hs.m0 / 2))
      (C * (1 + 2 * hs.C) + 4 * (Cg + hs.C + hs.C ^ 2 / hs.m0) / hs.m0) := by
  have hC0 : 0 ≤ C := h.base.C_nonneg_52m
  have hCs := hs.C_nonneg
  have hm := hs.m0_pos
  set Cg' : ℝ := Cg + hs.C + hs.C ^ 2 / hs.m0 with hCg'
  have hq : 0 ≤ hs.C ^ 2 / hs.m0 := by positivity
  have hCgle : Cg ≤ Cg' := by linarith
  set ρ : ℝ := 2 * hs.C / hs.m0 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set C' : ℝ := C * (1 + 2 * hs.C) + 4 * Cg' / hs.m0 with hC'
  have hsplit : 4 * Cg' / hs.m0 = 4 * Cg / hs.m0 + 2 * ρ + ρ ^ 2 := by
    rw [hCg', hρ]; field_simp; ring
  have h4 : 0 ≤ 4 * Cg / hs.m0 := by positivity
  have hCC : C ≤ C * (1 + 2 * hs.C) := by nlinarith
  have hCC' : C ≤ C' := by nlinarith [sq_nonneg ρ]
  have hCρ : C + ρ ≤ C' := by nlinarith [sq_nonneg ρ]
  have hCρ2 : C + ρ ^ 2 ≤ C' := by nlinarith [sq_nonneg ρ]
  have hw0 : ∀ ω : EuclideanSpace ℝ (Fin d), 0 ≤ GaussianLean.R1.wP γ' ω := fun ω => by
    unfold GaussianLean.R1.wP; positivity
  have hw1 : ∀ ω : EuclideanSpace ℝ (Fin d), GaussianLean.R1.wP γ' ω ≤ 1 := fun ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have hrat : ∀ e ∈ augSet H' (Ioo (-hs.δ) (1 + hs.δ)), ∀ ω : EuclideanSpace ℝ (Fin d),
      |hs.h ω / (1 + augL e * hs.h ω)| ≤ ρ * GaussianLean.R1.wP γ' ω := fun e he ω => by
    have := hs.ratio_le hγ he.2 ω
    rwa [← wP_eq_wN γ' ω] at this
  have hpos : ∀ e ∈ augSet H' (Ioo (-hs.δ) (1 + hs.δ)), ∀ ω : EuclideanSpace ℝ (Fin d),
      0 < 1 + augL e * hs.h ω := fun e he ω => hs.one_add_pos hγ he.2 ω
  refine
    { base := NlBetaAss_52m.aug_53l P hs hγ t0 ht0 h.base (hCg.trans hCgle) fun ω => ?_
      isOpenH := augSet_open h.isOpenH isOpen_Ioo
      jointD := ?_
      etaD_le := ?_
      etaMixed := ?_
      etaEta := ?_
      contD := ?_
      contDη := ?_ }
  · obtain ⟨G, hG, hGb⟩ := hg ω
    exact ⟨G, hG, hGb.trans (mul_le_mul_of_nonneg_right hCgle (mul_nonneg (hw0 ω) (by positivity)))⟩
  · intro θ hθ e he ω
    have h1 := h.jointD θ hθ (augP e) he.1 ω
    have hm1 : HasFDerivAt (fun z : (Fin q → ℝ) × P2Vec (r + 1) => (z.1, augP z.2))
        ((ContinuousLinearMap.fst ℝ (Fin q → ℝ) (P2Vec (r + 1))).prod
          ((augP : P2Vec (r + 1) →L[ℝ] P2Vec r).comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) (P2Vec (r + 1)))))
        (θ, e) :=
      hasFDerivAt_fst.prodMk ((augP : P2Vec (r + 1) →L[ℝ] P2Vec r).hasFDerivAt.comp (θ, e) hasFDerivAt_snd)
    have h2 := HasFDerivAt.comp (θ, e) (g := fun z : (Fin q → ℝ) × P2Vec r => P.ℓ z.1 z.2 ω) h1 hm1
    have hlin : HasFDerivAt (fun z : (Fin q → ℝ) × P2Vec (r + 1) => 1 + augL z.2 * hs.h ω)
        (hs.h ω • ((augL : P2Vec (r + 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.snd ℝ (Fin q → ℝ) (P2Vec (r + 1))))) (θ, e) := by
      have h3 := (((augL : P2Vec (r + 1) →L[ℝ] ℝ).hasFDerivAt.comp (θ, e)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin q → ℝ) (F := P2Vec (r + 1)))).mul_const (hs.h ω)).const_add 1
      exact h3
    have hlog := (Real.hasDerivAt_log (hpos e he ω).ne').comp_hasFDerivAt (θ, e) hlin
    refine (h2.add hlog).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    show (P.Dℓ θ (augP e) ω) v.1 + (Dηℓ θ (augP e) ω) (augP v.2) +
        (1 + augL e * hs.h ω)⁻¹ * (hs.h ω * augL v.2) =
      (P.Dℓ θ (augP e) ω) v.1 + ((Dηℓ θ (augP e) ω) (augP v.2) +
        hs.h ω / (1 + augL e * hs.h ω) * augL v.2)
    rw [div_eq_mul_inv]; ring
  · intro θ hθ e he ω
    calc ‖augDη_55c hs Dηℓ θ e ω‖
        ≤ ‖(Dηℓ θ (augP e) ω).comp augP‖ +
          ‖(hs.h ω / (1 + augL e * hs.h ω)) • (augL : P2Vec (r + 1) →L[ℝ] ℝ)‖ := norm_add_le _ _
      _ ≤ ‖Dηℓ θ (augP e) ω‖ * 1 + |hs.h ω / (1 + augL e * hs.h ω)| * 1 := by
          refine add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left opNorm_augP_le (norm_nonneg _))) ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left opNorm_augL_le (abs_nonneg _)
      _ ≤ C * GaussianLean.R1.wP γ' ω + ρ * GaussianLean.R1.wP γ' ω := by
          rw [mul_one, mul_one]; exact add_le_add (h.etaD_le θ hθ _ he.1 ω) (hrat e he ω)
      _ = (C + ρ) * GaussianLean.R1.wP γ' ω := by ring
      _ ≤ C' * GaussianLean.R1.wP γ' ω := mul_le_mul_of_nonneg_right hCρ (hw0 ω)
  · intro θ hθ e he ω a
    obtain ⟨G, hG, hGb⟩ := h.etaMixed θ hθ (augP e) he.1 ω a
    refine ⟨G.comp augP, HasFDerivAt.comp e hG (augP : P2Vec (r + 1) →L[ℝ] P2Vec r).hasFDerivAt, ?_⟩
    calc ‖G.comp (augP : P2Vec (r + 1) →L[ℝ] P2Vec r)‖ ≤ ‖G‖ * 1 := (G.opNorm_comp_le augP).trans
          (mul_le_mul_of_nonneg_left opNorm_augP_le (norm_nonneg _))
      _ ≤ C * GaussianLean.R1.wP γ' ω := by rw [mul_one]; exact hGb
      _ ≤ C' * GaussianLean.R1.wP γ' ω := mul_le_mul_of_nonneg_right hCC' (hw0 ω)
  · intro θ hθ e he ω
    obtain ⟨G, hG, hGb⟩ := h.etaEta θ hθ (augP e) he.1 ω
    set R : (P2Vec r →L[ℝ] ℝ) →L[ℝ] (P2Vec (r + 1) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (P2Vec (r + 1)) (P2Vec r) ℝ).flip augP with hR
    have h1 : HasFDerivAt (fun e' : P2Vec (r + 1) => (Dηℓ θ (augP e') ω).comp (augP : P2Vec (r + 1) →L[ℝ] P2Vec r))
        (R.comp (G.comp augP)) e :=
      R.hasFDerivAt.comp e (HasFDerivAt.comp e hG (augP : P2Vec (r + 1) →L[ℝ] P2Vec r).hasFDerivAt)
    have h2 : HasFDerivAt (fun e' : P2Vec (r + 1) => hs.h ω / (1 + augL e' * hs.h ω))
        ((-(hs.h ω / (1 + augL e * hs.h ω)) ^ 2) • (augL : P2Vec (r + 1) →L[ℝ] ℝ)) e :=
      (hasDerivAt_ratio_55c (hs.h ω) (augL e) (hpos e he ω).ne').comp_hasFDerivAt e
        (augL : P2Vec (r + 1) →L[ℝ] ℝ).hasFDerivAt
    have h3 := h2.smul_const (augL : P2Vec (r + 1) →L[ℝ] ℝ)
    refine ⟨_, h1.add h3, ?_⟩
    have hsq : (hs.h ω / (1 + augL e * hs.h ω)) ^ 2 ≤ ρ ^ 2 * GaussianLean.R1.wP γ' ω := by
      have hr := hrat e he ω
      rw [← sq_abs]
      calc |hs.h ω / (1 + augL e * hs.h ω)| ^ 2 ≤ (ρ * GaussianLean.R1.wP γ' ω) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hr 2
        _ = ρ ^ 2 * GaussianLean.R1.wP γ' ω * GaussianLean.R1.wP γ' ω := by ring
        _ ≤ ρ ^ 2 * GaussianLean.R1.wP γ' ω * 1 :=
            mul_le_mul_of_nonneg_left (hw1 ω) (mul_nonneg (sq_nonneg _) (hw0 ω))
        _ = _ := mul_one _
    have e1 : ‖R.comp (G.comp (augP : P2Vec (r + 1) →L[ℝ] P2Vec r))‖ ≤ C * GaussianLean.R1.wP γ' ω := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (hw0 ω)) fun v => ?_
      have e0 : (R.comp (G.comp (augP : P2Vec (r + 1) →L[ℝ] P2Vec r))) v =
          (G (augP v)).comp (augP : P2Vec (r + 1) →L[ℝ] P2Vec r) := rfl
      rw [e0]
      calc _ ≤ ‖G (augP v)‖ * 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left opNorm_augP_le (norm_nonneg _))
        _ ≤ ‖G‖ * ‖augP v‖ := by rw [mul_one]; exact G.le_opNorm _
        _ ≤ C * GaussianLean.R1.wP γ' ω * ‖v‖ :=
            mul_le_mul hGb (norm_augP_le v) (norm_nonneg _) (mul_nonneg hC0 (hw0 ω))
    have e2 : ‖((-(hs.h ω / (1 + augL e * hs.h ω)) ^ 2) • (augL : P2Vec (r + 1) →L[ℝ] ℝ)).smulRight
        (augL : P2Vec (r + 1) →L[ℝ] ℝ)‖ ≤ ρ ^ 2 * GaussianLean.R1.wP γ' ω := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (sq_nonneg _)]
      have hn := opNorm_augL_le (r := r)
      calc (hs.h ω / (1 + augL e * hs.h ω)) ^ 2 * ‖(augL : P2Vec (r + 1) →L[ℝ] ℝ)‖ *
            ‖(augL : P2Vec (r + 1) →L[ℝ] ℝ)‖ ≤ (hs.h ω / (1 + augL e * hs.h ω)) ^ 2 * 1 * 1 := by
            gcongr
        _ ≤ _ := by rw [mul_one, mul_one]; exact hsq
    have e3 := norm_add_le (R.comp (G.comp (augP : P2Vec (r + 1) →L[ℝ] P2Vec r)))
      (((-(hs.h ω / (1 + augL e * hs.h ω)) ^ 2) • (augL : P2Vec (r + 1) →L[ℝ] ℝ)).smulRight
        (augL : P2Vec (r + 1) →L[ℝ] ℝ))
    have e4 : C * GaussianLean.R1.wP γ' ω + ρ ^ 2 * GaussianLean.R1.wP γ' ω ≤ C' * GaussianLean.R1.wP γ' ω := by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right hCρ2 (hw0 ω)
    exact (e3.trans (add_le_add e1 e2)).trans e4
  · intro ω
    have hc : Continuous fun z : (Fin q → ℝ) × P2Vec (r + 1) => (z.1, augP z.2) :=
      continuous_fst.prodMk ((augP : P2Vec (r + 1) →L[ℝ] P2Vec r).continuous.comp continuous_snd)
    exact (h.contD ω).comp hc.continuousOn fun z hz => ⟨hz.1, hz.2.1⟩
  · intro ω
    have hc : Continuous fun z : (Fin q → ℝ) × P2Vec (r + 1) => (z.1, augP z.2) :=
      continuous_fst.prodMk ((augP : P2Vec (r + 1) →L[ℝ] P2Vec r).continuous.comp continuous_snd)
    have h1 : ContinuousOn (fun z : (Fin q → ℝ) × P2Vec (r + 1) => Dηℓ z.1 (augP z.2) ω)
        (Θ' ×ˢ augSet H' (Ioo (-hs.δ) (1 + hs.δ))) :=
      (h.contDη ω).comp hc.continuousOn fun z hz => ⟨hz.1, hz.2.1⟩
    have hL : Continuous fun z : (Fin q → ℝ) × P2Vec (r + 1) => 1 + augL z.2 * hs.h ω :=
      continuous_const.add (((augL : P2Vec (r + 1) →L[ℝ] ℝ).continuous.comp continuous_snd).mul continuous_const)
    have h2 : ContinuousOn (fun z : (Fin q → ℝ) × P2Vec (r + 1) => hs.h ω / (1 + augL z.2 * hs.h ω))
        (Θ' ×ˢ augSet H' (Ioo (-hs.δ) (1 + hs.δ))) :=
      continuousOn_const.div hL.continuousOn fun z hz => (hpos z.2 hz.2 ω).ne'
    exact (h1.clm_comp continuousOn_const).add (h2.smul continuousOn_const)

end NlBetaFamily

end MLEJets.NlBeta

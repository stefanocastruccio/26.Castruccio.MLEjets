import MLEJets.Bridge.MaternNlBetaFamily_52t
import MLEJets.Bridge.MaternNlBetaNuis_52t
import MLEJets.NlBetaNondegBand

/-!
# `ass:nlbeta` for Matérn with the range as a jet coordinate (`d ≥ 4`): the existing assumption forms and the bundle

Paper: `supp/part2.tex` l.540–566 (`ass:nlbeta` and its Matérn verification for `d ≥ 4`).

* **`MaternOn_52t.assNlBetaNondeg_52t`**: `AssNlBetaNondeg (closedAnnulus 1 ·) P.phiK` (the `hND` input of
  `NlBetaFamily.hnd_of_nondeg` / `nlbeta_infoConcl_paper`) for every `P` that is the Matérn `(τ, a, β)` family on an
  open set (`MaternOn_52t`), `d ≥ 4`;
* **`matern_assNlBetaIdent_52t`**: `AssNlBetaIdent` (`ass:nlbeta`(iv) in the form of `MLEJets/NlBetaNondeg.lean`) for
  the Matérn ratio `f_ϑ/f_{ϑ₀}` with `Q^{(K)} = QK`;
* **`thm_part2_nlbeta_matern_d4_52t`**: the bundle of all round-52t results (statements verbatim, `type_of%`),
  including `D2cont` and the inert-nuisance fields (`MaternNlBetaNuis_52t`).

Note (Lean side, not the paper): the general `prop:nlbeta`(a) assembly `nlbeta_infoConcl_paper` /
`hnd_of_nondeg` also asks `hφlow : ∫_{1≤|ω|≤K}φ_{K,b}² ≥ c_φK^d` for EVERY coordinate `b`, i.e. it is written for jets
whose scores all have order `K^d` (the `(τ, β)` jet). For the range score `s_a ≍ (1+|ω|)^{-2}` in `d ≥ 4` this fails
(`∫s_a² ≍ log K` for `d = 4`, `K^{d-4}` for `d ≥ 5`); the paper's proof of (a) uses
`B(v) = (v'_τ² + v_β²)K'^d + Σₐvₐ²bₐ(K')²` (l.588). So `prop:nlbeta`(a) for the `(τ, a, β)` jet needs a version of
`hnd_of_nondeg` with the weights `bₐ(K')²`; `ass:nlbeta`(ii) as proved here (`gram_52t`, `assNlBetaNondeg_52t`) is the
right input for it.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.MaternNlBetaR52t

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1 MLEJets.NlBeta GaussianLean.Skeleton

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`ass:nlbeta`(ii) in the form `AssNlBetaNondeg`** for the Matérn `(τ, a, β)` family, `d ≥ 4`. -/
theorem MaternOn_52t.assNlBetaNondeg_52t {r : ℕ} {P : NlBetaFamily 3 r d} {Θ' : Set (Fin 3 → ℝ)}
    (h : MaternOn_52t P Θ') (hd : 4 ≤ d) (hβ0 : 0 < P.β0) :
    AssNlBetaNondeg (fun Kf => (closedAnnulus 1 Kf : Set E)) P.phiK := by
  obtain ⟨c, hc, hev⟩ := h.gram_52t hd hβ0
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 hev
  exact ⟨c, K0, hc, fun K hK y => hK0 K hK y⟩

/-- **`ass:nlbeta`(iv) in the form `AssNlBetaIdent`** for the Matérn ratio, `d ≥ 4`. -/
theorem matern_assNlBetaIdent_52t (hd : 4 ≤ d) {θ0 : Fin 3 → ℝ} {Θ : Set (Fin 3 → ℝ)} {al au T : ℝ}
    (hal : 0 < al) (hβ0 : 0 < θ0 2) (ha0 : al ≤ θ0 1 ∧ θ0 1 ≤ au)
    (hΘ : ∀ θ ∈ Θ, al ≤ θ 1 ∧ θ 1 ≤ au ∧ |θ 0 - θ0 0| ≤ T) :
    AssNlBetaIdent (d := d) (fun θ ω => Real.exp (mEll θ ω - mEll θ0 ω)) (fun θ => θ 2) θ0 Θ
      (fun K θ => QK (d := d) K θ0 θ) := by
  intro C0
  obtain ⟨c', C1, hc, hC, hev⟩ := matern_nearID_52t (d := d) hd hal hβ0 ha0 hΘ C0
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 hev
  exact ⟨c', C1, K0, hc, fun K hK θ hθ hβ => hK0 K hK θ hθ hβ⟩

/-- **Bundle**: `ass:nlbeta`(i)–(iv) for the Matérn `(τ, a, β)` family in every `d ≥ 4` (the statements
of the theorems, verbatim). -/
theorem thm_part2_nlbeta_matern_d4_52t :
    (type_of% @key_real_52t) ∧ (type_of% @key_real_lin_52t) ∧
    (type_of% @matern_nearID_52t) ∧ (type_of% @matern_gram_52t) ∧ (type_of% @matern_nondeg_b_52t) ∧
    (type_of% @matern_sep_52t) ∧ (type_of% @matern_twoSided_52t) ∧ (type_of% @matern_F1_52t) ∧
    (type_of% @matern_F2_52t) ∧ (type_of% @hasFDerivAt_mEll) ∧ (type_of% @hasFDerivAt_mDℓ) ∧
    (type_of% @matern_gradω_52t) ∧
    (type_of% @MaternOn_52t.nearID_52t) ∧ (type_of% @MaternOn_52t.sep_52t) ∧ (type_of% @MaternOn_52t.gram_52t) ∧
    (type_of% @MaternOn_52t.nondeg_b_52t) ∧ (type_of% @MaternOn_52t.twoSided_52t) ∧
    (type_of% @MaternOn_52t.F1_52t) ∧ (type_of% @MaternOn_52t.D2_52t) ∧ (type_of% @MaternOn_52t.F2_52t) ∧
    (type_of% @MaternOn_52t.gradω_52t) ∧ (type_of% @maternJetNlBeta_maternOn_52t) ∧
    (type_of% @MaternOn_52t.assNlBetaNondeg_52t) ∧ (type_of% @matern_assNlBetaIdent_52t) ∧
    (type_of% @mD2ℓ_continuousOn_52t) ∧ (type_of% @maternJet_nuisScoreBound_52t) ∧
    (type_of% @maternJet_nuisMixed_52t) :=
  ⟨@key_real_52t, @key_real_lin_52t, @matern_nearID_52t, @matern_gram_52t, @matern_nondeg_b_52t,
    @matern_sep_52t, @matern_twoSided_52t, @matern_F1_52t, @matern_F2_52t, @hasFDerivAt_mEll, @hasFDerivAt_mDℓ,
    @matern_gradω_52t, @MaternOn_52t.nearID_52t, @MaternOn_52t.sep_52t, @MaternOn_52t.gram_52t,
    @MaternOn_52t.nondeg_b_52t, @MaternOn_52t.twoSided_52t, @MaternOn_52t.F1_52t, @MaternOn_52t.D2_52t,
    @MaternOn_52t.F2_52t, @MaternOn_52t.gradω_52t, @maternJetNlBeta_maternOn_52t,
    @MaternOn_52t.assNlBetaNondeg_52t, @matern_assNlBetaIdent_52t, @mD2ℓ_continuousOn_52t,
    @maternJet_nuisScoreBound_52t, @maternJet_nuisMixed_52t⟩

end MLEJets.Bridge.MaternNlBetaR52t

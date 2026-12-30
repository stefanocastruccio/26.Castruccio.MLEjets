import MLEJets.Bridge.NlBetaHdiff_53m
import MLEJets.Bridge.MaternJointHWitness_53m
import MLEJets.Bridge.GridCentNuisDprLower_51j

/-!
# the second package extension for the nuisance over `H`, and the Hilbert–Schmidt envelope lemma

Paper: `supp/notation.tex` `ass:scorebounds` (l.33–37): on `U × H'` (`U` a convex neighbourhood of the truth, `H'` an
**open** convex set containing `H`), `log f` is **twice continuously differentiable in the parameters**, with
`|∂_η log f| ≤ C w_{γ'}` and second derivatives bounded by `C w_a w_b` (`w_η = w_{γ'}`, `w_a ≤ 1` for the jet
coordinates, `w_τ = w_β = 1`); `supp/part2.tex` `ass:nlbeta`(i) ("the nuisance satisfies the bounds of Section
`sec:nuggetlan` uniformly"), `sec:nuggetlan` (the nuisance satisfies `ass:scorebounds` on `U × H`).

* **`NlBetaAssH2_53o`**: `NlBetaAssH_53m` together with what `ass:scorebounds` adds on `Θ' × H'` and the joint
  (`u`, `η`) part of Step 2 of `thm:lk-main`(d) (the (ChH) input) needs:
  - `H'` open (as in the paper);
  - an explicit nuisance score `Dηℓ` (`HasFDerivAt` in `η` on `Θ' × H'`, `‖Dηℓ‖ ≤ C w_{γ'}`);
  - the mixed second derivatives `∂_η∂_aℓ` on `Θ' × H'`, `≤ C w_{γ'}` (`C w_a w_{γ'}` with `w_a ≤ 1`);
  - the second nuisance derivative `∂²_ηℓ` on `Θ' × H'`, `≤ C w_{γ'}`;
  - continuity of the first derivatives `(ϑ,η) ↦ ∂_ϑℓ, ∂_ηℓ` on `Θ' × H'` ("twice continuously differentiable").
* `NlBetaAssH2_53o.toH_53o`: the extension implies `NlBetaAssH_53m` (so `hdiff_53m`, `etaDecay_53m` apply).
* **`maternOn_nlBetaAssH2_53o`**, **`famW_nlBetaAssH2_53o`**: satisfiable (Matérn: the nuisance is inert on `Θ'`).
* **`hsEnv_53o`** (the Hilbert–Schmidt envelope lemma): for any symbol `g` with `|g| ≤ B w_{γ'} f_{ϑ,η}`,
  `ϑ ∈ Θ'`, `|β − β₀| ≤ (2γ''−d)/8`, `η ∈ H'`, `tr(Σ₀⁻¹Σ[g]Σ₀⁻¹Σ[g]) ≤ B² C_*` (any weight order `γ''` with
  `2γ'' > d`, e.g. `γ'' = γ'` of the nuisance bounds), uniformly in `n`, on any design with
  locations in a bounded set. This is the single integral `∫ w_{γ'}²(1+|ω|)^{4|β−β₀|}k^ε ≤ C∫(1+|ω|)^{-(d+e)}` behind
  `hdiff_53m`, the η-derivative bound and the mixed `u`/`η` comparison of 52j (`affModelK_hderEta_52j`,
  `affModelK_hderU_near4H_52j`).
* **`hderEta_53o`**: the η-derivative Hilbert–Schmidt bound `tr(Σ₀⁻¹A_vΣ₀⁻¹A_v) ≤ C_*(C‖v‖)²`,
  `A_v = Σ[(∂_ηℓ·v) f_{ϑ,η}]` (general-family form of `affModelK_hderEta_52j`).
* **`hderEtaMixed_53o`**: the same bound for the symbol `(∂_aℓ(ϑ,η) − ∂_aℓ(ϑ,η₀)) f_{ϑ,η}` (the comparison term of
  the `u`-derivative at `η` with the one at `η₀`, `affModelK_hderU_near4H_52j`), with constant `(C R_H)²C_*`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression ProbabilityTheory GaussianLean.Taper GaussianLean.L2Noisy
open scoped ENNReal

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **The second package extension** (`ass:scorebounds` on `Θ' × H'`, `H'` open): `NlBetaAssH_53m`, `H'` open, an
explicit nuisance score `Dηℓ` with `‖Dηℓ‖ ≤ C w_{γ'}`, the mixed derivatives `∂_η∂_aℓ` and `∂²_ηℓ` bounded by
`C w_{γ'}`, and the continuity of `(ϑ,η) ↦ (∂_ϑℓ, ∂_ηℓ)` on `Θ' × H'`. -/
structure NlBetaAssH2_53o (Θ Θ' : Set (Fin q → ℝ)) (H H' : Set (P2Vec r)) (βlo βhi : ℝ) (γ : Fin q → ℝ)
    (γ' : ℝ) (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ))
    (c C : ℝ) : Prop where
  base : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C
  /-- `H'` is open (`ass:scorebounds`: "an open convex set containing `H`"). -/
  isOpenH : IsOpen H'
  /-- `log f` is differentiable jointly in `(ϑ, η)` on `Θ' × H'`, with partial derivatives `Dℓ` (the score) and
  `Dηℓ` (the nuisance score). -/
  jointD : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω, HasFDerivAt (fun z : (Fin q → ℝ) × P2Vec r => P.ℓ z.1 z.2 ω)
    ((P.Dℓ θ η ω).coprod (Dηℓ θ η ω)) (θ, η)
  etaD_le : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω, ‖Dηℓ θ η ω‖ ≤ C * GaussianLean.R1.wP γ' ω
  /-- The mixed second derivatives `∂_η∂_aℓ` on `Θ' × H'` (`≤ C w_a w_{γ'} ≤ C w_{γ'}`). -/
  etaMixed : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω a, ∃ G : P2Vec r →L[ℝ] ℝ,
    HasFDerivAt (fun e => P.Dℓ θ e ω (Pi.single a 1)) G η ∧ ‖G‖ ≤ C * GaussianLean.R1.wP γ' ω
  /-- The second nuisance derivative `∂²_ηℓ` on `Θ' × H'` (`≤ C w_{γ'}`). -/
  etaEta : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω, ∃ G : P2Vec r →L[ℝ] (P2Vec r →L[ℝ] ℝ),
    HasFDerivAt (fun e => Dηℓ θ e ω) G η ∧ ‖G‖ ≤ C * GaussianLean.R1.wP γ' ω
  /-- `log f` is `C¹` jointly in `(ϑ, η)` on `Θ' × H'` (first derivatives continuous). -/
  contD : ∀ ω, ContinuousOn (fun z : (Fin q → ℝ) × P2Vec r => P.Dℓ z.1 z.2 ω) (Θ' ×ˢ H')
  contDη : ∀ ω, ContinuousOn (fun z : (Fin q → ℝ) × P2Vec r => Dηℓ z.1 z.2 ω) (Θ' ×ˢ H')

variable {P} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}

/-- The nuisance score: `η ↦ ℓ(ϑ,η,ω)` has derivative `Dηℓ` on `Θ' × H'`. -/
theorem NlBetaAssH2_53o.etaD_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C) :
    ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω, HasFDerivAt (fun e => P.ℓ θ e ω) (Dηℓ θ η ω) η := by
  intro θ hθ η hη ω
  have h1 := (h.jointD θ hθ η hη ω).comp η ((hasFDerivAt_const θ η).prodMk (hasFDerivAt_id η))
  refine h1.congr_fderiv ?_
  ext v
  simp

/-- The second extension contains the first. -/
theorem NlBetaAssH2_53o.toH_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C) :
    P.NlBetaAssH_53m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C :=
  ⟨h.base, fun θ hθ η hη ω => ⟨Dηℓ θ η ω, (h.etaD_53o θ hθ η hη ω).hasFDerivWithinAt, h.etaD_le θ hθ η hη ω⟩⟩

/-- `C ≥ 0` (from the two-sided bound). -/
theorem NlBetaAss_52m.C_nonneg_53o (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) : 0 ≤ C := by
  obtain ⟨Cη, RH, hN⟩ := h.nuis
  have h2 := (h.twoSided P.ϑ0 h.ϑ0_mem_52m P.η0 (hN.sub h.η0mem) 0).2
  have hp : 0 < (1 + ‖(0 : EuclideanSpace ℝ (Fin d))‖) ^ (-(2 * P.ϑ0 P.iβ)) := Real.rpow_pos_of_pos (by simp) _
  by_contra hneg
  have : C * (1 + ‖(0 : EuclideanSpace ℝ (Fin d))‖) ^ (-(2 * P.ϑ0 P.iβ)) < 0 :=
    mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hp
  linarith [Real.exp_pos (P.ℓ P.ϑ0 P.η0 0)]

lemma wP_nonneg_53o (γ' : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : 0 ≤ GaussianLean.R1.wP γ' ω := by
  unfold GaussianLean.R1.wP; positivity

set_option maxHeartbeats 4000000 in
/-- **The Hilbert–Schmidt envelope lemma**: there is `C_*` such that for every `n`, every `ϑ ∈ Θ'` with
`|β − β₀| ≤ (2γ'−d)/8`, every `η ∈ H'`, every `B ≥ 0` and every measurable symbol `g` with
`|g| ≤ B w_{γ'} f_{ϑ,η}`: `tr(Σ₀⁻¹Σ[g]Σ₀⁻¹Σ[g]) ≤ B² C_*` (`Σ₀ = Σₙ(0,η₀)` of the noisy model, any norming, any
design with locations in a bounded set). -/
theorem NlBetaAss_52m.hsEnv_53o (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {γ'' : ℝ} (hγ'' : (d : ℝ) < 2 * γ'')
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) :
    ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ n : ℕ, ∀ θ ∈ Θ', |θ P.iβ - P.β0| ≤ (2 * γ'' - d) / 8 → ∀ η ∈ H', ∀ B : ℝ, 0 ≤ B →
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Measurable g →
      (∀ ω, |g ω| ≤ B * GaussianLean.R1.wP γ'' ω * Real.exp (P.ℓ θ η ω)) →
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ * specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n) g *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ * specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n) g).trace ≤ B ^ 2 * Cst := by
  set Cv := P.noisyCov L K xd Δ hΔ σ0sq hσ
  obtain ⟨Cη, RH', hN⟩ := h.nuis
  have hγ : (d : ℝ) < 2 * γ'' := hγ''
  have hcp := h.c_pos
  have hC0 : 0 ≤ C := h.C_nonneg_53o
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  have hfi : Integrable P.f0 := P.integrable_exp _ _
  have hfe : ∀ ω, P.f0 (-ω) = P.f0 ω := fun ω => by simp only [NlBetaFamily.f0]; rw [P.even]
  have hη0' : P.η0 ∈ H' := hN.sub h.η0mem
  have hϑ0' : P.ϑ0 ∈ Θ' := h.ϑ0_mem_52m
  set e := (2 * γ'' - d) / 2 with he
  have he0 : 0 < e := by rw [he]; linarith
  set G0 := (C / c) ^ 2 with hG0
  have hG00 : 0 ≤ G0 := by positivity
  obtain ⟨C₀, hC₀, hch⟩ := Christoffel.christDens_le hD (P.C0 / P.c0) (2 * P.β0) (by
    have := P.c0_pos; have := P.C0_pos; positivity)
  have hfr : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hde : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < d + e := by rw [hfr]; linarith
  have hwi : Integrable (fun ω : EuclideanSpace ℝ (Fin d) => (1 + ‖ω‖) ^ (-((d : ℝ) + e))) :=
    integrable_one_add_norm hde
  set Iw := ∫ ω : EuclideanSpace ℝ (Fin d), (1 + ‖ω‖) ^ (-((d : ℝ) + e)) with hIw
  have hIw0 : 0 ≤ Iw := integral_nonneg fun ω => by positivity
  refine ⟨G0 * C₀ * Iw, by positivity, ?_⟩
  intro n θ hθ' hβ η hηH' B hB g hgm' hgb
  -- the normalised symbol
  set g' : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => g ω / P.f0 ω with hg'
  have hgm : Measurable g' := hgm'.div P.f0_meas
  have hgf : (fun ω => g' ω * P.f0 ω) = g := funext fun ω => by
    simp only [g']; field_simp [(hf0 ω).ne']
  have hgpt : ∀ ω, g' ω ^ 2 ≤ B ^ 2 * G0 * (1 + ‖ω‖) ^ (-((d : ℝ) + e)) := fun ω => by
    set x := ‖ω‖
    have hx : 0 ≤ x := norm_nonneg ω
    have hx1 : 0 < 1 + x := by linarith
    have hx1' : 1 ≤ 1 + x := by linarith
    have hw0 : 0 ≤ GaussianLean.R1.wP γ'' ω := wP_nonneg_53o γ'' ω
    have hrat : Real.exp (P.ℓ θ η ω) / P.f0 ω ≤ C / c * (1 + x) ^ ((2 * γ'' - d) / 4) := by
      have hup := (h.twoSided θ hθ' η hηH' ω).2
      have hlo := (h.twoSided P.ϑ0 hϑ0' P.η0 hη0' ω).1
      rw [P.β0_eq] at hlo
      have hf0' : P.f0 ω = Real.exp (P.ℓ P.ϑ0 P.η0 ω) := rfl
      rw [div_le_iff₀ (hf0 ω), hf0']
      have hpw : (1 + x) ^ (-(2 * θ P.iβ)) ≤ (1 + x) ^ ((2 * γ'' - d) / 4) * (1 + x) ^ (-(2 * P.β0)) := by
        rw [← Real.rpow_add hx1]
        refine Real.rpow_le_rpow_of_exponent_le hx1' ?_
        have := (abs_le.1 hβ).1
        linarith
      calc Real.exp (P.ℓ θ η ω) ≤ C * (1 + x) ^ (-(2 * θ P.iβ)) := hup
        _ ≤ C * ((1 + x) ^ ((2 * γ'' - d) / 4) * (1 + x) ^ (-(2 * P.β0))) := mul_le_mul_of_nonneg_left hpw hC0
        _ = C / c * (1 + x) ^ ((2 * γ'' - d) / 4) * (c * (1 + x) ^ (-(2 * P.β0))) := by field_simp
        _ ≤ C / c * (1 + x) ^ ((2 * γ'' - d) / 4) * Real.exp (P.ℓ P.ϑ0 P.η0 ω) :=
            mul_le_mul_of_nonneg_left hlo (by positivity)
    have habs : |g' ω| ≤ B * GaussianLean.R1.wP γ'' ω * (C / c * (1 + x) ^ ((2 * γ'' - d) / 4)) := by
      simp only [g']
      rw [abs_div, abs_of_pos (hf0 ω), div_le_iff₀ (hf0 ω)]
      refine (hgb ω).trans ?_
      have := mul_le_mul_of_nonneg_left (le_of_eq_of_le (div_mul_cancel₀ (Real.exp (P.ℓ θ η ω)) (hf0 ω).ne').symm
        (mul_le_mul_of_nonneg_right hrat (hf0 ω).le)) (mul_nonneg hB hw0)
      calc B * GaussianLean.R1.wP γ'' ω * Real.exp (P.ℓ θ η ω)
          ≤ B * GaussianLean.R1.wP γ'' ω * (C / c * (1 + x) ^ ((2 * γ'' - d) / 4) * P.f0 ω) := this
        _ = _ := by ring
    have hw2 : GaussianLean.R1.wP γ'' ω ^ 2 * ((1 + x) ^ ((2 * γ'' - d) / 4)) ^ 2 ≤ (1 + x) ^ (-((d : ℝ) + e)) := by
      unfold GaussianLean.R1.wP
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx1.le, ← Real.rpow_mul hx1.le,
        ← Real.rpow_add hx1]
      refine Real.rpow_le_rpow_of_exponent_le hx1' ?_
      push_cast
      rw [he]
      linarith
    calc g' ω ^ 2 = |g' ω| ^ 2 := (sq_abs _).symm
      _ ≤ (B * GaussianLean.R1.wP γ'' ω * (C / c * (1 + x) ^ ((2 * γ'' - d) / 4))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = B ^ 2 * G0 * (GaussianLean.R1.wP γ'' ω ^ 2 * ((1 + x) ^ ((2 * γ'' - d) / 4)) ^ 2) := by rw [hG0]; ring
      _ ≤ B ^ 2 * G0 * (1 + x) ^ (-((d : ℝ) + e)) := mul_le_mul_of_nonneg_left hw2 (by positivity)
  have hw1 : ∀ ω : EuclideanSpace ℝ (Fin d), (1 + ‖ω‖) ^ (-((d : ℝ) + e)) ≤ 1 := fun ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have hBG : 0 ≤ B ^ 2 * G0 := by positivity
  have hg2 : Integrable (fun ω => g' ω ^ 2 * P.f0 ω) := by
    refine (hfi.const_mul (B ^ 2 * G0)).mono' ((hgm.pow_const 2).mul P.f0_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 ω).le)]
    calc g' ω ^ 2 * P.f0 ω ≤ (B ^ 2 * G0 * (1 + ‖ω‖) ^ (-((d : ℝ) + e))) * P.f0 ω :=
          mul_le_mul_of_nonneg_right (hgpt ω) (hf0 ω).le
      _ ≤ B ^ 2 * G0 * P.f0 ω := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hBG (hw1 ω)) (hf0 ω).le
  set k : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => gramDensEps volume (xd n) P.f0 σ0sq ω with hkdef
  have hk0 : ∀ ω, 0 ≤ k ω := gramDensEps_nonneg (μ := volume) (xd n) (fun ω => (hf0 ω).le) hfi hσ
  have hkC : ∀ ω, k ω ≤ C₀ := fun ω => by
    have h1 := (gramDensEps_le_christDens (xd n) hfi (fun ω => (hf0 ω).le) hfe hσ ω).trans
      (hch P.f0 hf0 P.f0_meas P.ratio0 _ (fun t ht => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j) ω)
    exact (ENNReal.ofReal_le_ofReal_iff hC₀).1 h1
  have hT := P2CovData.trace_specCov_sq_le (C := Cv) n (P.noisy_F_zero L K xd _ _ σ0sq hσ n) hf0 P.f0_meas hgm hg2
  rw [hgf] at hT
  refine hT.trans ?_
  have hdom : ∀ ω, g' ω ^ 2 * k ω ≤ B ^ 2 * (G0 * C₀ * (1 + ‖ω‖) ^ (-((d : ℝ) + e))) := fun ω => by
    calc g' ω ^ 2 * k ω ≤ (B ^ 2 * G0 * (1 + ‖ω‖) ^ (-((d : ℝ) + e))) * C₀ :=
          mul_le_mul (hgpt ω) (hkC ω) (hk0 ω) (by positivity)
      _ = B ^ 2 * (G0 * C₀ * (1 + ‖ω‖) ^ (-((d : ℝ) + e))) := by ring
  calc ∫ ω, g' ω ^ 2 * gramDensEps volume (Cv.x n) P.f0 Cv.σ0sq ω
      ≤ ∫ ω, B ^ 2 * (G0 * C₀ * (1 + ‖ω‖) ^ (-((d : ℝ) + e))) :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
          ((hwi.const_mul _).const_mul _) (Eventually.of_forall hdom)
    _ = B ^ 2 * (G0 * C₀ * Iw) := by rw [integral_const_mul, integral_const_mul]


/-- **Measurability of the nuisance score** (a pointwise limit of difference quotients of `ℓ`). -/
theorem NlBetaAssH2_53o.measurable_etaD_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C) :
    ∀ θ ∈ Θ', ∀ η ∈ H', ∀ v : P2Vec r, Measurable (fun ω => Dηℓ θ η ω v) := by
  intro θ hθ η hη v
  have hd : ∀ ω, HasDerivAt (fun t : ℝ => P.ℓ θ (η + t • v) ω) (Dηℓ θ η ω v) 0 := fun ω => by
    have hl : HasDerivAt (fun t : ℝ => η + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add η
    exact (h.etaD_53o θ hθ η hη ω).comp_hasDerivAt_of_eq (x := (0 : ℝ)) hl (by simp)
  refine measurable_of_tendsto_metrizable (f := fun k : ℕ => fun ω =>
    ((k : ℝ) + 1) * (P.ℓ θ (η + (1 / ((k : ℝ) + 1)) • v) ω - P.ℓ θ η ω)) (fun k => ?_) ?_
  · exact measurable_const.mul ((P.meas _ _).sub (P.meas _ _))
  · rw [tendsto_pi_nhds]
    intro ω
    have ht := (hd ω).tendsto_slope_zero
    have hs : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun k => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, one_div, inv_eq_zero]
        exact Nat.cast_add_one_ne_zero k⟩
    refine (ht.comp hs).congr fun k => ?_
    simp [smul_eq_mul]

/-- **The η-derivative Hilbert–Schmidt bound** (general-family form of `affModelK_hderEta_52j`): for `ϑ ∈ Θ'` with
`|β − β₀| ≤ (2γ'−d)/8`, `η ∈ H'` and a direction `v`, `A_v = Σ[(∂_ηℓ·v) f_{ϑ,η}]` has
`tr(Σ₀⁻¹A_vΣ₀⁻¹A_v) ≤ (C‖v‖)² C_*`. -/
theorem NlBetaAssH2_53o.hderEta_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) :
    ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ n : ℕ, ∀ θ ∈ Θ', |θ P.iβ - P.β0| ≤ (2 * γ' - d) / 8 → ∀ η ∈ H', ∀ v : P2Vec r,
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n) (fun ω => Dηℓ θ η ω v * Real.exp (P.ℓ θ η ω)) *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n) (fun ω => Dηℓ θ η ω v * Real.exp (P.ℓ θ η ω))).trace
        ≤ (C * ‖v‖) ^ 2 * Cst := by
  obtain ⟨Cη, RH, hN⟩ := h.base.nuis
  obtain ⟨Cst, hCst, hT⟩ := h.base.hsEnv_53o hN.gt L K xd Δ hΔ σ0sq hσ hD hxD
  refine ⟨Cst, hCst, fun n θ hθ hβ η hη v => ?_⟩
  have hC0 : 0 ≤ C := h.base.C_nonneg_53o
  refine hT n θ hθ hβ η hη (C * ‖v‖) (by positivity) _
    ((h.measurable_etaD_53o θ hθ η hη v).mul (P.meas θ η).exp) fun ω => ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |Dηℓ θ η ω v| ≤ C * GaussianLean.R1.wP γ' ω * ‖v‖ :=
    ((Dηℓ θ η ω).le_opNorm v).trans (mul_le_mul_of_nonneg_right (h.etaD_le θ hθ η hη ω) (norm_nonneg v))
      |> fun h' => by rw [← Real.norm_eq_abs]; exact h'
  calc |Dηℓ θ η ω v| * Real.exp (P.ℓ θ η ω) ≤ C * GaussianLean.R1.wP γ' ω * ‖v‖ * Real.exp (P.ℓ θ η ω) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = C * ‖v‖ * GaussianLean.R1.wP γ' ω * Real.exp (P.ℓ θ η ω) := by ring

/-- **The mixed comparison bound**: `|∂_aℓ(ϑ,η,ω) − ∂_aℓ(ϑ,η₀,ω)| ≤ C R_H w_{γ'}(ω)` on `Θ' × H'` (mean value
inequality on the convex `H'` with `etaMixed`). -/
theorem NlBetaAssH2_53o.mixedDecay_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C) :
    ∃ RH : ℝ, 0 ≤ RH ∧ ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω a,
      |P.Dℓ θ η ω (Pi.single a 1) - P.Dℓ θ P.η0 ω (Pi.single a 1)| ≤ C * RH * GaussianLean.R1.wP γ' ω := by
  obtain ⟨Cη, RH, hN⟩ := h.base.nuis
  have hRH : 0 ≤ RH := (norm_nonneg _).trans (hN.bd _ hN.mem)
  refine ⟨RH, hRH, fun θ hθ η hη ω a => ?_⟩
  classical
  choose G hG hGb using fun e he => h.etaMixed θ hθ e he ω a
  have hmv := hN.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun e => P.Dℓ θ e ω (Pi.single a 1))
    (f' := fun e => if he : e ∈ H' then G e he else 0) (C := C * GaussianLean.R1.wP γ' ω)
    (fun e he => by simpa [he] using (hG e he).hasFDerivWithinAt) (fun e he => by simpa [he] using hGb e he)
    hN.mem hη
  rw [Real.norm_eq_abs] at hmv
  have hC : 0 ≤ C * GaussianLean.R1.wP γ' ω := (norm_nonneg _).trans (hGb _ hN.mem)
  calc _ ≤ C * GaussianLean.R1.wP γ' ω * ‖η - P.η0‖ := hmv
    _ ≤ C * GaussianLean.R1.wP γ' ω * RH := mul_le_mul_of_nonneg_left (hN.bd η hη) hC
    _ = C * RH * GaussianLean.R1.wP γ' ω := by ring

/-- **The mixed comparison Hilbert–Schmidt bound**: the symbol `(∂_aℓ(ϑ,η) − ∂_aℓ(ϑ,η₀)) f_{ϑ,η}` (the comparison of
the `ϑ_a`-derivative of `Σ` at `η` with the one at `η₀`, as in `affModelK_hderU_near4H_52j`) has
`tr(Σ₀⁻¹Σ[·]Σ₀⁻¹Σ[·]) ≤ (C R_H)² C_*`. -/
theorem NlBetaAssH2_53o.hderMixed_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) :
    ∃ Cst RH : ℝ, 0 ≤ Cst ∧ 0 ≤ RH ∧ ∀ n : ℕ, ∀ θ ∈ Θ', |θ P.iβ - P.β0| ≤ (2 * γ' - d) / 8 → ∀ η ∈ H', ∀ a,
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n)
          (fun ω => (P.Dℓ θ η ω (Pi.single a 1) - P.Dℓ θ P.η0 ω (Pi.single a 1)) * Real.exp (P.ℓ θ η ω)) *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n)
          (fun ω => (P.Dℓ θ η ω (Pi.single a 1) - P.Dℓ θ P.η0 ω (Pi.single a 1)) * Real.exp (P.ℓ θ η ω))).trace
        ≤ (C * RH) ^ 2 * Cst := by
  obtain ⟨Cη, RH', hN⟩ := h.base.nuis
  obtain ⟨Cst, hCst, hT⟩ := h.base.hsEnv_53o hN.gt L K xd Δ hΔ σ0sq hσ hD hxD
  obtain ⟨RH, hRH, hmix⟩ := h.mixedDecay_53o
  refine ⟨Cst, RH, hCst, hRH, fun n θ hθ hβ η hη a => ?_⟩
  have hC0 : 0 ≤ C := h.base.C_nonneg_53o
  refine hT n θ hθ hβ η hη (C * RH) (by positivity) _
    (((P.measD θ η a).sub (P.measD θ P.η0 a)).mul (P.meas θ η).exp) fun ω => ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hmix θ hθ η hη ω a) (Real.exp_pos _).le


/-- **The Loewner bracket uniformly in the nuisance**: with `B = max (C R_H) 0` (`etaDecay_53m`), for every raw `u`
with `ϑ(n,u) ∈ Θ'` and every `η ∈ H'`,
`e^{-B} x·Σₙ(u,η₀)x ≤ x·Σₙ(u,η)x ≤ e^{B} x·Σₙ(u,η₀)x` (the spectral densities are within `e^{±B}` of each other and
the noise part does not depend on `η`). -/
theorem NlBetaAssH_53m.sig_bracket_eta_53o (h : P.NlBetaAssH_53m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n u, P.cpt L Δ n u ∈ Θ' → ∀ η ∈ H', ∀ x : Fin ((P.noisyCov L K xd Δ hΔ σ0sq hσ).K n) → ℝ,
      Real.exp (-B) * (x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u P.η0 *ᵥ x)) ≤
        x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u η *ᵥ x) ∧
      x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u η *ᵥ x) ≤
        Real.exp B * (x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u P.η0 *ᵥ x)) := by
  set Cv := P.noisyCov L K xd Δ hΔ σ0sq hσ
  obtain ⟨RH, hdec⟩ := h.etaDecay_53m
  obtain ⟨Cη, RH', hN⟩ := h.base.nuis
  have hγ0 : 0 ≤ γ' := by have := hN.gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  refine ⟨max (C * RH) 0, le_max_right _ _, fun n u hu η hη x => ?_⟩
  set B := max (C * RH) 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  -- pointwise comparison of the densities
  have hpt : ∀ ω, |P.ℓ (P.cpt L Δ n u) η ω - P.ℓ (P.cpt L Δ n u) P.η0 ω| ≤ B := fun ω => by
    have h1 := hdec _ hu η hη ω
    have hw0 : 0 ≤ GaussianLean.R1.wP γ' ω := wP_nonneg_53o γ' ω
    have hw1 : GaussianLean.R1.wP γ' ω ≤ 1 := wP_le_one hγ0 ω
    calc _ ≤ C * RH * GaussianLean.R1.wP γ' ω := h1
      _ ≤ B * GaussianLean.R1.wP γ' ω := mul_le_mul_of_nonneg_right (le_max_left _ _) hw0
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hw1 hB0
      _ = B := mul_one B
  have hup : ∀ ω, Cv.F n u η ω ≤ Real.exp B * Cv.F n u P.η0 ω := fun ω => by
    show Real.exp (P.ℓ (P.cpt L Δ n u) η ω) ≤ Real.exp B * Real.exp (P.ℓ (P.cpt L Δ n u) P.η0 ω)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hpt ω)).2])
  have hlo : ∀ ω, Cv.F n u P.η0 ω ≤ Real.exp B * Cv.F n u η ω := fun ω => by
    show Real.exp (P.ℓ (P.cpt L Δ n u) P.η0 ω) ≤ Real.exp B * Real.exp (P.ℓ (P.cpt L Δ n u) η ω)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hpt ω)).1])
  have hP1 := (MLEJets.Bridge.specCov_loewner_of_le (μ := volume) (Cv.x n) (Cv.F_int n u η)
    (Cv.F_int n u P.η0) hup).dotProduct_mulVec_nonneg x
  have hP2 := (MLEJets.Bridge.specCov_loewner_of_le (μ := volume) (Cv.x n) (Cv.F_int n u P.η0)
    (Cv.F_int n u η) hlo).dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hP1 hP2
  have hnv : 0 ≤ Cv.nv n u * (x ⬝ᵥ x) := mul_nonneg (Cv.nv_pos n u).le (by
    simpa [dotProduct, ← sq] using Finset.sum_nonneg fun i _ => sq_nonneg (x i))
  have hS : ∀ η', x ⬝ᵥ (Cv.Sig n u η' *ᵥ x) =
      x ⬝ᵥ (specCov volume (Cv.x n) (Cv.F n u η') *ᵥ x) + Cv.nv n u * (x ⬝ᵥ x) := fun η' => by
    simp only [P2CovData.Sig, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  rw [hS η, hS P.η0]
  have heB : 1 ≤ Real.exp B := Real.one_le_exp hB0
  have hemB : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hemB0 : 0 < Real.exp (-B) := Real.exp_pos _
  have hinv : Real.exp (-B) * Real.exp B = 1 := by rw [← Real.exp_add]; simp
  constructor
  · -- `e^{-B}(S₀ + nv) ≤ S_η + nv`
    have : Real.exp (-B) * (x ⬝ᵥ (specCov volume (Cv.x n) (Cv.F n u P.η0) *ᵥ x)) ≤
        x ⬝ᵥ (specCov volume (Cv.x n) (Cv.F n u η) *ᵥ x) := by
      have h2 := mul_le_mul_of_nonneg_left (show x ⬝ᵥ (specCov volume (Cv.x n) (Cv.F n u P.η0) *ᵥ x) ≤
        Real.exp B * x ⬝ᵥ (specCov volume (Cv.x n) (Cv.F n u η) *ᵥ x) by linarith) hemB0.le
      rw [← mul_assoc, hinv, one_mul] at h2
      exact h2
    nlinarith
  · nlinarith

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.Bridge.R53o

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.NlBeta MLEJets.NlBeta.NlBetaFamily

variable {d : ℕ}

lemma p2vec0_eq_53o (x : P2Vec 0) : x = 0 := by
  ext i; exact i.elim0

/-- **A family without nuisance coordinates (`r = 0`, `H = H' = {0}`) satisfies the second extension** with
`Dηℓ = 0`: every function of `η` is constant, and `∂_ϑℓ` is continuous on `Θ'` by `ass:F`(ii) (`D2`). -/
theorem nlBetaAssH2_of_r0_53o {q : ℕ} {P : NlBetaFamily q 0 d} {Θ Θ' : Set (Fin q → ℝ)} {H : Set (P2Vec 0)}
    {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
    {D2ℓ : (Fin q → ℝ) → P2Vec 0 → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (h : P.NlBetaAss_52m Θ Θ' H {0} βlo βhi γ γ' D2ℓ c C) :
    P.NlBetaAssH2_53o Θ Θ' H {0} βlo βhi γ γ' D2ℓ (fun _ _ _ => 0) c C := by
  have huniv : ({0} : Set (P2Vec 0)) = univ :=
    Set.eq_univ_of_forall fun x => Set.mem_singleton_iff.2 (p2vec0_eq_53o x)
  have hC0 : 0 ≤ C := h.C_nonneg_53o
  -- continuity of `ϑ ↦ Dℓ ϑ 0 ω` on `Θ'`
  have hcDθ : ∀ ω, ContinuousOn (fun θ => P.Dℓ θ 0 ω) Θ' := fun ω => by
    refine continuousOn_clm_apply.2 fun y => ?_
    have hy : y = ∑ a, y a • (Pi.single a 1 : Fin q → ℝ) := by
      ext i; simp [Pi.single_apply, Finset.sum_apply]
    have e : (fun θ => P.Dℓ θ 0 ω y) = fun θ => ∑ a, y a * P.Dℓ θ 0 ω (Pi.single a 1) := by
      funext θ; conv_lhs => rw [hy]
      simp [map_sum, smul_eq_mul]
    rw [e]
    refine continuousOn_finsetSum _ fun a _ => continuousOn_const.mul ?_
    exact fun θ hθ => (h.D2 θ hθ 0 rfl ω a).continuousAt.continuousWithinAt
  refine
    { base := h
      isOpenH := huniv ▸ isOpen_univ
      jointD := fun θ hθ η hη ω => ?_
      etaD_le := fun θ hθ η hη ω => by
        simpa using mul_nonneg hC0 (wP_nonneg_53o γ' ω)
      etaMixed := fun θ hθ η hη ω a => ⟨0, ?_, by simpa using mul_nonneg hC0 (wP_nonneg_53o γ' ω)⟩
      etaEta := fun θ hθ η hη ω => ⟨0, hasFDerivAt_const _ _, by
        simpa using mul_nonneg hC0 (wP_nonneg_53o γ' ω)⟩
      contD := fun ω => ?_
      contDη := fun ω => continuousOn_const }
  · rw [Set.mem_singleton_iff.1 hη]
    have h1 := (P.d1 θ 0 ω).comp (θ, (0 : P2Vec 0)) hasFDerivAt_fst
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_fderiv ?_
    · simp only [Function.comp]; rw [p2vec0_eq_53o z.2]
    · ext v <;> simp
  · refine (hasFDerivAt_const (P.Dℓ θ 0 ω (Pi.single a 1)) η).congr_of_eventuallyEq
      (Eventually.of_forall fun e => ?_)
    simp only; rw [p2vec0_eq_53o e]
  · refine ((hcDθ ω).comp continuousOn_fst fun z hz => (Set.mem_prod.1 hz).1).congr fun z hz => ?_
    simp only [Function.comp]; rw [p2vec0_eq_53o z.2]

/-- **The second extended package is satisfiable**: the Matérn instance `famW` of 53h (`d ≥ 4`). -/
theorem famW_nlBetaAssH2_53o (hd4 : 4 ≤ d) (hd : 1 ≤ d) :
    ∃ c : ℝ, (MaternNlBetaR53h.famW hd).NlBetaAssH2_53o (MaternNlBetaR53h.thWb d)
      (MaternNlBetaR53h.thW d) {0} {0} ((d : ℝ) - 1 / 8) ((d : ℝ) + 1) (fun _ => 2) d
      (fun θ _ ω a => MaternNlBetaR52t.mD2ℓ θ ω a) (fun _ _ _ => 0) c (MaternNlBetaR53h.CW d) := by
  obtain ⟨c, h⟩ := MaternNlBetaR53h.famW_nlBetaAss hd4
  exact ⟨c, nlBetaAssH2_of_r0_53o h⟩

end MLEJets.Bridge.R53o

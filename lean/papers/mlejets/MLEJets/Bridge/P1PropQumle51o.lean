import MLEJets.NlBetaQuNuis51o
import MLEJets.NlBetaQuTail51o

/-!
# `prop:qumle` (both claims, general nuisance set) with Step 1 derived from the paper's nuisance bounds

`prop_qumle_paper_51n` proves both claims of `prop:qumle` (supp/part1.tex l.656-660) for a
general nuisance set `H ∋ η₀` (`H₁ ∋ η₀`) with three named inputs, the steps of the proof of `thm:lk-main`(d):
(d3) `LkD3`, Step 1 `LkKLMat`, Step 2 `LkFarChaos`. With the nuisance clauses of `ass:scorebounds` added as the
hypothesis `QuNuisSB` (required by `ass:nlbeta`(i), supp/part2.tex l.545, through sec:nuggetlan l.62):

* `cutP_tendsto_zero`: `bₙ = C/max(Lₙ,1) → 0`;
* **`lkKLMat_repQ_SB`**: Step 1 (`LkKLMat`) for `repQ` with the nuisance set `H`, from `QuNuisSB`, the density bound
  of separated designs in a bounded set and `bₙ → 0`;
* **`lkFarChaos_repQ_SB`**: Step 2 (`LkFarChaos`) likewise (`lkFarChaos_repQ_nuis`, `L2Rep.tailHSBody_nuis_L4`);
* **`prop_qumle_paper_51o`**: `prop:qumle`, both claims, general `H`, with `QuNuisSB`; the only named input is (d3)
  (`LkD3`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
  MLEJets.QuClose MLEJets.Part1Lower GaussianLean.Taper
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `bₙ = C/max(Lₙ,1) → 0` when `|Lₙ − log Kₙ/d| ≤ B_L` and `Kₙ → ∞`. -/
theorem cutP_tendsto_zero (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop)
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (C : ℝ) :
    Tendsto (cutP C L) atTop (𝓝 0) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : Tendsto (fun n => Real.log (Kd n) / d - BL) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((Real.tendsto_log_atTop.comp hK).atTop_div_const hdR)
  have h2 : Tendsto (fun n => max (L n) 1) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) h1
    have := (abs_le.1 (hL n)).1
    exact le_trans (by linarith) (le_max_left _ _)
  exact (tendsto_const_nhds (x := C)).div_atTop h2

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **Step 1 over the nuisance set from `ass:scorebounds`** (`LkKLMat` for `repQ` with the nuisance set `H`): from
the nuisance clauses `QuNuisSB` on `Θ_c × H'` (`H ⊆ H'`, `H` compact, `η₀ ∈ H` by `QuNearF`), separated designs in a
bounded set (density bound, `nlbetaN_dens`) and `|Lₙ − log Kₙ/d| ≤ B_L`, `Kₙ → ∞` (`bₙ → 0`). -/
theorem lkKLMat_repQ_SB (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (γ : Fin q → ℝ) (C0 : ℝ)
    (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL)
    {Θc : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => GaussianLean.R1.wP (γ j)) RΘ CF BH)
    {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη) (hHc : IsCompact H)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) :
    LkKLMat ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
      (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => GaussianLean.R1.wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H
        (P.klG1 L Kd x hx) (P.klG2 L Kd x hx))
      ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hγ' := hSB.γ'_gt
  have hγ'0 : 0 ≤ γ' := by linarith
  -- a bound on `‖η − η₀‖` over the compact `H`
  obtain ⟨Dm, hDm⟩ := (hHc.isBounded.sub (Bornology.isBounded_singleton (x := P.η0))).exists_norm_le
  have hD : ∀ η ∈ H, ‖η - P.η0‖ ≤ max Dm 0 := fun η hη =>
    (hDm _ (Set.sub_mem_sub hη rfl)).trans (le_max_left _ _)
  have hCη : 0 ≤ Cη := by
    have h := (norm_nonneg _).trans (hSB.dη_bd P.ϑ0 hN.mem0 P.η0 (hSB.sub' hN.η0mem) 0)
    have : 0 < GaussianLean.R1.wP γ' (0 : E) := by unfold GaussianLean.R1.wP; positivity
    exact nonneg_of_mul_nonneg_left h this
  have hdec := hSB.decay P hN.η0mem hD
  have hbbar0 : 0 < (γ' - d / 2) / 4 := by linarith
  have hb : ∀ᶠ n in atTop, cutP (2 * C0) L n ≤ (γ' - d / 2) / 4 :=
    ((cutP_tendsto_zero hd L Kd hK hL (2 * C0)).eventually (gt_mem_nhds hbbar0)).mono fun n hn => hn.le
  exact P.lkKLMat_repQ_nuis L Kd x hx Wh D2ℓ γ C0 RΘ CF BH hN (mul_nonneg hCη (le_max_right _ _)) hγ'0 hdec
    (s := γ' + d / 2) (bbar := (γ' - d / 2) / 4) (by linarith) (by linarith) (P.nlbetaN_dens hd L Kd x _ hDb hx hxD) hb

/-- **Step 2 over the nuisance set from `ass:scorebounds`** (`LkFarChaos` for `repQ` with the nuisance set `H`),
under the hypotheses of `lkKLMat_repQ_SB` (`lkFarChaos_repQ_nuis`). -/
theorem lkFarChaos_repQ_SB (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (γ : Fin q → ℝ) (C0 : ℝ)
    (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL)
    {Θc : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => GaussianLean.R1.wP (γ j)) RΘ CF BH)
    {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη) (hHc : IsCompact H)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) :
    LkFarChaos ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
      (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => GaussianLean.R1.wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H
        (P.klG1 L Kd x hx) (P.klG2 L Kd x hx))
      ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hγ' := hSB.γ'_gt
  obtain ⟨Dm, hDm⟩ := (hHc.isBounded.sub (Bornology.isBounded_singleton (x := P.η0))).exists_norm_le
  have hD : ∀ η ∈ H, ‖η - P.η0‖ ≤ max Dm 0 := fun η hη =>
    (hDm _ (Set.sub_mem_sub hη rfl)).trans (le_max_left _ _)
  have hCη : 0 ≤ Cη := by
    have h := (norm_nonneg _).trans (hSB.dη_bd P.ϑ0 hN.mem0 P.η0 (hSB.sub' hN.η0mem) 0)
    have : 0 < GaussianLean.R1.wP γ' (0 : E) := by unfold GaussianLean.R1.wP; positivity
    exact nonneg_of_mul_nonneg_left h this
  have hdec := hSB.decay P hN.η0mem hD
  have hbbar0 : 0 < (γ' - d / 2) / 4 := by linarith
  have hb : ∀ᶠ n in atTop, cutP (2 * C0) L n ≤ (γ' - d / 2) / 4 :=
    ((cutP_tendsto_zero hd L Kd hK hL (2 * C0)).eventually (gt_mem_nhds hbbar0)).mono fun n hn => hn.le
  exact P.lkFarChaos_repQ_nuis L Kd x (P.ΔP L Kd x hx) hx Wh D2ℓ γ (cutP (2 * C0) L) RΘ CF BH
    (P.klG1 L Kd x hx) (P.klG2 L Kd x hx) hN hSB (mul_nonneg hCη (le_max_right _ _)) hdec
    (s := γ' + d / 2) (bbar := (γ' - d / 2) / 4) (by linarith) (by linarith)
    (P.nlbetaN_dens hd L Kd x _ hDb hx hxD) hb

/-- **`prop:qumle`, both claims, general nuisance set, with the paper's nuisance bounds** (`QuNuisSB`, the nuisance
clauses of `ass:scorebounds` required by `ass:nlbeta`(i)): the hypotheses of `prop_qumle_paper_51n` with Step 1
(`LkKLMat`, `lkKLMat_repQ_SB`) and Step 2 (`LkFarChaos`, `lkFarChaos_repQ_SB`) **derived**; the only named input is
(d3) (`LkD3`, the uniform quadratic approximation on compacts, uniformly in `η ∈ H₁`). -/
theorem prop_qumle_paper_51o [MeasurableSpace (P2Vec r)]
    (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => P.ℓ P.ϑ0 P.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (hK1 : ∀ n, 1 ≤ Kd n)
    {Θn Θc : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) RΘ CF BH)
    {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H (fun j => wP (γ j)) CF D2ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hHi : (intrinsicInterior ℝ H).Nonempty) (hH₁ : H₁ ⊆ H)
    (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty)
    {H' : Set (P2Vec r)} {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη)
    (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    (O : Opq (fun n => EuclideanSpace ℝ (Fin (Kd n))) q (P2Vec r))
    (hd3 : LkD3 ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
      (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H
        (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)))
    {CG : ℝ} (hF3 : P.QuNearF3w Θc γ CG)
    {c4 C4 : ℝ} (hc4 : 0 < c4)
    (hIV : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n,
        c4 * P.QpT L (P.ΔP L Kd x hx) n u γ (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)) ≤
          (∫ ω in closedBall (0 : E) (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)),
            (P.p1CovC L Kd x (P.ΔP L Kd x hx)).rE n u P.η0 ω ^ 2) + C4)
    {βm βp cP CP Mη G cb K₀ : ℝ}
    (hFarB : P.QuFarB Θc Θn H H₁ βm βp cP CP Mη cb K₀) (hMη : 0 ≤ Mη) (hC0' : 1 < C0)
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (P.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (P.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁) (hη₁0 : η₁ = P.η0)
    {S : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → (Fin q → ℝ) × P2Vec r}
    (hS : MaxSel ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.L
      (Pb ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀) (fun n => {u | P.cptN L (P.ΔP L Kd x hx) n u ∈ Θn}) H₁ S) :
    (ConvP (Pb ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀)
      (fun n ω => ‖(S n ω).1 - (((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.Γ n
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀)⁻¹ *ᵥ
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.Z n
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀ ω‖)) ∧
      ∃ c CL : ℝ, 0 < c ∧
      Tendsto (fun n => Pb ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx
          (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx)) (P.DrC L (P.ΔP L Kd x hx))).toExper
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
          (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀ n
        {ω | ∃ θ ∈ P.farSet L (P.ΔP L Kd x hx) Θn H₁ (cutP C0 L) n, -(c / 2 * Kd n * Real.log (Kd n) ^ (-CL)) ≤
          ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
            (P.DrC L (P.ΔP L Kd x hx))).toExper.L n θ.1 θ.2 ω})
        atTop (𝓝 0) := by
  have hd0 : 0 < d := hd
  exact P.prop_qumle_paper_51n hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl
    hDb hxD hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHi hH₁ hH₁c hH₁n Wh O hd3
    (P.lkKLMat_repQ_SB hd0 L Kd x hx Wh D2ℓ γ C0 hK hL hN hSB hHc hDb hxD)
    (P.lkFarChaos_repQ_SB hd0 L Kd x hx Wh D2ℓ γ C0 hK hL hN hSB hHc hDb hxD) hF3 hc4 hIV hFarB hMη hC0'
    hgradAll hη₁ hη₁0 hS

end NlBetaFamily

end MLEJets.NlBeta

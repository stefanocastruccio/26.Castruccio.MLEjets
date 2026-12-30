import MLEJets.Bridge.NlBetaNoisyStarA_52u
import MLEJets.Bridge.P2CNuisKLHAff_52c
import MLEJets.Bridge.P2CNuisMLJointH_52c

/-!
# `prop:nlbeta`(c), joint maximum likelihood over `Θ × H × S` (`H₁ = H`), general family

Paper: `supp/part2.tex` l.536–539 (`H₁ = H` compact), proof of `prop:nlbeta`(c) via `thm:far-U` with
`𝒫 = Θ × H × S`; (`P2IsCovModel.expand_joint_cov_52c`) reduced the joint maximiser to the four
uniform-in-`η` inputs (FarH), (d3H), (KH), (ChH) for any Gaussian covariance model, and proved (KH) for the affine
Matérn example from the identification bound at `η₀`, the nuisance bracket and a Hilbert–Schmidt bound `hdiff`.

For a GENERAL `NlBetaFamily` (natural norming, the model `modelG_52m`):

* `logratio_eta_52u`: `|ℓ(ϑ,η) − ℓ(ϑ,η₀)| ≤ 2C_FR + B_H` on `Θ' × H` (mean value in `ϑ` of the score difference,
  `ass:F`(i) at `η` and `η₀`, and the nuisance bracket at `ϑ₀`);
* `Sig_bracket_eta_52u`: hence `e^{-B}Σₙ(u,η₀) ≤ Σₙ(u,η) ≤ e^{B}Σₙ(u,η₀)`;
* **`nlbeta_KH_52u`**: (KH) on the near part of the raw `Θ × S`, uniformly in `η ∈ H`, from the identification bound at
  `η₀`, (F1) at `η₀` and `hdiff` (`tr((Eₙ(u,η) − Eₙ(u,η₀))²) ≤ C_d`, the input of `affModelK_KH_paper_52c`);
* **`nlbeta_c_jointH_52u`**: every joint maximiser over the raw `Θ × H × S` expands, from `NlBetaAss_52m`,
  `ass:infoeps`, (ID1), and the uniform inputs (FarH), (d3H), (ChH), `hdiff`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression ProbabilityTheory
open AsymptoticStats (UnifQuadApproxOn)
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped ENNReal Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **The nuisance log ratio on `Θ' × H`**: `|ℓ(ϑ,η) − ℓ(ϑ,η₀)| ≤ 2C_FR + B_H` (`QuNearF`). -/
theorem logratio_eta_52u {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
    {R CF BH : ℝ} (hN : P.QuNearF Θc H w R CF BH) {θ : Fin q → ℝ} (hθ : θ ∈ Θc) {η : P2Vec r} (hη : η ∈ H)
    (ω : EuclideanSpace ℝ (Fin d)) :
    |P.ℓ θ η ω - P.ℓ θ P.η0 ω| ≤ 2 * CF * R + BH := by
  classical
  have hCF : 0 ≤ CF := hN.CF_nonneg
  set δ : Fin q → ℝ := θ - P.ϑ0
  set g : ℝ → ℝ := fun t => P.ℓ (P.ϑ0 + t • δ) η ω - P.ℓ (P.ϑ0 + t • δ) P.η0 ω
  set g' : ℝ → ℝ := fun t => P.Dℓ (P.ϑ0 + t • δ) η ω δ - P.Dℓ (P.ϑ0 + t • δ) P.η0 ω δ
  have hpath : ∀ t ∈ Icc (0:ℝ) 1, P.ϑ0 + t • δ ∈ Θc := by
    intro t ht
    have := hN.conv.add_smul_sub_mem hN.mem0 hθ ht
    simpa [δ] using this
  have hderiv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t := by
    intro t ht
    have hp : HasDerivAt (fun s : ℝ => P.ϑ0 + s • δ) δ t := by
      simpa using ((hasDerivAt_id t).smul_const δ).const_add P.ϑ0
    exact (((P.d1 (P.ϑ0 + t • δ) η ω).comp_hasDerivAt t hp).sub
      ((P.d1 (P.ϑ0 + t • δ) P.η0 ω).comp_hasDerivAt t hp)).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0:ℝ) 1, ‖g' t‖ ≤ 2 * CF * R := by
    intro t ht
    have hp := hpath t (Ico_subset_Icc_self ht)
    rw [Real.norm_eq_abs]
    simp only [g']
    rw [P.Dℓ_apply_sum, P.Dℓ_apply_sum, ← Finset.sum_sub_distrib]
    have hper : ∀ a, |δ a * P.Dℓ (P.ϑ0 + t • δ) η ω (Pi.single a 1) -
        δ a * P.Dℓ (P.ϑ0 + t • δ) P.η0 ω (Pi.single a 1)| ≤ 2 * CF * |δ a| := by
      intro a
      rw [← mul_sub, abs_mul]
      by_cases haτ : a = P.iτ
      · subst haτ; rw [P.score_τ, P.score_τ, sub_self, abs_zero, mul_zero]; positivity
      · have hd : |P.Dℓ (P.ϑ0 + t • δ) η ω (Pi.single a 1) - P.Dℓ (P.ϑ0 + t • δ) P.η0 ω (Pi.single a 1)| ≤
            2 * CF := by
          by_cases haβ : a = P.iβ
          · subst haβ
            have h1 := hN.Fβ _ hp η hη ω
            have h2 := hN.Fβ _ hp P.η0 hN.η0mem ω
            have := abs_sub (P.Dℓ (P.ϑ0 + t • δ) η ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖))
              (P.Dℓ (P.ϑ0 + t • δ) P.η0 ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖))
            rw [add_sub_add_right_eq_sub] at this
            linarith
          · have h1 := (hN.Fj _ hp η hη a haτ haβ ω).trans (mul_le_of_le_one_right hCF (hN.w1 a ω))
            have h2 := (hN.Fj _ hp P.η0 hN.η0mem a haτ haβ ω).trans (mul_le_of_le_one_right hCF (hN.w1 a ω))
            have := abs_sub (P.Dℓ (P.ϑ0 + t • δ) η ω (Pi.single a 1)) (P.Dℓ (P.ϑ0 + t • δ) P.η0 ω (Pi.single a 1))
            linarith
        calc |δ a| * |P.Dℓ (P.ϑ0 + t • δ) η ω (Pi.single a 1) - P.Dℓ (P.ϑ0 + t • δ) P.η0 ω (Pi.single a 1)|
            ≤ |δ a| * (2 * CF) := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
          _ = 2 * CF * |δ a| := by ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => hper a).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (by simpa [δ] using hN.bdd θ hθ) (by positivity)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1 (right_mem_Icc.2 zero_le_one)
  have hg1 : g 1 = P.ℓ θ η ω - P.ℓ θ P.η0 ω := by simp [g, δ]
  have hg0 : g 0 = P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω := by simp [g]
  rw [hg1, hg0, Real.norm_eq_abs, sub_zero, mul_one] at hmv
  have hn := hN.nuis η hη ω
  have := abs_sub_le (P.ℓ θ η ω - P.ℓ θ P.η0 ω) (P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω) 0
  rw [sub_zero, sub_zero] at this
  have := abs_sub (P.ℓ θ η ω - P.ℓ θ P.η0 ω) (P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω)
  linarith [abs_add (P.ℓ θ η ω - P.ℓ θ P.η0 ω - (P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω))
    (P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 P.η0 ω)]

set_option maxHeartbeats 4000000 in
/-- **(KH) for the general family** on the near part of the raw `Θ × S`, uniformly in `η ∈ H` (see the module doc). -/
theorem nlbeta_KH_52u {Θ Θ' : Set (Fin q → ℝ)} (hsub : Θ ⊆ Θ') {H : Set (P2Vec r)} {γ : Fin q → ℝ}
    {R CF BH : ℝ} (hN : P.QuNearF Θ' H (fun j => GaussianLean.R1.wP (γ j)) R CF BH)
    {S : Set ℝ} {κ0 κ : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0) (hκ0 : 0 ≤ κ0) (hκ : κ0 < κ) (Cs : ℝ)
    (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ) (hd : 1 ≤ d)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hβL : Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0))
    {c C : ℝ} (hcpos : 0 < c)
    (htr : ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
        (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      c * ‖u‖ ^ 2 - C ≤ ((P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
          (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs).E n u.ofLp).trace) {Cd : ℝ} :
    let hc := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).isCovModel
      ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
        σ0sq hσ κ Cs A0 wN Cn).withL2Local (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
          (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    (∀ᶠ n in atTop, ∀ u ∈ P2near M (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      ∀ η ∈ H, ((hc.cov.Ef n u.ofLp η - hc.cov.Ef n u.ofLp hc.cov.η₀) *
        (hc.cov.Ef n u.ofLp η - hc.cov.Ef n u.ofLp hc.cov.η₀)).trace ≤ Cd) →
    ∃ c' C' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near M (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n, ∀ η ∈ H,
      c' * ‖u‖ ^ 2 - C' ≤ hc.cov.klM n u.ofLp η := by
  intro hc M hdiff
  set Δ := P.natΔ L K xd σ0sq
  set Cv := P.noisyCov L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ
  set Rg := P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs
  have hW := P.noisyRepM_whitens L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ (P.noisyDrB_52m L Δ σ0sq)
    (P.noisyD2rB_52m D2ℓ L Δ σ0sq)
    (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0)
      σ0sq κ n a z))
  obtain ⟨hLt, hA1, hbA, hKA⟩ := trunc_natural_52m P.dim_lt hLn hK
  -- the bracket at `η₀` from (F1)
  obtain ⟨c1, C1, hc1, hev⟩ := P.nlbeta_hypF1_near_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ
    (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs ((A0.withL2Spec Rg).withL2Nuis Rg wN Cn) hd hN (2 * 2)
    (hκ0.trans hκ.le) _ hA1 hbA hKA (P.band_props_52m L Δ hLt hβL).2 (hK.eventually_gt_atTop 0)
  have hsubn : ∀ᶠ n in atTop, ∀ u ∈ P2near M (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L Δ σ0sq Θ S) n,
      u ∈ P2near ((P.noisyCov L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
        ((((A0.withL2Spec Rg).withL2Nuis Rg wN Cn).withL2Spec
          (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ
            (fun n => max (2 * 2 / L n) 0) κ Cs)).withL2Local
          (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ
            (fun n => max (2 * 2 / L n) 0) κ Cs) d)) (Fin.castSucc P.iβ) L (2 * 2) (P.noisyRawU_52m L Δ σ0sq κ Θ') n := by
    filter_upwards [hLt.eventually_gt_atTop 0] with n hLn u hu
    have hraw := P.noisyRawSet_sub_52m L Δ σ0sq hσ hSκ n hu.1
    refine ⟨⟨hsub hraw.1, hraw.2.trans hκ.le⟩, lt_of_lt_of_le hu.2 ?_⟩
    exact div_le_div_of_nonneg_right (by norm_num) hLn.le
  have hbr0 : ∀ᶠ n in atTop, ∀ u ∈ P2near M (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L Δ σ0sq Θ S) n,
      ∀ x : Fin (K n) → ℝ,
      c1 * (x ⬝ᵥ (Cv.Sig n 0 P.η0 *ᵥ x)) ≤ x ⬝ᵥ (Cv.Sig n u P.η0 *ᵥ x) ∧
        x ⬝ᵥ (Cv.Sig n u P.η0 *ᵥ x) ≤ C1 * (x ⬝ᵥ (Cv.Sig n 0 P.η0 *ᵥ x)) := by
    filter_upwards [hev, hsubn] with n hn hs u hu x
    obtain ⟨hlo, hhi, -⟩ := hn u (hs u hu) P.η0 hN.η0mem
    have heig : ∀ i, c1 ≤ 1 + (GaussianLean.L2Compression.l2Mat_isHermitian (ν := Rg.ν n) (Rg.φ n)
        (Rg.r n u.ofLp Rg.η₀)).eigenvalues i ∧
        1 + (GaussianLean.L2Compression.l2Mat_isHermitian (ν := Rg.ν n) (Rg.φ n) (Rg.r n u.ofLp Rg.η₀)).eigenvalues i
          ≤ C1 := fun i =>
      ⟨hlo.trans (ciInf_le (Set.finite_range _).bddBelow i), (le_ciSup (Set.finite_range _).bddAbove i).trans hhi⟩
    have := Rg.sig_bracket_of_eig hW n u.ofLp heig x
    simp only [WithLp.toLp_ofLp, WithLp.toLp_zero] at this
    exact this
  -- the nuisance bracket on near × `H`
  set B := 2 * CF * R + BH
  have hbrH : ∀ᶠ n in atTop, ∀ u ∈ P2near M (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L Δ σ0sq Θ S) n,
      ∀ η ∈ H, ∀ x : Fin (K n) → ℝ,
      (Real.exp (-B) * c1) * (x ⬝ᵥ (Cv.Sig n 0 P.η0 *ᵥ x)) ≤ x ⬝ᵥ (Cv.Sig n u η *ᵥ x) ∧
        x ⬝ᵥ (Cv.Sig n u η *ᵥ x) ≤ (Real.exp B * C1) * (x ⬝ᵥ (Cv.Sig n 0 P.η0 *ᵥ x)) := by
    filter_upwards [hbr0] with n h0 u hu η hη x
    obtain ⟨a1, a2⟩ := h0 u hu x
    have hθ : P.cpt L Δ n u ∈ Θ' := by
      have := P.cpt_toLp_52m L Δ n u.ofLp
      simp only [WithLp.toLp_ofLp] at this
      rw [this]; exact hsub hu.1.1
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (P.logratio_eta_52u hN hθ hη 0)
    obtain ⟨b1, b2⟩ := Cv.Sig_bracket_of_F_ratio n u η P.η0 (lo := Real.exp (-B)) (hi := Real.exp B) (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by linarith)) (Real.one_le_exp hB0) (fun ω => by
        show Real.exp (-B) * Real.exp (P.ℓ (P.cpt L Δ n u) P.η0 ω) ≤ Real.exp (P.ℓ (P.cpt L Δ n u) η ω)
        rw [← Real.exp_add, Real.exp_le_exp]
        have := P.logratio_eta_52u hN hθ hη ω
        rw [abs_le] at this; linarith) (fun ω => by
        show Real.exp (P.ℓ (P.cpt L Δ n u) η ω) ≤ Real.exp B * Real.exp (P.ℓ (P.cpt L Δ n u) P.η0 ω)
        rw [← Real.exp_add, Real.exp_le_exp]
        have := P.logratio_eta_52u hN hθ hη ω
        rw [abs_le] at this; linarith) x
    have hlo0 : 0 ≤ Real.exp (-B) := (Real.exp_pos _).le
    have hhi0 : 0 ≤ Real.exp B := (Real.exp_pos _).le
    constructor
    · calc Real.exp (-B) * c1 * (x ⬝ᵥ (Cv.Sig n 0 P.η0 *ᵥ x)) = Real.exp (-B) * (c1 * (x ⬝ᵥ (Cv.Sig n 0 P.η0 *ᵥ x))) := by
            ring
        _ ≤ Real.exp (-B) * (x ⬝ᵥ (Cv.Sig n u P.η0 *ᵥ x)) := mul_le_mul_of_nonneg_left a1 hlo0
        _ ≤ _ := b1
    · calc x ⬝ᵥ (Cv.Sig n u η *ᵥ x) ≤ Real.exp B * (x ⬝ᵥ (Cv.Sig n u P.η0 *ᵥ x)) := b2
        _ ≤ Real.exp B * (C1 * (x ⬝ᵥ (Cv.Sig n 0 P.η0 *ᵥ x))) := mul_le_mul_of_nonneg_left a2 hhi0
        _ = _ := by ring
  -- the trace at `η₀` in the whitened coordinates of the covariance data
  have htrE : ∀ᶠ n in atTop, ∀ u ∈ P2near M (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L Δ σ0sq Θ S) n,
      c * ‖u‖ ^ 2 - C ≤ (hc.cov.Ef n u.ofLp hc.cov.η₀ * hc.cov.Ef n u.ofLp hc.cov.η₀).trace := by
    filter_upwards [htr] with n hn u hu
    have e1 := Rg.trace_sig_sq_eq hW n u.ofLp
    have e2 := hc.cov.trace_inv_mul_sub_one_sq_eq_Ef n u.ofLp hc.cov.η₀
    have e3 : (Rg.E n u.ofLp * Rg.E n u.ofLp).trace = (hc.cov.Ef n u.ofLp hc.cov.η₀ * hc.cov.Ef n u.ofLp hc.cov.η₀).trace :=
      e1.symm.trans e2
    exact (hn u hu).trans_eq e3
  have hc0 : 0 < Real.exp (-B) * c1 := mul_pos (Real.exp_pos _) hc1
  set mm := (1 / 2) / max ((Real.sqrt (Real.exp B * C1) + 1) ^ 2)
    ((Real.exp B * C1) ^ 2 * (Real.sqrt (Real.exp (-B) * c1)⁻¹ + 1) ^ 2) with hmm
  have hm : 0 < mm := by
    have : 0 < (Real.sqrt (Real.exp B * C1) + 1) ^ 2 := by positivity
    exact div_pos (by norm_num) (lt_of_lt_of_le this (le_max_left _ _))
  refine ⟨mm * (c / 2), mm * (C / 2 + Cd), by positivity, ?_⟩
  filter_upwards [hbrH, htrE, hdiff] with n hb ht hdf u hu η hη
  have hT : (c / 2) * ‖u‖ ^ 2 - (C / 2 + Cd) ≤ (hc.cov.Ef n u.ofLp η * hc.cov.Ef n u.ofLp η).trace := by
    have h1 := hc.cov.trace_Ef_sq_transfer n u.ofLp η hc.cov.η₀
    have h2 := ht u hu
    have h3 := hdf u hu η hη
    linarith
  have := hc.cov.klM_lower_of_bracket n u.ofLp η hc0 (fun x => hb u hu η hη x) hT
  rw [← hmm] at this
  linarith

set_option maxHeartbeats 8000000 in
/-- **`prop:nlbeta`(c) with the nuisance maximised jointly over the compact `H` (`H₁ = H`), general family**: every
exact joint maximiser of the likelihood over the raw `Θ × H × S` expands, `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)`,
under `NlBetaAss_52m`, locations in a bounded set, `ass:infoeps`, the field bound (ID1) at `η₀`, and the four
uniform-in-`η` inputs of `thm:far-U` that are not yet derived: (FarH) the far bound on `{|β−β₀| ≥ 2/L} × H`,
(d3H) the uniform quadratic approximation on balls, (ChH) the chaos bound on the near region, and the
Hilbert–Schmidt nuisance bound `hdiff` (from which, with the identification bound at `η₀`, (KH) is derived,
`nlbeta_KH_52u`). -/
theorem nlbeta_c_jointH_52u {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (Cs κ : ℝ) (hκ : κ0 < κ) (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ)
    (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    {c₁ C₁ : ℝ} {ε : ℕ → ℝ} (hc₁ : 0 < c₁) (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ n, 0 ≤ ε n)
    (hfield : ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      c₁ * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - C₁ -
          ε n * ((K n : ℝ) * ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).nv n u -
            σ0sq) ^ 2) ≤
        ((P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp).trace) :
    let hc := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).isCovModel
      ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
        σ0sq hσ κ Cs A0 wN Cn).withL2Local (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
          (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    let U := P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S
    -- (FarH)
    P2FarBound M (P2far M (Fin.castSucc P.iβ) L 2 U H) →
    -- (d3H)
    UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb hc.cov.toExper hc.cov.toExper.η₀)
      (fun n u η ω => hc.cov.toExper.L n u η ω - hc.cov.toExper.L n 0 η ω)
      (fun n => hc.cov.toExper.Z n hc.cov.toExper.η₀) (fun n => hc.cov.toExper.Γ n hc.cov.toExper.η₀) H →
    -- the Hilbert–Schmidt nuisance bound
    ∀ {Cd : ℝ}, (∀ᶠ n in atTop, ∀ u ∈ P2near M (Fin.castSucc P.iβ) L 2 U n, ∀ η ∈ H,
      ((hc.cov.Ef n u.ofLp η - hc.cov.Ef n u.ofLp hc.cov.η₀) *
        (hc.cov.Ef n u.ofLp η - hc.cov.Ef n u.ofLp hc.cov.η₀)).trace ≤ Cd) →
    -- (ChH)
    (∀ {c' : ℝ}, 0 < c' → ∀ {ε' : ℝ≥0∞}, 0 < ε' → ∃ T : ℝ, ∀ᶠ n in atTop,
      multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀) {y | ∃ u ∈ {u : Fin (q + 1) → ℝ | WithLp.toLp 2 u ∈
        P2near M (Fin.castSucc P.iβ) L 2 U n}, T < ‖u‖ ∧ ∃ η ∈ H, c' * ‖u‖ ^ 2 ≤
          |(1 / 2) * (quadForm ((hc.cov.wh n hc.cov.η₀)ᵀ * hc.cov.chaosMat n u η * hc.cov.wh n hc.cov.η₀) y -
            (hc.cov.chaosMat n u η).trace)|} ≤ ε') →
    ∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh P.η0 := by
  intro hc M U hfar hd3 Cd hdiff hfarC
  have hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨hΔj, hβL, cE, hcE, hEig⟩ := P.nlbeta_infoEps_rates_52u L K xd σ0sq hσ hd γ hγ hLn hK hIE
  have hω := P.hω_of_infoEps_52u L K σ0sq hσ xd hd γ hγ hLn hK hIE
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
  obtain ⟨cK, CK, hcK, htr⟩ := P.nlbeta_htr_rawSet_52u D2ℓ L K xd σ0sq hσ h.sub hN hSκ hκ Cs A0 wN Cn hD hxD hK hω
    hc₁ hε hε0 hfield
  obtain ⟨c', C', hc', hkl⟩ := P.nlbeta_KH_52u D2ℓ L K xd σ0sq hσ h.sub hN hSκ hκ0 hκ Cs A0 wN Cn hd hLn hK hβL hcK
    htr hdiff
  -- balls in the near region
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A0 hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  obtain ⟨hLt, -, -, -⟩ := trunc_natural_52m P.dim_lt hLn hK
  have hΘn : Θ ∈ 𝓝 P.ϑ0 := mem_interior_iff_mem_nhds.1 h.mem_int
  have hUb : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (q + 1)) T ⊆
      P2near M (Fin.castSucc P.iβ) L 2 U n := by
    intro T
    set T' := max T 0 + 1 with hT'
    have hT'0 : 0 < T' := by positivity
    have hΔL' : Tendsto (fun n => |P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * L n|) atTop (𝓝 0) := by
      simpa using hβL.abs
    have hev := hΔL'.eventually (gt_mem_nhds (show (0 : ℝ) < 2 / T' by positivity))
    filter_upwards [P.noisyRawSet_balls_52m L (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hΘn hS hΔ0
      hβL T, hev, hLt.eventually_gt_atTop 0] with n h1 h2 h3 u hu
    refine ⟨h1 hu, ?_⟩
    have hu' : |u (Fin.castSucc P.iβ)| ≤ T' := by
      have := PiLp.norm_apply_le u (Fin.castSucc P.iβ)
      rw [Real.norm_eq_abs] at this
      have := mem_closedBall_zero_iff.1 hu
      linarith [le_max_left T 0]
    have hΔpos : 0 < M.Δ n (Fin.castSucc P.iβ) := P.natΔ_pos L K xd σ0sq n _
    show |M.Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)| < 2 / L n
    rw [abs_mul, lt_div_iff₀ h3, abs_of_pos hΔpos]
    rw [abs_mul, abs_of_pos h3] at h2
    have h2' : |M.Δ n (Fin.castSucc P.iβ)| * L n < 2 / T' := h2
    rw [abs_of_pos hΔpos] at h2'
    calc M.Δ n (Fin.castSucc P.iβ) * |u (Fin.castSucc P.iβ)| * L n
        ≤ M.Δ n (Fin.castSucc P.iβ) * T' * L n := by gcongr
      _ = (M.Δ n (Fin.castSucc P.iβ) * L n) * T' := by ring
      _ < 2 / T' * T' := mul_lt_mul_of_pos_right h2' hT'0
      _ = 2 := by field_simp
  -- the eigenvalue bounds of `Γₙ(η₀)`
  have hEigB : GaussianLean.Skeleton.LK.EigBdd (fun n => M.Γn n M.η0) :=
    MLEJets.MeanE.eigBdd_of_euclid hcE ((hEig ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn).withL2Local (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
        (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)).mono
      fun n hn u => hn u)
  exact hc.expand_joint_cov_52c (Fin.castSucc P.iβ) L U h.η0mem hfar hUb hEigB hd3 hc' hkl hfarC

end NlBetaFamily

end MLEJets.NlBeta

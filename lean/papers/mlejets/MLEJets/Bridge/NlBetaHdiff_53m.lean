import MLEJets.Bridge.NlBetaJointHPaper_53m
import MLEJets.Bridge.P2CNuisHdiff_52c

/-!
# the Hilbert–Schmidt nuisance bound `hdiff` for a general family, from the package extension

Paper: `supp/part2.tex` `sec:nuggetlan` (the nuisance satisfies `ass:scorebounds` on `U × H'`, `2γ' > d`), the proof
of `prop:nlkl` (*Envelopes and (ID2)*, `lem:gdhs`(d)). General-family port of 52c's `affModelK_hdiff_52c`.

For `u` in the near part of the raw `Θ × S` (`ϑ = ϑ(n,u) ∈ Θ`, `|β − β₀| < 2/Lₙ`) and `η ∈ H`:
`f_{u,η} − f_{u,η₀} = (e^{x} − 1) f_{u,η₀}` with `|x| = |ℓ(ϑ,η) − ℓ(ϑ,η₀)| ≤ B w_{γ'}` (`etaDecay_53m`, the
extension), and `f_{u,η₀}/f₀ ≤ (C/c)(1+|ω|)^{2|β−β₀|} ≤ (C/c)(1+|ω|)^{4/Lₙ}` (the two-sided bound of
`ass:nlbeta`(i)). So `g = (f_{u,η} − f_{u,η₀})/f₀` has `g² ≤ G(1+|ω|)^{-(d+e)}`, `e = (2γ'−d)/2 > 0`, once
`8/Lₙ ≤ e`; with the bounded noisy design density (`christDens_le`) and `P2CovData.trace_specCov_sq_le`,
`tr((Eₙ(u,η) − Eₙ(u,η₀))²) ≤ ∫ g²k^ε ≤ G C₀ ∫(1+|ω|)^{-(d+e)} < ∞`.

* **`NlBetaAssH_53m.hdiff_53m`**: `hdiff` for every family with the extended package.
* **`nlbeta_c_jointH_paper_hd_53m`**: `nlbeta_c_jointH_paper_53m` with `hdiff` discharged: the remaining inputs are
  (FarH), (d3H), (ChH).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression ProbabilityTheory GaussianLean.Taper GaussianLean.L2Noisy
open AsymptoticStats (UnifQuadApproxOn)
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped ENNReal

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} {P : NlBetaFamily q r d} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
  {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}

set_option maxHeartbeats 4000000 in
/-- **The Hilbert–Schmidt nuisance bound `hdiff` for a general family** (the input of `nlbeta_KH_52u` /
`nlbeta_c_jointH_52u`), from the extended package: on the near part of the raw `Θ × S`, uniformly in `η ∈ H`,
`tr((Eₙ(u,η) − Eₙ(u,η₀))²) ≤ C_d`, any design with locations in a bounded set. -/
theorem NlBetaAssH_53m.hdiff_53m (h : P.NlBetaAssH_53m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (S : Set ℝ)
    (κ Cs : ℝ) (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ) :
    let hc := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).isCovModel
      ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
        σ0sq hσ κ Cs A0 wN Cn).withL2Local (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
          (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    let U := P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S
    ∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ u ∈ P2near M (Fin.castSucc P.iβ) L 2 U n, ∀ η ∈ H,
      ((hc.cov.Ef n u.ofLp η - hc.cov.Ef n u.ofLp hc.cov.η₀) *
        (hc.cov.Ef n u.ofLp η - hc.cov.Ef n u.ofLp hc.cov.η₀)).trace ≤ Cd := by
  intro hc M U
  set Δ := P.natΔ L K xd σ0sq
  set Cv := P.noisyCov L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ
  obtain ⟨RH, hdec⟩ := h.etaDecay_53m
  obtain ⟨Cη, RH', hN⟩ := h.base.nuis
  have hγ : (d : ℝ) < 2 * γ' := hN.gt
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hcp := h.base.c_pos
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  have hfi : Integrable P.f0 := P.integrable_exp _ _
  have hfe : ∀ ω, P.f0 (-ω) = P.f0 ω := fun ω => by simp only [NlBetaFamily.f0]; rw [P.even]
  have hη0' : P.η0 ∈ H' := hN.sub h.base.η0mem
  have hϑ0' : P.ϑ0 ∈ Θ' := h.base.ϑ0_mem_52m
  -- `C ≥ 0`
  have hC0 : 0 ≤ C := by
    have h2 := (h.base.twoSided P.ϑ0 hϑ0' P.η0 hη0' 0).2
    have hp : 0 < (1 + ‖(0 : EuclideanSpace ℝ (Fin d))‖) ^ (-(2 * P.ϑ0 P.iβ)) := Real.rpow_pos_of_pos (by simp) _
    by_contra hneg
    have : C * (1 + ‖(0 : EuclideanSpace ℝ (Fin d))‖) ^ (-(2 * P.ϑ0 P.iβ)) < 0 :=
      mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hp
    linarith [Real.exp_pos (P.ℓ P.ϑ0 P.η0 0)]
  set Bη := max (C * RH) 0 with hBη
  have hBη0 : 0 ≤ Bη := le_max_right _ _
  set e := (2 * γ' - d) / 2 with he
  have he0 : 0 < e := by rw [he]; linarith
  set G0 := (Real.exp Bη * Bη) ^ 2 * (C / c) ^ 2 with hG0
  have hG00 : 0 ≤ G0 := by positivity
  obtain ⟨C₀, hC₀, hch⟩ := Christoffel.christDens_le hD (P.C0 / P.c0) (2 * P.β0) (by
    have := P.c0_pos; have := P.C0_pos; positivity)
  have hfr : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hde : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < d + e := by rw [hfr]; linarith
  have hwi : Integrable (fun ω : EuclideanSpace ℝ (Fin d) => (1 + ‖ω‖) ^ (-((d : ℝ) + e))) :=
    integrable_one_add_norm hde
  set Iw := ∫ ω : EuclideanSpace ℝ (Fin d), (1 + ‖ω‖) ^ (-((d : ℝ) + e)) with hIw
  refine ⟨G0 * C₀ * Iw, ?_⟩
  obtain ⟨hLt, -, -, -⟩ := trunc_natural_52m P.dim_lt hLn hK
  filter_upwards [hLt.eventually_ge_atTop (max 1 (8 / e))] with n hLn' u hu η hη
  have hL1 : 1 ≤ L n := (le_max_left _ _).trans hLn'
  have hL0 : 0 < L n := by linarith
  have hLe : 8 / L n ≤ e := by
    rw [div_le_iff₀ hL0]
    have := (le_max_right 1 (8 / e)).trans hLn'
    rw [div_le_iff₀ he0] at this
    linarith
  -- the point `ϑ = ϑ(n,u)`
  set θ := P.cpt L Δ n u with hθ
  have hθΘ : θ ∈ Θ := by
    have h1 := hu.1.1
    rw [← P.cpt_toLp_52m] at h1
    simpa [θ] using h1
  have hθ' : θ ∈ Θ' := h.base.sub hθΘ
  have hηH' : η ∈ H' := hN.sub hη
  have hβ : |θ P.iβ - P.β0| < 2 / L n := by
    rw [hθ, cpt_beta_53h]
    exact hu.2
  -- the symbol `g` of the nuisance perturbation
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => (Cv.F n u η ω - Cv.F n u P.η0 ω) / P.f0 ω with hg
  have hgm : Measurable g := by
    have h1 : Measurable (Cv.F n u η) := (P.meas _ _).exp
    have h2 : Measurable (Cv.F n u P.η0) := (P.meas _ _).exp
    exact (h1.sub h2).div P.f0_meas
  have hgf : ∀ ω, g ω * P.f0 ω = Cv.F n u η ω - Cv.F n u P.η0 ω := fun ω => by
    simp only [g]; field_simp [(hf0 ω).ne']
  -- the pointwise bound
  have hgpt : ∀ ω, g ω ^ 2 ≤ G0 * (1 + ‖ω‖) ^ (-((d : ℝ) + e)) := fun ω => by
    set x := ‖ω‖
    have hx : 0 ≤ x := norm_nonneg ω
    have hx1 : 0 < 1 + x := by linarith
    have hx1' : 1 ≤ 1 + x := by linarith
    set y := P.ℓ θ η ω - P.ℓ θ P.η0 ω with hy
    have hw0 : 0 ≤ GaussianLean.R1.wP γ' ω := by unfold GaussianLean.R1.wP; positivity
    have hyb : |y| ≤ Bη * GaussianLean.R1.wP γ' ω :=
      (hdec θ hθ' η hηH' ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0)
    have hw1 : GaussianLean.R1.wP γ' ω ≤ 1 := by
      unfold GaussianLean.R1.wP
      exact Real.rpow_le_one_of_one_le_of_nonpos hx1' (by linarith)
    have hy1 : |y| ≤ Bη := hyb.trans (mul_le_of_le_one_right hBη0 hw1)
    -- `|e^y − 1| ≤ e^{|y|}|y|`
    have hexp : |Real.exp y - 1| ≤ Real.exp Bη * (Bη * GaussianLean.R1.wP γ' ω) := by
      have h1 : |Real.exp y - 1| ≤ Real.exp |y| * |y| := by
        rcases le_total 0 y with hy0 | hy0
        · rw [abs_of_nonneg hy0, abs_of_nonneg (by linarith [Real.add_one_le_exp y])]
          have h2 := Real.add_one_le_exp (-y)
          rw [Real.exp_neg] at h2
          have hey := Real.exp_pos y
          have : Real.exp y * (1 - y) ≤ 1 := by
            have := mul_le_mul_of_nonneg_left h2 hey.le
            rw [mul_inv_cancel₀ hey.ne'] at this
            nlinarith
          nlinarith
        · rw [abs_of_nonpos hy0, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 hy0])]
          have h2 := Real.add_one_le_exp y
          have : 1 ≤ Real.exp (-y) := Real.one_le_exp (by linarith)
          nlinarith
      refine h1.trans (mul_le_mul (Real.exp_le_exp.2 hy1) hyb (abs_nonneg _) (Real.exp_pos _).le)
    -- `f_{u,η₀}/f₀ ≤ (C/c)(1+|ω|)^{4/L}`
    have hrat : Real.exp (P.ℓ θ P.η0 ω) / P.f0 ω ≤ C / c * (1 + x) ^ (4 / L n) := by
      have hup := (h.base.twoSided θ hθ' P.η0 hη0' ω).2
      have hlo := (h.base.twoSided P.ϑ0 hϑ0' P.η0 hη0' ω).1
      rw [P.β0_eq] at hlo
      have hf0' : P.f0 ω = Real.exp (P.ℓ P.ϑ0 P.η0 ω) := rfl
      rw [div_le_iff₀ (hf0 ω), hf0']
      have hpw : (1 + x) ^ (-(2 * θ P.iβ)) ≤ (1 + x) ^ (4 / L n) * (1 + x) ^ (-(2 * P.β0)) := by
        rw [← Real.rpow_add hx1]
        refine Real.rpow_le_rpow_of_exponent_le hx1' ?_
        have := (abs_lt.1 hβ).1
        have : 4 / L n = 2 * (2 / L n) := by ring
        linarith
      calc Real.exp (P.ℓ θ P.η0 ω) ≤ C * (1 + x) ^ (-(2 * θ P.iβ)) := hup
        _ ≤ C * ((1 + x) ^ (4 / L n) * (1 + x) ^ (-(2 * P.β0))) := mul_le_mul_of_nonneg_left hpw hC0
        _ = C / c * (1 + x) ^ (4 / L n) * (c * (1 + x) ^ (-(2 * P.β0))) := by field_simp
        _ ≤ C / c * (1 + x) ^ (4 / L n) * Real.exp (P.ℓ P.ϑ0 P.η0 ω) :=
            mul_le_mul_of_nonneg_left hlo (by positivity)
    have hgω : g ω = (Real.exp y - 1) * (Real.exp (P.ℓ θ P.η0 ω) / P.f0 ω) := by
      simp only [g, hy]
      show (Real.exp (P.ℓ θ η ω) - Real.exp (P.ℓ θ P.η0 ω)) / P.f0 ω = _
      rw [Real.exp_sub]
      field_simp [(hf0 ω).ne', (Real.exp_pos (P.ℓ θ P.η0 ω)).ne']
    have hrat0 : 0 ≤ Real.exp (P.ℓ θ P.η0 ω) / P.f0 ω := div_nonneg (Real.exp_pos _).le (hf0 ω).le
    have habs : |g ω| ≤ Real.exp Bη * (Bη * GaussianLean.R1.wP γ' ω) * (C / c * (1 + x) ^ (4 / L n)) := by
      rw [hgω, abs_mul, abs_of_nonneg hrat0]
      exact mul_le_mul hexp hrat (by positivity) (by positivity)
    have hw2 : GaussianLean.R1.wP γ' ω ^ 2 * ((1 + x) ^ (4 / L n)) ^ 2 ≤ (1 + x) ^ (-((d : ℝ) + e)) := by
      unfold GaussianLean.R1.wP
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx1.le, ← Real.rpow_mul hx1.le,
        ← Real.rpow_add hx1]
      refine Real.rpow_le_rpow_of_exponent_le hx1' ?_
      push_cast
      have : 4 / L n * 2 = 8 / L n := by ring
      rw [this]
      linarith
    calc g ω ^ 2 = |g ω| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.exp Bη * (Bη * GaussianLean.R1.wP γ' ω) * (C / c * (1 + x) ^ (4 / L n))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = G0 * (GaussianLean.R1.wP γ' ω ^ 2 * ((1 + x) ^ (4 / L n)) ^ 2) := by rw [hG0]; ring
      _ ≤ G0 * (1 + x) ^ (-((d : ℝ) + e)) := mul_le_mul_of_nonneg_left hw2 hG00
  -- integrability of `g²f₀`
  have hw1 : ∀ ω : EuclideanSpace ℝ (Fin d), (1 + ‖ω‖) ^ (-((d : ℝ) + e)) ≤ 1 := fun ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have hg2 : Integrable (fun ω => g ω ^ 2 * P.f0 ω) := by
    refine (hfi.const_mul G0).mono' ((hgm.pow_const 2).mul P.f0_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 ω).le)]
    calc g ω ^ 2 * P.f0 ω ≤ (G0 * (1 + ‖ω‖) ^ (-((d : ℝ) + e))) * P.f0 ω :=
          mul_le_mul_of_nonneg_right (hgpt ω) (hf0 ω).le
      _ ≤ G0 * P.f0 ω := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hG00 (hw1 ω)) (hf0 ω).le
  -- the noisy design density is bounded
  set k : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => gramDensEps volume (xd n) P.f0 σ0sq ω with hkdef
  have hk0 : ∀ ω, 0 ≤ k ω := gramDensEps_nonneg (μ := volume) (xd n) (fun ω => (hf0 ω).le) hfi hσ
  have hkC : ∀ ω, k ω ≤ C₀ := fun ω => by
    have h1 := (gramDensEps_le_christDens (xd n) hfi (fun ω => (hf0 ω).le) hfe hσ ω).trans
      (hch P.f0 hf0 P.f0_meas P.ratio0 _ (fun t ht => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j) ω)
    exact (ENNReal.ofReal_le_ofReal_iff hC₀).1 h1
  -- the matrix identity
  have hS : hc.cov.Sig n u.ofLp η - hc.cov.Sig n u.ofLp hc.cov.η₀ =
      specCov volume (xd n) (fun ω => g ω * P.f0 ω) := by
    show (specCov volume (xd n) (Cv.F n u η) + Cv.nv n u • 1) -
      (specCov volume (xd n) (Cv.F n u P.η0) + Cv.nv n u • 1) = _
    rw [add_sub_add_right_eq_sub, ← specCov_sub' (xd n) (Cv.F_int n u η) (Cv.F_int n u P.η0)]
    congr 1
    funext ω
    exact (hgf ω).symm
  have hE : hc.cov.Ef n u.ofLp η - hc.cov.Ef n u.ofLp hc.cov.η₀ =
      hc.cov.wh n hc.cov.η₀ * (hc.cov.Sig n u.ofLp η - hc.cov.Sig n u.ofLp hc.cov.η₀) *
        (hc.cov.wh n hc.cov.η₀)ᵀ := by
    simp only [CovData.Ef, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hE, ← trace_whiten₂ (hc.cov.wh_whiten n hc.cov.η₀), hS]
  have hT := P2CovData.trace_specCov_sq_le (C := Cv) n (P.noisy_F_zero L K xd _ _ σ0sq hσ n) hf0 P.f0_meas hgm hg2
  refine hT.trans ?_
  have hdom : ∀ ω, g ω ^ 2 * k ω ≤ G0 * C₀ * (1 + ‖ω‖) ^ (-((d : ℝ) + e)) := fun ω => by
    calc g ω ^ 2 * k ω ≤ (G0 * (1 + ‖ω‖) ^ (-((d : ℝ) + e))) * C₀ :=
          mul_le_mul (hgpt ω) (hkC ω) (hk0 ω) (by positivity)
      _ = G0 * C₀ * (1 + ‖ω‖) ^ (-((d : ℝ) + e)) := by ring
  calc ∫ ω, g ω ^ 2 * gramDensEps volume (Cv.x n) P.f0 Cv.σ0sq ω
      ≤ ∫ ω, G0 * C₀ * (1 + ‖ω‖) ^ (-((d : ℝ) + e)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
          (hwi.const_mul _) (Eventually.of_forall hdom)
    _ = G0 * C₀ * Iw := by rw [integral_const_mul]


variable (P)
variable (D2ℓ) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
  (hσ : 0 < σ0sq)

set_option maxHeartbeats 8000000 in
/-- **`prop:nlbeta`(c), joint maximisation over the compact `H`, general family, `hdiff` discharged**: as
`nlbeta_c_jointH_paper_53m`, with the Hilbert–Schmidt nuisance bound derived from the package extension
(`NlBetaAssH_53m.hdiff_53m`). Remaining named inputs: (FarH), (d3H), (ChH). -/
theorem nlbeta_c_jointH_paper_hd_53m (h : P.NlBetaAssH_53m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    ∀ {D₂ : Set (EuclideanSpace ℝ (Fin d))}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m →
    2 * P.β0 < 2 * (m : ℝ) + 2 → closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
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
    -- (ChH)
    (∀ {c' : ℝ}, 0 < c' → ∀ {ε' : ℝ≥0∞}, 0 < ε' → ∃ T : ℝ, ∀ᶠ n in atTop,
      multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀) {y | ∃ u ∈ {u : Fin (q + 1) → ℝ | WithLp.toLp 2 u ∈
        P2near M (Fin.castSucc P.iβ) L 2 U n}, T < ‖u‖ ∧ ∃ η ∈ H, c' * ‖u‖ ^ 2 ≤
          |(1 / 2) * (quadForm ((hc.cov.wh n hc.cov.η₀)ᵀ * hc.cov.chaosMat n u η * hc.cov.wh n hc.cov.η₀) y -
            (hc.cov.chaosMat n u η).trace)|} ≤ ε') →
    ∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := nlbeta_c_jointH_paper_53m P D2ℓ L K xd σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE D₂ hD₂ m hmd hβm hm Ch hCh hfill hc M U hfar hd3 hChH
  obtain ⟨Cd, hCd⟩ := h.hdiff_53m L K xd σ0sq hσ hd hD hxD hLn hK S κ Cs A0 wN Cn
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE hD₂ m hmd hβm hm hCh hfill hfar hd3 hCd hChH

end NlBetaFamily

end MLEJets.NlBeta

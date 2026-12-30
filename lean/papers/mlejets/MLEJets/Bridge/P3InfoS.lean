import MLEJets.Bridge.P3CentSym
import MLEJets.Bridge.P3InfoFoldedEnv
import MLEJets.GridEnvelopesCrit
import MLEJets.Bridge.ComposePart3Env
import MLEJets.GridTaper.FoldGridHyp
import GaussianLean.Lattice.GridGeometry

/-!
# `thm:infoS`: the information theorem in centred coordinates

Paper: `supp/part3.tex`, Section `sec:unknown`, Theorem `thm:infoS` (Assumptions `ass:E`, `ass:F`, the first part of
`ass:G`, the log-scale structure `L(τ,θ,β) = τ + L(0,θ,β)` of the *Model* paragraph).

* `GridEnvSys.mono`: an envelope system with growth exponent `A` is one with any exponent `A' ≥ A` (`M ≥ 0`);
* `pd_neg_of_even`, `centSym_neg`, `measurable_centSym`: evenness and measurability of the centred scores;
* `integral_centEnv_sq_pos`, `centJ_pos`: `∫_{C_h}(M^h_a)² > 0`, hence `J_{h,aa} > 0` from the first part of G;
* `P3_thm_infoS`: `Δ_h(I_h - J_h)Δ_h → 0` for the centred model `centModel` (the Gaussian grid model of
  `F^c(·;ϑ^c) = (f_{A_hϑ^c})_h`), with `J_h = (c_D/2)∫_{C_h}ssᵀ`, `s = centSym`, `Δ_h = diag(J_h)^{-1/2}`;
* `centDelta`, `P3_thm_infoS'`: the same with the norming `Δ_h` built in.
-/

namespace MLEJets

open Real MeasureTheory Filter Topology GaussianLean

variable {d : ℕ}

/-- An envelope system with growth exponent `A` has every exponent `A' ≥ A` (nonnegative envelopes). -/
theorem GridEnvSys.mono {h : ℕ → ℝ} {M : ℕ → (Fin d → ℝ) → ℝ} {Δ : ℕ → ℝ} {A A' : ℝ}
    (hS : GridEnvSys (d := d) h M Δ A) (hAA : A ≤ A') (hM : ∀ n ω, 0 ≤ M n ω) :
    GridEnvSys (d := d) h M Δ A' := by
  obtain ⟨C, hC⟩ := hS.e1
  refine ⟨⟨max C 0, fun n ω ξ => ?_⟩, hS.e2, hS.e3a, hS.e3b, hS.e4⟩
  have h1 : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have hp : (1 + ‖ξ‖) ^ A ≤ (1 + ‖ξ‖) ^ A' := Real.rpow_le_rpow_of_exponent_le h1 hAA
  have hp0 : 0 ≤ (1 + ‖ξ‖) ^ A := by positivity
  calc M n (ω + ξ) ≤ C * (1 + ‖ξ‖) ^ A * M n ω := hC n ω ξ
    _ ≤ max C 0 * (1 + ‖ξ‖) ^ A * M n ω :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hp0) (hM n ω)
    _ ≤ max C 0 * (1 + ‖ξ‖) ^ A' * M n ω :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (le_max_right _ _)) (hM n ω)

end MLEJets

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton MLEJets.Partials19b
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Evenness of the log-scores at the truth, from evenness of `f_ϑ` on the open set `U`. -/
lemma pd_neg_of_even {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (heven : ∀ x ∈ U, ∀ ω, Real.exp (L x (-ω)) = Real.exp (L x ω)) (v : Jet p) (ω : Fin d → ℝ) :
    pd L x₀ v (-ω) = pd L x₀ v ω := by
  unfold pd
  have hc : Continuous fun t : ℝ => x₀ + t • v := continuous_const.add (continuous_id.smul continuous_const)
  have hn : {t : ℝ | x₀ + t • v ∈ U} ∈ 𝓝 (0 : ℝ) :=
    (hU.preimage hc).mem_nhds (by simpa using hx₀)
  refine Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset hn fun t ht => ?_)
  exact Real.exp_injective (heven _ ht ω)

/-- The centred scores are even. -/
lemma centSym_neg {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} (hE : AssE L x₀ U)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (h : ℝ) (a : Fin (p + 2)) (ω : Fin d → ℝ) :
    centSym L x₀ h a (-ω) = centSym L x₀ h a ω := by
  have hf : ∀ η : Fin d → ℝ, Real.exp (L x₀ (-η)) = Real.exp (L x₀ η) := hE.even x₀ hx₀
  unfold centSym
  rw [foldSum_neg_of_even (g := fun η => Real.exp (L x₀ η)) hf,
    foldSum_neg_of_even (g := fun η => Real.exp (L x₀ η) * pd L x₀ (centLin h (EuclideanSpace.single a 1)) η)
      (fun η => by rw [hf, pd_neg_of_even hU hx₀ hE.even])]

/-- Measurability of the centred scores. -/
lemma measurable_centSym {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U) (h : ℝ) (a : Fin (p + 2)) :
    Measurable (centSym L x₀ h a) := by
  set w := centLin h (EuclideanSpace.single a (1 : ℝ))
  have e : (fun ω => pd L x₀ w ω) = fun ω => w.1 * pd L x₀ eTau ω + ∑ j, w.2.1 j * pd L x₀ (eTh j) ω +
      w.2.2 * pd L x₀ eBe ω := funext fun ω =>
    pd_eq_comb (((hF.smooth ω).contDiffAt (hU.mem_nhds hx₀)).differentiableAt (by norm_num)) w
  obtain ⟨r0, r1, r2, r3⟩ := hF.regular
  have hc : Continuous (fun ω => pd L x₀ w ω) := by
    rw [e]
    exact ((continuous_const.mul r1.continuous).add (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (r2 j).continuous)).add (continuous_const.mul r3.continuous)
  have hg : Measurable fun ω => Real.exp (L x₀ ω) * pd L x₀ w ω :=
    ((Real.continuous_exp.comp r0.continuous).mul hc).measurable
  unfold centSym
  exact (measurable_foldSum hg h).div (measurable_foldSum (measurable_f0 hF) h)

/-- `∫_{C_h}(M^h_a)² > 0`. -/
lemma integral_centEnv_sq_pos {γ : Fin p → ℝ} (hγ : ∀ j, 0 ≤ γ j) (hd : 1 ≤ d) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (a : Fin (p + 2)) : 0 < ∫ ω in gridCube (d := d) h 0, centEnv γ h a ω ^ 2 := by
  -- a lower envelope `m_{γ'}` with `γ' = 0` (for `τ`, `β`) or `γ_j`
  have key : ∀ γ' : ℝ, 0 ≤ γ' → (∀ ω : Fin d → ℝ, mEnv h γ' ω ≤ centEnv γ h a ω) →
      0 < ∫ ω in gridCube (d := d) h 0, centEnv γ h a ω ^ 2 := by
    intro γ' hγ' hle
    have hL := integral_mEnv_sq_lower (d := d) hd hh hh1 hγ'
    have hp := pi_pos
    have hL0 : 0 < (h ^ γ' / (1 + π) ^ γ') ^ 2 * (π / h) ^ d := by positivity
    refine hL0.trans_le (hL.trans ?_)
    refine setIntegral_mono_on ?_ ?_ (gridCube_measurable _ _) fun ω _ => ?_
    · exact integrableOn_gridCube ((continuous_mEnv _ _).pow 2) _ _
    · exact integrableOn_gridCube ((continuous_centEnv hh a).pow 2) _ _
    · exact pow_le_pow_left₀ (mEnv_nonneg _ _ _) (hle ω) 2
  have h0 : ∀ ω : Fin d → ℝ, mEnv h 0 ω = 1 := fun ω => by simp [mEnv]
  induction a using Fin.cases with
  | zero => exact key 0 le_rfl fun ω => by rw [h0, centEnv_tau]
  | succ b =>
    induction b using Fin.lastCases with
    | last => exact key 0 le_rfl fun ω => by rw [h0, centEnv_beta]; exact one_le_LambdaBar _ _ _
    | cast j => exact key (γ j) (hγ j) fun ω => by rw [centEnv_theta]

/-- `J_{h,aa} > 0` from the first part of Assumption G. -/
lemma centJ_pos {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {γ : Fin p → ℝ} (hγ : ∀ j, 0 ≤ γ j) (hd : 1 ≤ d)
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {cD C : ℝ} (hcD : 0 < cD) (a : Fin (p + 2))
    (hG : ∫ ω in gridCube (d := d) h 0, centEnv γ h a ω ^ 2 ≤
      C * (cD / 2 * ∫ ω in gridCube (d := d) h 0, centSym L x₀ h a ω * centSym L x₀ h a ω)) :
    0 < cD / 2 * ∫ ω in gridCube (d := d) h 0, centSym L x₀ h a ω * centSym L x₀ h a ω := by
  have hJ0 : 0 ≤ cD / 2 * ∫ ω in gridCube (d := d) h 0, centSym L x₀ h a ω * centSym L x₀ h a ω :=
    mul_nonneg (by positivity) (integral_nonneg fun ω => mul_self_nonneg _)
  rcases hJ0.lt_or_eq with hlt | heq
  · exact hlt
  · have := integral_centEnv_sq_pos (d := d) hγ hd hh hh1 a
    rw [← heq, mul_zero] at hG
    linarith

/-- **`thm:infoS`** (`supp/part3.tex`): under Assumptions E, F, the log-scale structure `L(τ,θ,β) = τ + L(0,θ,β)`
(convex open `U ∋ ϑ₀`), the first part of Assumption G (`∫_{C_h}(M^h_a)² ≤ CJ_{h,aa}`) and the grid setting
(`d ≥ 1`, `0 < h ≤ 1`, `h → 0`, design `G_h = hℤ^d ∩ D`), the centred Gaussian grid model
`F^c(·;ϑ^c) = (f_{A_hϑ^c})_h` (`centModel`) with `Δ_h = diag(J_h)^{-1/2}`, `J_h = (c_D/2)∫_{C_h}ssᵀ`, `s = centSym`,
satisfies `Δ_h(I_h - J_h)Δ_h → 0`. Here `I_h` is the Fisher information of the grid data in the centred coordinates
(`Info` of the model, the information of `u ↦ N(0, Σ[F^c(·;ϑ₀^c+Δ_hu)])`). -/
theorem P3_thm_infoS {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hd : 1 ≤ d)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    (Aₜ : P3Atoms (p + 2) r
      (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.N)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hΔdef : ∀ n a, Δ n a = ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
      ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω) ^ (-(1 : ℝ) / 2))
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω)) :
    let Mo := (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.toModel Aₜ
    Tendsto (fun n => P3norm (Mo.Δ n) (Mo.Info n 0 Mo.η0 -
      p3JmatS h (fun n a => centSym L x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 0) := by
  intro Mo
  set M := centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm with hMdef
  set cD := (volume (closure Dd)).toReal / (2 * π) ^ d with hcDdef
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hγ : ∀ j, 0 ≤ γ j := fun j => (hF.order j).1
  obtain ⟨CF, c₀, C₀, hFG⟩ := assEF_gridHyp (d := d) hE hF
  obtain ⟨CF', Cg, hFf⟩ := assEF_p3PcFactsHyp (d := d) hE hF
  obtain ⟨K, hK, hKb⟩ := centSym_bounds (d := d) (γ := γ) hE hF hU hx₀ hLS
  obtain ⟨c, C, hc, -, hb⟩ := assE_sup (d := d) hE
  have hs : (d : ℝ) < 2 * x₀.2.2 := by linarith [hE.decay]
  have hfpos : ∀ n ω, 0 < foldSum (h n) (fun η => Real.exp (L x₀ η)) ω := fun n ω =>
    foldSum_pos_of_pos (fun η => Real.exp_pos _) (fun η => (hb η).2) hs (hh n) ω
  obtain ⟨CG, hCG⟩ := hG
  have hJ : ∀ n a, 0 < cD / 2 * ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω :=
    fun n a => centJ_pos hγ hd (hh n) (hh1 n) hcD a (hCG n a)
  have hEven : ∀ η : Fin d → ℝ, Real.exp (L x₀ (-η)) = Real.exp (L x₀ η) := hE.even x₀ hx₀
  -- the envelope systems, with the common growth exponent `A = max 1 (d/2)`
  set A : ℝ := max 1 ((d : ℝ) / 2) with hAdef
  have hA0 : 0 ≤ A := le_max_of_le_left zero_le_one
  have hΔsq : ∀ n a, Δ n a ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤ CG := by
    intro n a
    have hJn := hJ n a
    have e : Δ n a ^ 2 = (cD / 2 * ∫ ω in gridCube (d := d) (h n) 0,
        centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω)⁻¹ := by
      rw [hΔdef, ← rpow_natCast, ← rpow_mul hJn.le]; rw [show (-(1:ℝ) / 2 * ((2:ℕ):ℝ)) = -1 by norm_num, rpow_neg_one]
    rw [e, inv_mul_le_iff₀ hJn, mul_comm]; exact hCG n a
  have henv : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) A := by
    intro a
    induction a using Fin.cases with
    | zero =>
      have e : (fun n => centEnv γ (h n) (0 : Fin (p + 2))) = fun n => mEnv (d := d) (h n) 0 := by
        funext n ω; simp [mEnv]
      rw [e]
      refine pc_env hd le_rfl hA0 hh hh1 (fun n => hΔ n 0) (C := CG) (fun n => ?_)
        (tendsto_integral_mEnv_sq hd le_rfl (by norm_num) hh hh1 htend)
      have := hΔsq n 0
      simpa [mEnv] using this
    | succ b =>
      induction b using Fin.lastCases with
      | last =>
        have e : (fun n => centEnv γ (h n) (Fin.succ (Fin.last p))) =
            fun n => LambdaBar (h n) (dualLattice (d := d) (h n)) := by
          funext n ω; rw [centEnv_beta]
        rw [e]
        refine (gridEnvSys_LambdaBar_of_J hd hh hh1 htend (fun n => hJ n _) (fun n => hΔdef n _)
          (C := CG) fun n => ?_).mono (le_max_left _ _) fun n ω => (zero_le_one.trans (one_le_LambdaBar _ _ _))
        have := hCG n (Fin.succ (Fin.last p))
        simpa only [centEnv_beta] using this
      | cast j =>
        have e : (fun n => centEnv γ (h n) (Fin.succ (Fin.castSucc j))) = fun n => mEnv (d := d) (h n) (γ j) := by
          funext n ω; rw [centEnv_theta]
        rw [e]
        refine pc_env hd (hγ j) ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 ?_ |>.trans (le_max_right _ _))
          hh hh1 (fun n => hΔ n _) (C := CG) (fun n => ?_)
          (tendsto_integral_mEnv_sq hd (hγ j) (by linarith [(hF.order j).2]) hh hh1 htend)
        · linarith [(hF.order j).2]
        · have := hΔsq n (Fin.succ (Fin.castSucc j))
          simpa only [centEnv_theta] using this
  -- the derivative of the symbols on `{ω ∈ C_h : |ω| ≥ 1}`
  set S : ℕ → Fin (p + 2) → (Fin d → ℝ) → ℝ := fun n a => centSym L x₀ (h n) a with hSdef
  set s' : ℕ → Fin (p + 2) → E → E →L[ℝ] ℝ := fun n a y => fderiv ℝ (fun ω : E => S n a (WithLp.ofLp ω)) y
  have hsd' : ∀ n a, ∀ y ∈ {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖},
      HasFDerivAt (fun ω : E => S n a (WithLp.ofLp ω)) (s' n a y) y ∧
        ‖s' n a y‖ ≤ K * centEnv γ (h n) a (WithLp.ofLp y) * mEnv (h n) 1 (WithLp.ofLp y) := by
    intro n a y hy
    have hyn := norm_ofLp_le_of_mem_Ch hy.1 (hh n)
    have hy0 : WithLp.ofLp y ≠ 0 := by
      intro h0
      have : y = 0 := by simpa using congrArg (WithLp.toLp 2) h0
      have h2 := hy.2; rw [this, norm_zero] at h2; linarith
    obtain ⟨D, hD, hDb⟩ := ((hKb (h n) (hh n) (hh1 n) a (WithLp.ofLp y)).2) hyn hy0
    have hD' : HasFDerivAt (fun ω : E => S n a (WithLp.ofLp ω)) (D.comp ofLpCLM) y :=
      hD.comp y ofLpCLM.hasFDerivAt
    have he : s' n a y = D.comp ofLpCLM := hD'.fderiv
    refine ⟨he ▸ hD', ?_⟩
    rw [he]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) norm_ofLpCLM_le).trans hDb)
  have hx : ∀ n, Function.Injective (M.toFoldCov.x n) := fun n i j hij =>
    hm n (smul_zE_injective (hh n).ne' hij)
  exact P3_thm_info_folded_env M.toFoldCov Aₜ (S := S) (fun h => foldE h fun ω => Real.exp (L x₀ ω)) hFf hFG
    (fun h' ω => foldE_neg_of_even hEven ω) (fun n k ω => foldE_add_dual _ _ k ω) hh hh1 htend
    (fun n => centModel_F_zero hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm n η0)
    (fun n a ω _ => by
      rw [centModel_dF]
      show foldSum (h n) _ (WithLp.ofLp ω) = centSym L x₀ (h n) a (WithLp.ofLp ω) *
        foldSum (h n) (fun η => Real.exp (L x₀ η)) (WithLp.ofLp ω)
      unfold centSym
      rw [div_mul_cancel₀ _ (hfpos n _).ne'])
    hx hDm hDd hDd0 hDf
    (fun n j => ⟨(hgrid n _).2 ⟨j, rfl⟩, m n j, by rw [latticePt_eq_smul_zE]; rfl⟩)
    (fun n k hk => by
      rw [latticePt_eq_smul_zE] at hk
      obtain ⟨j, hj⟩ := (hgrid n k).1 hk
      exact ⟨j, by rw [latticePt_eq_smul_zE, ← hj]; rfl⟩)
    (fun n => (centModel_F_zero hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm n η0) ▸
      M.toFoldCov.F_int n 0 η0)
    (fun n a => measurable_centSym hF hU hx₀ _ a) (fun n a ω => centSym_neg hE hU hx₀ _ a ω)
    (Me := fun n a => centEnv γ (h n) a) (fun n a ω => centEnv_nonneg _ a ω)
    (fun n a => continuous_centEnv (hh n) a) (fun n => centEnv_bdd hγ (hh n) (hh1 n)) hK
    (fun n a ω => (hKb (h n) (hh n) (hh1 n) a ω).1) s'
    (fun n a y hy => (hsd' n a y hy).1.hasFDerivWithinAt) (fun n a y hy => (hsd' n a y hy).2) hA0 henv
    (fun n a => ⟨hJ n a, hΔdef n a⟩)

/-- The norming `Δ_{h,aa} = J_{h,aa}^{-1/2}`, `J_{h,aa} = (c_D/2)∫_{C_h}s_a²`, `c_D = |D̄|(2π)^{-d}`. -/
noncomputable def centDelta (Dd : Set E) (L : Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (h : ℕ → ℝ) (n : ℕ)
    (a : Fin (p + 2)) : ℝ :=
  ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
    ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω) ^ (-(1 : ℝ) / 2)

lemma centDelta_pos {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hF : AssF L x₀ U γ) (hd : 1 ≤ d) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) {Dd : Set E}
    (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω)) (n : ℕ)
    (a : Fin (p + 2)) : 0 < centDelta Dd L x₀ h n a := by
  obtain ⟨C, hC⟩ := hG
  exact rpow_pos_of_pos (centJ_pos (fun j => (hF.order j).1) hd (hh n) (hh1 n)
    (div_pos hDd0 (pow_pos (by positivity) _)) a (hC n a)) _

/-- **`thm:infoS`**, with the norming `Δ_h = diag(J_h)^{-1/2}` built in (`centDelta`): no hypothesis beyond
Assumptions E, F, the first part of G, the log-scale structure, and the setting (`d ≥ 1`, the grid `G_h = hℤ^d ∩ D`
with `0 < h ≤ 1`, `h → 0`, `D` bounded measurable with `|∂D| = 0`, `|D̄| > 0`). -/
theorem P3_thm_infoS' {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hd : 1 ≤ d)
    (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    (Aₜ : P3Atoms (p + 2) r (centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
      (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm).toFoldCov.toCovData.N) :
    let Mo := (centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
      (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm).toFoldCov.toCovData.toModel Aₜ
    Tendsto (fun n => P3norm (Mo.Δ n) (Mo.Info n 0 Mo.η0 -
      p3JmatS h (fun n a => centSym L x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 0) :=
  P3_thm_infoS hE hF hU hUc hx₀ hLS hd N η0 _ noise h m _ hh hh1 hm htend Aₜ hDm hDd hDd0 hDf hgrid
    (fun _ _ => rfl) hG

end MLEJets.Bridge

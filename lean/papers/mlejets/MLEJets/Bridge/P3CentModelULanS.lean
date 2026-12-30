import MLEJets.Bridge.P3CentModelULocal
import MLEJets.Bridge.P3LanS

/-!
# `thm:infoS`, `thm:lanS` for the unclipped centred model

Paper: `supp/part3.tex`, `thm:infoS`, `thm:lanS` (E–G case, unknown smoothness).

Re-run on `centModelU` (`Θ'ₙ = A_h⁻¹U`) of `P3_thm_infoS`, `P3_thm_infoS'` (`P3InfoS.lean`) and `P3_thm_lanS`
(`P3LanS.lean`). The information only reads the model at `ϑ₀` (`centModelU_F_zero`, `centModelU_dF`); `LocalM` is
`centModelU_localM_Cs` with `C_s = max(C_b,1)`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton MLEJets.Partials19b
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel GaussianLean.L2Compression

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The folded scores of `centModelU`: `dF_a = (e^{L(ϑ₀)}∂_{A_he_a}L(ϑ₀))_h`. -/
lemma centModelU_dF {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (n : ℕ) (η : P3Vec r) (a : Fin (p + 2)) :
    (centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.dF n η a =
      foldE (h n) (fun ω => Real.exp (L x₀ ω) *
        pd L x₀ (centLin (h n) (EuclideanSpace.single a 1)) ω) := by
  show foldE (h n) (fun ω => Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω) *
    pd L (cent x₀.2.2 (h n) (ofJet x₀)) (centLin (h n) (EuclideanSpace.single a 1)) ω) = _
  rw [cent_ofJet]

/-- **`thm:infoS`** (`supp/part3.tex`): under Assumptions E, F, the log-scale structure `L(τ,θ,β) = τ + L(0,θ,β)`
(convex open `U ∋ ϑ₀`), the first part of Assumption G (`∫_{C_h}(M^h_a)² ≤ CJ_{h,aa}`) and the grid setting
(`d ≥ 1`, `0 < h ≤ 1`, `h → 0`, design `G_h = hℤ^d ∩ D`), the centred Gaussian grid model
`F^c(·;ϑ^c) = (f_{A_hϑ^c})_h` (`centModelU`) with `Δ_h = diag(J_h)^{-1/2}`, `J_h = (c_D/2)∫_{C_h}ssᵀ`, `s = centSym`,
satisfies `Δ_h(I_h - J_h)Δ_h → 0`. Here `I_h` is the Fisher information of the grid data in the centred coordinates
(`Info` of the model, the information of `u ↦ N(0, Σ[F^c(·;ϑ₀^c+Δ_hu)])`). -/
theorem P3_thm_infoSU {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hKi : centAssKi L U γ) (hd : 1 ≤ d)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    (Aₜ : P3Atoms (p + 2) r
      (centModelU hE hF hU hx₀ hLS hKi N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.N)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hΔdef : ∀ n a, Δ n a = ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
      ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω) ^ (-(1 : ℝ) / 2))
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω)) :
    let Mo := (centModelU hE hF hU hx₀ hLS hKi N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.toModel Aₜ
    Tendsto (fun n => P3norm (Mo.Δ n) (Mo.Info n 0 Mo.η0 -
      p3JmatS h (fun n a => centSym L x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 0) := by
  intro Mo
  set M := centModelU hE hF hU hx₀ hLS hKi N η0 Δ noise h m hΔ hh hh1 hm with hMdef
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
    (fun n => centModelU_F_zero hE hF hU hx₀ hLS hKi N η0 Δ noise h m hΔ hh hh1 hm n η0)
    (fun n a ω _ => by
      rw [centModelU_dF]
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
    (fun n => (centModelU_F_zero hE hF hU hx₀ hLS hKi N η0 Δ noise h m hΔ hh hh1 hm n η0) ▸
      M.toFoldCov.F_int n 0 η0)
    (fun n a => measurable_centSym hF hU hx₀ _ a) (fun n a ω => centSym_neg hE hU hx₀ _ a ω)
    (Me := fun n a => centEnv γ (h n) a) (fun n a ω => centEnv_nonneg _ a ω)
    (fun n a => continuous_centEnv (hh n) a) (fun n => centEnv_bdd hγ (hh n) (hh1 n)) hK
    (fun n a ω => (hKb (h n) (hh n) (hh1 n) a ω).1) s'
    (fun n a y hy => (hsd' n a y hy).1.hasFDerivWithinAt) (fun n a y hy => (hsd' n a y hy).2) hA0 henv
    (fun n a => ⟨hJ n a, hΔdef n a⟩)

/-- **`thm:infoS`**, with the norming `Δ_h = diag(J_h)^{-1/2}` built in (`centDelta`): no hypothesis beyond
Assumptions E, F, the first part of G, the log-scale structure, and the setting (`d ≥ 1`, the grid `G_h = hℤ^d ∩ D`
with `0 < h ≤ 1`, `h → 0`, `D` bounded measurable with `|∂D| = 0`, `|D̄| > 0`). -/
theorem P3_thm_infoSU' {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ) (hd : 1 ≤ d)
    (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    (Aₜ : P3Atoms (p + 2) r (centModelU hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m
      (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm).toFoldCov.toCovData.N) :
    let Mo := (centModelU hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m
      (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm).toFoldCov.toCovData.toModel Aₜ
    Tendsto (fun n => P3norm (Mo.Δ n) (Mo.Info n 0 Mo.η0 -
      p3JmatS h (fun n a => centSym L x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 0) :=
  P3_thm_infoSU hE hF hU hx₀ hLS hK hd N η0 _ noise h m _ hh hh1 hm htend Aₜ hDm hDd hDd0 hDf hgrid
    (fun _ _ => rfl) hG

/-- **`thm:lanS`** (local asymptotic normality in centred coordinates, unknown smoothness). The centred model
`F^c(·;ϑ^c) = f_{A_hϑ^c}` (`centModel`) with the paper's norming `Δ_h = diag(J_h)^{-1/2}` (`centDelta`), any atoms
`A`: `Γₙ → Γ`, and for every `u`, `log dP_{ϑ₀^c+Δ_hu}/dP_{ϑ₀^c} = uᵀZₙ - ½uᵀΓu + o_P(1)`, `Zₙ ⇝ N(0,Γ)`. Hypotheses:
Assumption E (`hE`), Assumption F (`hF`, on a convex open `U ∋ ϑ₀`), Assumption G (first part `hG`, second part
`hG2`, `hΓ`), the log-scale structure `log f = τ + log g_{θ,β}` (`hLS`), and the setting: `d ≥ 1`, the grid
`G_h = hℤ^d ∩ D` (`D` measurable, bounded, `|D̄| > 0`, `|∂D| = 0`), `0 < h ≤ 1`, `h → 0`. -/
theorem P3_thm_lanSU {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ) (hd : 1 ≤ d)
    (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd L x₀ h n a)
      (p3JmatS h (fun n a => centSym L x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centModelU hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m
      (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm).toFoldCov.toCovData.N) :
    let P := (centModelU hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m
      (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm).toFoldCov.toCovData.toModel A
    Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) ∧
    (∀ u : P3Vec (p + 2), TendstoInMeasure (P.QM P.η0) (fun n ω => P.L n u P.η0 ω - P.L n 0 P.η0 ω -
      (inner ℝ u (P.Z n P.η0 ω) - (1 / 2) * P3qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => P.Z n P.η0) atTop id (fun _ => P.QM P.η0)
      (ProbabilityTheory.multivariateGaussian 0 Γ) := by
  intro P
  set M := centModelU hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m
    (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm
  have hI := P3_thm_infoSU' hE hF hU hx₀ hLS hK hd N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG A
  have hΓn : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) := P3_Gamma_tendsto _ _ _ Γ hI hG2
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  obtain ⟨CG, hCG⟩ := hG
  have hES := centEnv_gridEnvSys_of_assF hF hd hh hh1 htend (centDelta_pos hF hd hh hh1 hDd0 ⟨CG, hCG⟩) hcD
    (fun n a => rfl) hCG
  obtain ⟨Cb, -, hLoc0⟩ := centModelU_localM_Cs hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m
    (centDelta_pos hF hd hh hh1 hDd0 ⟨CG, hCG⟩) hh hh1 hm hDd hDd0 hgrid' hES
  have hLoc := hLoc0 (max Cb 1) le_rfl
  have h0 := M.p3PaperHyp0L2_of_localM A (max Cb 1) (fun n a => (continuous_centEnv (hh n) a).measurable)
    (fun n a ω => centEnv_nonneg _ a ω)
    (fun n a => (centEnv_bdd (fun j => (hF.order j).1) (hh n) (hh1 n)).imp fun B hB ω => hB a ω)
    (hLoc (fun _ _ => 0))
  have hc := M.toFoldCov.toCovData.isCovAt_toModel A
  have hLAN := hc.lan (p3GaussCond0_of_repMat hc h0)
  exact ⟨hΓn, fun u => P.LAN_limit hLAN hΓn u, P.clt_of_LAN hLAN hΓn⟩

end MLEJets.Bridge

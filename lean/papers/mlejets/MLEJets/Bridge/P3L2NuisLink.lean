import MLEJets.Bridge.P3L2LanPaper
/-!
# Part 3: the nuisance link `HypC η → P3PaperHypNuisL2 η` on the folded model, `L²` route (known smoothness)

* `L2Rep.whiten_deriv_eq_l2Mat`: derivative consistency at any `η`: if `W⁻¹Σ(u)W⁻ᵀ = I + Eₙ(u,η)` for all `u` and
  `Σ'ₐ = ∂_{u_a}Σ(u)|₀`, then `W⁻¹Σ'ₐW⁻ᵀ = Π(∂ₐR_{0,η})Π`, under (E) at `(u,η)` near `u = 0` and bounded symbols.
* `L2Rep.repD_of_whiten`: the eventual form at the base point of `R` (for the representation of (B) at `η`).
* `P3FoldModelAB.l2RepN_ept`: (E) at `(u,η)` for the concrete representation, at every `η` with `(ϑ₀,η) ∈ Θ'` and
  every `u` with `(ϑ₀ + Δₙu, η) ∈ Θ'` (Assumption B with the `C²` clause, as `l2PcLocalSymb_of_assB` at `η₀`).
* `P3FoldModelAB.p3PaperHyp0L2_paperN`: `P3PaperHyp0L2` with `H = H'` (`repMatConcl_of_paper`, Ass. (H)(i)).
* `P3FoldModelAB.p3PaperHypNuisL2_paper`: **the nuisance link**: on the concrete model with local atoms read on
  `l2RepN (max C_b 1)`, for `η ∈ H'`, (B) at `η` (part of `HypC η`) gives `P3PaperHypNuisL2 η`.
* `P3FoldModelAB.P3_thm_nuislan_paper_AB`: `thm:nuislan` (a) second display, (b), (c) at `η ∈ H'`, given (B) at `η`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace L2Rep

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X)

/-- **Derivative consistency at `η`**: if `W⁻¹Σ(u)W⁻ᵀ = I + Eₙ(u,η)` for all `u` and `Σ'` is the `u_a`-derivative of
`Σ` at `0`, then `W⁻¹Σ'W⁻ᵀ = Π(∂ₐR_{0,η})Π`, under (E) at `(u,η)` for `u` near `0`, `r_{0,η}` bounded and bounded
envelopes. -/
theorem whiten_deriv_eq_l2Mat {n : ℕ} {a : Fin q} {η : N} {Sg : (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {W : Matrix (Fin (m n)) (Fin (m n)) ℝ} (hrep : ∀ u, W⁻¹ * Sg u * W⁻¹ᵀ = 1 + R.Eη n u η)
    {S' : Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hder : HasDerivAt (fun t : ℝ => Sg (t • (Pi.single a (1 : ℝ) : Fin q → ℝ))) S' 0)
    {s : Set (Fin q → ℝ)} (hs : s ∈ 𝓝 0) (hE : ∀ u ∈ s, R.Ept n u η)
    (hrm : ∀ u ∈ s, AEStronglyMeasurable (R.r n u η) (R.ν n)) {B : ℝ} (hr0 : BddSymb (R.ν n) (R.r n 0 η) B)
    (hdm : ∀ b, AEStronglyMeasurable (R.dr n b 0 η) (R.ν n)) {BM : ℝ}
    (hMb : ∀ b, BddSymb (R.ν n) (R.M n b) BM) :
    W⁻¹ * S' * W⁻¹ᵀ = l2Mat (R.ν n) (R.φ n) (R.dr n a 0 η) := by
  ext i l
  have h1 := hasDerivAt_conj_entry hder W⁻¹ W⁻¹ᵀ i l
  have hDm := R.aesm_Dr_of_dr hdm
  have hF := R.hasFDerivAt_Eη_apply hs hE hrm hr0 hDm hMb i l
  have hline : HasDerivAt (fun t : ℝ => t • (Pi.single a (1 : ℝ) : Fin q → ℝ))
      ((1 : ℝ) • (Pi.single a (1 : ℝ) : Fin q → ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).smul_const _
  have h2 := hF.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have e : (fun t : ℝ => (W⁻¹ * Sg (t • (Pi.single a (1 : ℝ) : Fin q → ℝ)) * W⁻¹ᵀ) i l) =
      fun t => (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) i l +
        R.Eη n (t • (Pi.single a (1 : ℝ) : Fin q → ℝ)) η i l := by
    funext t; rw [hrep _]; rfl
  have h3 := h2.const_add ((1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) i l)
  rw [e] at h1
  rw [h1.unique h3, one_smul]
  have hbd : ∀ᵐ x ∂R.ν n, ‖R.Dr n 0 η x‖ ≤ q * BM := by
    filter_upwards [ae_all_iff.2 fun b => (hMb b).bound] with x hx
    refine (R.norm_Dr_le (hE 0 (mem_of_mem_nhds hs)) x).trans ?_
    refine (Finset.sum_le_sum fun b _ => (le_abs_self _).trans (hx b)).trans ?_
    simp
  have hint : Integrable (fun x => (R.φ n i x * R.φ n l x) • R.Dr n 0 η x) (R.ν n) :=
    Integrable.smul_bdd (((R.ortho n).memLp i).integrable_mul ((R.ortho n).memLp l)) _ hDm hbd
  rw [ContinuousLinearMap.integral_apply hint]
  simp only [l2Mat, of_apply, L2Rep.dr]
  congr 1; funext x; simp [mul_comm, mul_assoc, mul_left_comm]

/-- **Derivative consistency at the base point, eventually in `n`**, for a covariance `Sg` whitened by `W` only at the
base point (`W⁻¹Sg(u)W⁻ᵀ = I + Eₙ(u)`), under `LocalM`, `Reg` and measurable envelopes. -/
theorem repD_of_whiten (hL : R.LocalM) (hR : R.Reg) (hMm : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n))
    {Sg : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : ∀ n u, (W n)⁻¹ * Sg n u * ((W n)⁻¹)ᵀ = 1 + R.E n u)
    {S' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hder : ∀ n a, HasDerivAt (fun t : ℝ => Sg n (t • (Pi.single a (1 : ℝ) : Fin q → ℝ))) (S' n a) 0) :
    ∀ᶠ n in atTop, ∀ a, (W n)⁻¹ * S' n a * ((W n)⁻¹)ᵀ = R.D n a := by
  filter_upwards [hL.2.2 1, hR.2.2] with n hE hreg a
  choose B hB using fun b => (hreg b).1
  have hE0 : ∀ u ∈ Metric.closedBall (0 : Fin q → ℝ) 1, R.Ept n u R.η₀ := fun u hu =>
    hE u hu _ (Set.mem_singleton _)
  have hr0 : BddSymb (R.ν n) (R.r n 0 R.η₀) 0 :=
    ⟨hR.1 n 0, ae_of_all _ fun x => by simp [R.r_zero]⟩
  refine R.whiten_deriv_eq_l2Mat (hW n) (hder n a) (Metric.closedBall_mem_nhds 0 one_pos) hE0
    (fun u _ => hR.1 n u) hr0 (hR.2.1 n) (BM := ∑ b, |B b|) fun b => ⟨hMm n b, ae_of_all _ fun x => ?_⟩
  have h0 : 0 ≤ R.M n b x :=
    (abs_nonneg _).trans ((hE0 0 (Metric.mem_closedBall_self zero_le_one) x).2.2.1 b)
  rw [abs_of_nonneg h0]
  exact (hB b x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun c _ => abs_nonneg (B c)) (Finset.mem_univ b)))

end L2Rep

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

lemma ptS_eta {η : P3Vec r} (hη : (M.ϑ0, η) ∈ M.Θ') {n : ℕ} {u : Fin q → ℝ}
    (hu : (p3Loc M.θc (M.Δ n) u, η) ∈ M.Θc) :
    M.ptS n (WithLp.toLp 2 u) η = (WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u), η) := by
  have hηs : M.ηs η = η := by unfold P3FoldModelAB.ηs; rw [ite_eq_left hη]
  unfold ptS; rw [hηs, M.pt_toLp]; exact ite_eq_left hu

/-- **(E) at `(u,η)` for the concrete representation** `l2RepN C_s` (`C_s ≥ max(C_b,1)`), for `(ϑ₀,η) ∈ Θ'` and
`(ϑ₀ + Δₙu, η) ∈ Θ'`: Assumption B with the `C²` clause (as `l2PcLocalSymb_of_assB` at `η₀`). -/
theorem l2RepN_ept (hB : M.AssBC2) {Cs : ℝ} (hCs : max M.CbAB 1 ≤ Cs) {η : P3Vec r} (hη : (M.ϑ0, η) ∈ M.Θ')
    {n : ℕ} {u : Fin q → ℝ} (hu : (p3Loc M.θc (M.Δ n) u, η) ∈ M.Θc) : (M.l2RepN Cs).Ept n u η := by
  set R := M.l2RepN Cs
  have hD := p3DensU_of_assAB M.hAB (fun n u e => M.ptS n (WithLp.toLp 2 u) e) (M.ϑ0, M.η0) M.mem0
    (fun _ => Set.univ) Set.univ (fun n u _ e _ => M.ptS_mem n _ e)
  have hCb : M.CbAB ≤ Cs := (le_max_left _ _).trans hCs
  have hC1 : 1 ≤ Cs := (le_max_right _ _).trans hCs
  intro x
  set ω := WithLp.ofLp x.1
  set Z := M.Zc n ω
  have hp := ptS_eta hη hu
  have hnhds : {v | (p3Loc M.θc (M.Δ n) v, η) ∈ M.Θc} ∈ 𝓝 u :=
    ((hB.open_slice η).preimage (continuous_p3Loc _ _)).mem_nhds hu
  refine ⟨?_, fun a => ?_, fun a => ?_, fun a b => ?_⟩
  · have core := ((hasFDerivAt_foldSum_loc_f M.hABc hB (M.hh n) η M.θc (M.Δ n) u hu ω).mul_const Z⁻¹).sub_const 1
    refine (core.congr_of_eventuallyEq (Filter.mem_of_superset hnhds fun v hv => ?_)).congr_fderiv
      (clm_ext_single fun a => ?_)
    · show R.r n v η x = _
      rw [l2RepN_r, ptS_eta hη hv, div_eq_mul_inv]; rfl
    · change Z⁻¹ * (∑ b, _ : (Fin q → ℝ) →L[ℝ] ℝ) (Pi.single a 1) = M.DrC n u η x (Pi.single a 1)
      rw [FinRep.sum_smul_proj_single, DrC_single, hp]; simp only [dc, smul_eq_mul]; ring
  · have core := ((hasFDerivAt_foldSum_loc_d M.hABc hB (M.hh n) η a M.θc (M.Δ n) u hu ω).mul_const
      Z⁻¹).const_mul (M.Δ n a)
    refine (core.congr_of_eventuallyEq (Filter.mem_of_superset hnhds fun v hv => ?_)).congr_fderiv
      (clm_ext_single fun b => ?_)
    · show M.DrC n v η x (Pi.single a 1) = _
      rw [DrC_single, ptS_eta hη hv]; simp only [dc]; ring
    · change M.Δ n a * (Z⁻¹ * (∑ c, _ : (Fin q → ℝ) →L[ℝ] ℝ) (Pi.single b 1)) = M.D2rC n a u η x (Pi.single b 1)
      rw [FinRep.sum_smul_proj_single, D2rC_single, hp]; simp only [d2c, smul_eq_mul]; ring
  · show |M.DrC n u η x (Pi.single a 1)| ≤ Cs * (M.Δ n a * mEnv (M.h n) (M.γ a) ω)
    have hv := fold_value_div_le hD.c_pos (hD.lo n u trivial η trivial) (hD.hi n u trivial η trivial)
      (hD.base_lo n) (hD.base_hi n) hD.s_gt (hD.γ_nonneg a) (M.hh n) (M.hh1 n) hD.A_nonneg
      (hD.d1 n u trivial η trivial a) ω
    rw [DrC_single, mul_div_assoc, abs_mul, abs_of_pos (M.Δ_pos n a)]
    have hm := mEnv_nonneg (M.h n) (M.γ a) ω
    calc M.Δ n a * |_| ≤ M.Δ n a * (M.A * (foldOneConst M.C M.s d / (M.c * (max 1 √d) ^ (-M.s))) *
          mEnv (M.h n) (M.γ a) ω) := mul_le_mul_of_nonneg_left hv (M.Δ_pos n a).le
      _ ≤ M.Δ n a * (Cs * mEnv (M.h n) (M.γ a) ω) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hCb) hm)
            (M.Δ_pos n a).le
      _ = _ := by ring
  · show |M.D2rC n a u η x (Pi.single b 1)| ≤ Cs * (M.Δ n a * mEnv (M.h n) (M.γ a) ω) *
      (Cs * (M.Δ n b * mEnv (M.h n) (M.γ b) ω))
    have hv := fold_value_div_le hD.c_pos (hD.lo n u trivial η trivial) (hD.hi n u trivial η trivial)
      (hD.base_lo n) (hD.base_hi n) hD.s_gt (add_nonneg (hD.γ_nonneg a) (hD.γ_nonneg b)) (M.hh n) (M.hh1 n)
      hD.A_nonneg (hD.d2 n u trivial η trivial a b) ω
    rw [mEnv_add] at hv
    rw [D2rC_single, mul_div_assoc, abs_mul, abs_mul, abs_of_pos (M.Δ_pos n a), abs_of_pos (M.Δ_pos n b)]
    have hm := mul_nonneg (mEnv_nonneg (M.h n) (M.γ a) ω) (mEnv_nonneg (M.h n) (M.γ b) ω)
    have hΔab := mul_nonneg (M.Δ_pos n a).le (M.Δ_pos n b).le
    have hCC : Cs ≤ Cs * Cs := le_mul_of_one_le_left (by linarith) hC1
    calc M.Δ n a * M.Δ n b * |_| ≤ M.Δ n a * M.Δ n b *
          (M.A * (foldOneConst M.C M.s d / (M.c * (max 1 √d) ^ (-M.s))) *
            (mEnv (M.h n) (M.γ a) ω * mEnv (M.h n) (M.γ b) ω)) := mul_le_mul_of_nonneg_left hv hΔab
      _ ≤ M.Δ n a * M.Δ n b * ((Cs * Cs) * (mEnv (M.h n) (M.γ a) ω * mEnv (M.h n) (M.γ b) ω)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (((le_max_left _ _).trans hCb).trans hCC) hm) hΔab
      _ = _ := by ring

/-- **`Vₙ⁻¹Σ'ₐ(η)Vₙ⁻ᵀ = B_a(η)`** for `V = sqrtW` and the matrices of `l2RepN C_s`, at every `η` with `(ϑ₀,η) ∈ Θ'`
and every `n`. -/
theorem l2RepN_repB (hB : M.AssBC2) {Cs : ℝ} (hCs : max M.CbAB 1 ≤ Cs) {η : P3Vec r} (hη : (M.ϑ0, η) ∈ M.Θ')
    (n : ℕ) (a : Fin q) :
    (M.sqrtW n)⁻¹ * (show Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ from
      M.toFoldCov.toCovData.Δ n a • M.toFoldCov.toCovData.dSig n η a) * ((M.sqrtW n)⁻¹)ᵀ =
      (M.l2RepN Cs).Beta n a η := by
  set R := M.l2RepN Cs
  have hW := l2RepN_whitens (M := M) Cs
  have hC1 : 1 ≤ Cs := (le_max_right _ _).trans hCs
  have hs : {v | (p3Loc M.θc (M.Δ n) v, η) ∈ M.Θc} ∈ 𝓝 (0 : Fin q → ℝ) := by
    refine ((hB.open_slice η).preimage (continuous_p3Loc _ _)).mem_nhds ?_
    show (WithLp.toLp 2 (p3Loc M.θc (M.Δ n) 0), η) ∈ M.Θ'
    rw [M.toLp_p3Loc]; convert hη using 2; ext b; simp
  have hD := p3DensU_of_assAB M.hAB (fun n u e => M.ptS n (WithLp.toLp 2 u) e) (M.ϑ0, M.η0) M.mem0
    (fun _ => Set.univ) Set.univ (fun n u _ e _ => M.ptS_mem n _ e)
  have hK := M.foldOneConst_pos
  have hr0 : BddSymb (R.ν n) (R.r n 0 η) (foldOneConst M.C M.s d / M.cS + 1) :=
    ⟨(M.l2RepN_regC Cs η).2.1 n, ae_of_all _ fun x => by
      obtain ⟨-, hl, hu⟩ := fold_ratio_bounds hD.c_pos (hD.lo n 0 trivial η trivial) (hD.hi n 0 trivial η trivial)
        (hD.base_lo n) (hD.base_hi n) hD.s_gt (M.hh n) (M.hh1 n) (WithLp.ofLp x.1)
      have : 0 < M.cS / foldOneConst M.C M.s d := div_pos hD.c_pos hK
      rw [l2RepN_r]
      simp only [P3FoldModelAB.Zc, P3FoldModelAB.cS] at this ⊢
      rw [abs_le]; constructor <;> linarith⟩
  have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 := (WithLp.measurable_ofLp _ _).comp measurable_fst
  have hrm : ∀ u ∈ {v | (p3Loc M.θc (M.Δ n) v, η) ∈ M.Θc}, AEStronglyMeasurable (R.r n u η) (R.ν n) :=
    fun u _ => by
      have e : R.r n u η = fun x : E × Fin 2 =>
          foldSum (M.h n) (M.fθ (M.ptS n (WithLp.toLp 2 u) η)) (WithLp.ofLp x.1) / M.Zc n (WithLp.ofLp x.1) - 1 := by
        funext x; exact l2RepN_r _ n u η x
      rw [e]
      exact ((((measurable_foldSum (M.fθ_meas _ (M.ptS_mem n _ _)) _).comp hof).div
        ((measurable_foldSum (M.fθ_meas _ M.mem0) _).comp hof)).sub_const 1).aestronglyMeasurable
  have hMb : ∀ b, BddSymb (R.ν n) (R.M n b) (∑ c, Cs * M.Δ n c) := fun b =>
    ⟨l2RepN_M_meas Cs n b, ae_of_all _ fun x => by
      show |Cs * (M.Δ n b * mEnv (M.h n) (M.γ b) (WithLp.ofLp x.1))| ≤ _
      have h1 := mEnv_le_one (h := M.h n) (M.hAB.γ_nonneg b) (WithLp.ofLp x.1)
      have h0 := mEnv_nonneg (M.h n) (M.γ b) (WithLp.ofLp x.1)
      rw [abs_mul, abs_mul, abs_of_pos (M.Δ_pos n b), abs_of_nonneg h0, abs_of_pos (by linarith)]
      refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (M.Δ_pos n b).le h1) (by linarith)).trans ?_
      exact Finset.single_le_sum (f := fun c => Cs * M.Δ n c)
        (fun c _ => mul_nonneg (by linarith) (M.Δ_pos n c).le) (Finset.mem_univ b)⟩
  exact R.whiten_deriv_eq_l2Mat (fun u => (hW n).2.2 u η)
    (M.toFoldCov.toCovData.toCovData_isDeriv n η a) hs (fun u hu => l2RepN_ept hB hCs hη hu) hrm hr0
    ((M.l2RepN_regC Cs η).2.2 n) hMb

/-- **`P3PaperHyp0L2` with `H = H'`** for the folded model: as `p3PaperHyp0L2_paper`, with `RepMatConcl` on the
nuisance set `H'` of Assumption (H)(i) (`repMatConcl_of_paper`). -/
theorem p3PaperHyp0L2_paperN (A : P3Atoms q r M.N) (hB : M.AssBC2) {Dd : Set E} (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) (fun n => M.h n) (fun n => mEnv (M.h n) (M.γ a)) (fun n => M.Δ n a) Aex)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηf : P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηd : P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hN : P3AssN M H' γ' CN dηf dηd) :
    P3PaperHyp0L2 (M.toFoldCov.toCovData.toModel A) (fun n u => M.toFoldCov.toCovData.Sig n u M.η0)
      (fun n a => M.toFoldCov.toCovData.dSig n M.η0 a) (M.l2RepN (max M.CbAB 1)).E (M.l2RepN (max M.CbAB 1)).D
      (M.l2RepN (max M.CbAB 1)).Eeta (M.l2RepN (max M.CbAB 1)).Beta H' M.sqrtW :=
  { p3PaperHyp0L2_paper A hB hDd hDd0 hgrid hAω hfω hfω' hES with
    concl := repMatConcl_of_paper hB hDd hDd0 hgrid hAω hfω hfω' hES hN }

/-- **The nuisance link** `HypC η → P3PaperHypNuisL2 η` on the folded model (known smoothness): for the model with
local atoms read on `R = l2RepN (max C_b 1)` (any further atoms `A`), every `η ∈ H'` (`H'` with `{ϑ₀} × H' ⊆ Θ'`) at
which (B) holds (the last clause of `HypC η`: an `L²` representation `R'` at `(ϑ₀,η)` whitening `Σ(·,η)`, with the
local hypotheses and `Reg`) satisfies `P3PaperHypNuisL2` in the coordinates `V = sqrtW` of `η₀`, with
`E_{0,η}`, `B_a(η)` of `R`: `repη` by the whitening identity, `repB` by derivative consistency at `(0,η)`
(`l2RepN_repB`, Assumption B at `η`), `lanη` from `R'` (`repD_of_whiten`, `L2Rep.repMatConcl` with `H = ∅`). -/
theorem p3PaperHypNuisL2_paper (A : P3Atoms q r M.N) (hB : M.AssBC2) {H' : Set (P3Vec r)}
    (hslice : ∀ e ∈ H', (M.ϑ0, e) ∈ M.Θ') {η : P3Vec r} (hη : η ∈ H')
    (hb : (M.toFoldCov.toCovData.toModel
      (A.withL2Local (M.l2RepN (max M.CbAB 1)) d M.toFoldCov.toCovData.SigU)).baseB η) :
    P3PaperHypNuisL2 (M.toFoldCov.toCovData.toModel
        (A.withL2Local (M.l2RepN (max M.CbAB 1)) d M.toFoldCov.toCovData.SigU))
      M.toFoldCov.toCovData.Sig (fun n η a => M.toFoldCov.toCovData.Δ n a • M.toFoldCov.toCovData.dSig n η a)
      (M.l2RepN (max M.CbAB 1)).Eeta (M.l2RepN (max M.CbAB 1)).Beta H' M.sqrtW η := by
  obtain ⟨R', V', hV', hL', hR', hMm'⟩ := hb
  refine ⟨hη, fun n => (l2RepN_whitens (M := M) _ n).2.2 0 η,
    Eventually.of_forall fun n a => l2RepN_repB hB le_rfl (hslice η hη) n a,
    fun n a => M.toFoldCov.toCovData.toCovData_isDeriv n η a,
    fun n => (M.toFoldCov.toCovData.isCovModel_toModel _).SigN_pd n 0 η,
    R'.E, R'.D, V', R'.Eeta, R'.Beta, fun n => ⟨(hV' n).1, (hV' n).2.1⟩, fun n u => (hV' n).2.2 u, ?_,
    R'.repMatConcl (w := fun _ => 0) (C₀ := 0) (d := d) hL' hR' fun e he => absurd he (Set.notMem_empty e)⟩
  exact R'.repD_of_whiten hL' hR' hMm' (Sg := fun n u => M.toFoldCov.toCovData.SigU n u η)
    (fun n u => (hV' n).2.2 u) (fun n a => M.toFoldCov.toCovData.toCovData_isDeriv n η a)

/-- **`thm:nuislan`(a) second display, (b), (c) at `η ∈ H'`** for the folded model, `L²` route (known smoothness):
the hypotheses of `P3_thm_lan_paper_AB` (Ass. A–C, `AssBC2`, (B2) at `θ₀`, evenness, design, no noise coordinate,
norming `Δ_h = diag(J_h)^{-1/2}`), Assumption (H)(i) on `H'` (`P3AssN`), `η ∈ H'`, and (B) at `η` (`hbη`: an `L²`
representation at `(ϑ₀,η)` whitening `Σ(·,η)` with the local hypotheses; in the paper a consequence of (H)(ii)):
`Δ_h{I_h(η) - J_h(η₀)}Δ_h → 0`, `Γₙ(η) → Γ`, the LAN expansion at `(ϑ₀,η)` with the same `Γ`,
`Zₙ(η) ⇝ N(0,Γ)` under `P_{ϑ₀,η}`, and `Zₙ(η) - Zₙ(η₀) → 0` in `P₀`-probability. -/
theorem P3_thm_nuislan_paper_AB (M : P3FoldModelAB q r d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N)
    (hB : M.AssBC2) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηf : P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηd : P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hNs : P3AssN M H' γ' CN dηf dηd)
    {η : P3Vec r} (hη : η ∈ H') :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    P.baseB η →
    Tendsto (fun n => P3norm (P.Δ n) (P.Info n 0 η - M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n))
      atTop (𝓝 0) ∧
    Tendsto (fun n => P.Γn n η) atTop (𝓝 Γ) ∧
    (∀ u : P3Vec q, TendstoInMeasure (P.QM η) (fun n ω => P.L n u η ω - P.L n 0 η ω -
      (inner ℝ u (P.Z n η ω) - (1 / 2) * P3qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => P.Z n η) atTop id (fun _ => P.QM η)
      (ProbabilityTheory.multivariateGaussian 0 Γ) ∧
    TendstoInMeasure (P.QM P.η0) (fun n ω => P.Z n η ω - P.Z n P.η0 ω) atTop 0 := by
  intro M' P hbη
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  obtain ⟨hΓn, -⟩ := P3_thm_lan_paper_AB M hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω hgω'
    hh0 hγd hC1 hnoise nobs hC2 hΓ
  have hI := P3_thm_info_AB_closed M hd hDm hDd hDd0 hDf hgrid
    ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
      M'.toFoldCov.toCovData.SigU) hAω hfω hfω' hfe hde hgω hgω' hh0 hγd hC1
  have hcm := M'.toFoldCov.toCovData.isCovModel_toModel
    ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
      M'.toFoldCov.toCovData.SigU)
  have hc := hcm.toP3IsCovAt
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hNs' : P3AssN M' H' γ' CN dηf dηd := ⟨hNs.isOpen, hNs.convex, hNs.η0_mem, hNs.slice, hNs.γ'_gt,
    hNs.CN_nonneg, hNs.hasDeriv_f, hNs.hasDeriv_d, hNs.bd_f, hNs.bd_d⟩
  have h0 := p3PaperHyp0L2_paperN (M := M')
    ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
      M'.toFoldCov.toCovData.SigU) hB hDd hDd0 hgrid' hAω hfω hfω' hES hNs'
  have hnu := p3PaperHypNuisL2_paper (M := M') (A.withL2Spec (M'.l2RepN (max M'.CbAB 1))) hB hNs'.slice hη hbη
  obtain ⟨g, W, E', D', hcc⟩ := p3GaussianNearEigen_of_repMat hc h0 hnu (hcm.identAt η)
  have hG := hc.isGaussian.toModel
  have hC := (p3GaussCond0_of_repMat hc h0).lan.h3
  obtain ⟨S, Bm, hS, hBm, hΔ⟩ := hcc.hΔinv
  have hY := hcc.toIsGaussianAt
  have hc1 := hY.info_sub_tendsto_inv hG S Bm hS hBm hΔ hC
  have hLAN := hY.lan hcc.h1 hcc.h2 hcc.hC hcc.hnormD
  have hZ := hY.score_sub_tendstoInMeasure_base hG hcc.htrM hcc.hshift
  have hΓη : Tendsto (fun n => P.Γn n η) atTop (𝓝 Γ) := by
    have := hc1.add hΓn
    rw [zero_add] at this
    exact this.congr fun n => by abel
  refine ⟨?_, hΓη, fun u => P.LAN_limit hLAN hΓη u, P.clt_of_LAN hLAN hΓη, hZ⟩
  have := hc1.add hI
  rw [add_zero] at this
  refine this.congr fun n => ?_
  simp only [P3Model.Γn, P3norm_sub]; abel

end P3FoldModelAB

end MLEJets.Bridge

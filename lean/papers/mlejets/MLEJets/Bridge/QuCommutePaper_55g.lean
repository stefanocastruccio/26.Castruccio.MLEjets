import MLEJets.Bridge.NlBetaBdryUpLow_55g
import MLEJets.Bridge.NlBetaB_55a

/-!
# `prop:qucommute` with measurement error, for a general family with unknown smoothness

Paper: `supp/part1.tex` l.706–722 (`prop:qucommute`), used in `thm:part2`(c) for "(a)(iii) with the smoothness
estimated" at the boundary order; `supp/part2.tex` l.120–124 (`prop:nlboundary`), l.566–573 (`prop:nlbeta`).

* `P2effInfo_natural_55g`: efficient information from the normalised matrix.
* **`NlBetaFamily.qucommute_core_55g`**: from `prop:nlbeta`(a) (`NlBetaA_55a`) and `ass:design`:
  `I_{n,JJ}/log n → κ_Jd/(2β₀)`; `(Γ_n)_{Jb} → 0` for every other coordinate `b` (`τᶜ`, `β`, the other jet
  coordinates, `σ_ε²`); and, for the nuisance fixed at any `η ∈ H`, the efficient information about `θ_J` with all
  other jet coordinates, the smoothness and the noise variance unknown, divided by `log n`, tends to the same constant.
* `NlBetaFamily.effInfo_raw_eq_55g`: that efficient information is the same in raw and in centred coordinates.
* **`NlBetaFamily.qucommute_paper_55g`** (`prop:nlorders` designs) and **`NlBetaFamily.qucommute_LR_55g`**
  (`ass:nlregular` designs): no named analytic input.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric Matrix GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.Part1Lower
open MLEJets.Bridge.P1ScoreFamily (QuasiUnifK2)

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Efficient information from the normalised matrix**: `G = ΔIΔ ≥ cI` gives
`δ_J⁻²(G_JJ − Σ_{b≠J}(G_Jb+G_bJ)²/(4c)) ≤ I^eff_J ≤ δ_J⁻²G_JJ`. -/
theorem P2effInfo_natural_55g {p : ℕ} (I : Matrix (Fin p) (Fin p) ℝ) (δ : Fin p → ℝ) (hδ : ∀ a, 0 < δ a) (J : Fin p)
    {c : ℝ} (hc : 0 < c) (hG : ∀ v : Fin p → ℝ, c * ∑ a, v a ^ 2 ≤ v ⬝ᵥ (P2norm δ I *ᵥ v)) :
    (δ J ^ 2)⁻¹ * (P2norm δ I J J -
        (∑ b ∈ Finset.univ.erase J, (P2norm δ I J b + P2norm δ I b J) ^ 2) / (4 * c)) ≤ P2effInfo I J ∧
      P2effInfo I J ≤ (δ J ^ 2)⁻¹ * P2norm δ I J J := by
  set lo := (δ J ^ 2)⁻¹ * (P2norm δ I J J -
        (∑ b ∈ Finset.univ.erase J, (P2norm δ I J b + P2norm δ I b J) ^ 2) / (4 * c)) with hlo
  have key : ∀ w : {w : Fin p → ℝ // w J = 1}, lo ≤ w.1 ⬝ᵥ (I *ᵥ w.1) := by
    rintro ⟨w, hw⟩
    have h1 := quad_schur_55g (P2norm δ I) J hc hG (fun a => (δ a)⁻¹ * w a)
    rw [P2norm_dot] at h1
    have e : (fun i => δ i * ((δ i)⁻¹ * w i)) = w := by
      funext i; rw [← mul_assoc, mul_inv_cancel₀ (hδ i).ne', one_mul]
    rw [e] at h1
    simp only [hw, mul_one, inv_pow] at h1
    exact h1
  have : Nonempty {w : Fin p → ℝ // w J = 1} := ⟨⟨Pi.single J 1, by simp⟩⟩
  refine ⟨le_ciInf key, ?_⟩
  refine (ciInf_le ⟨lo, by rintro _ ⟨w, rfl⟩; exact key w⟩ ⟨Pi.single J 1, by simp⟩).trans (le_of_eq ?_)
  have hJ := (hδ J).ne'
  rw [P2norm_apply]
  simp only [mulVec_single_one, single_one_dotProduct, Matrix.col_apply]
  field_simp

/-- Entrywise convergence of normalised matrices gives the efficient information. -/
theorem effInfo_tendsto_55g {p : ℕ} {I : ℕ → Matrix (Fin p) (Fin p) ℝ} {δ : ℕ → Fin p → ℝ} (hδ : ∀ n a, 0 < δ n a)
    {J : Fin p} {c : ℝ} (hc : 0 < c)
    (hG : ∀ᶠ n in atTop, ∀ v : Fin p → ℝ, c * ∑ a, v a ^ 2 ≤ v ⬝ᵥ (P2norm (δ n) (I n) *ᵥ v))
    (hJJ : Tendsto (fun n => P2norm (δ n) (I n) J J) atTop (𝓝 1))
    (hJb : ∀ b, b ≠ J → Tendsto (fun n => P2norm (δ n) (I n) J b) atTop (𝓝 0) ∧
      Tendsto (fun n => P2norm (δ n) (I n) b J) atTop (𝓝 0))
    {ℓ : ℕ → ℝ} {κ : ℝ} (hℓ : ∀ᶠ n in atTop, 0 < ℓ n)
    (hκ : Tendsto (fun n => (δ n J ^ 2)⁻¹ / ℓ n) atTop (𝓝 κ)) :
    Tendsto (fun n => P2effInfo (I n) J / ℓ n) atTop (𝓝 κ) := by
  have hS : Tendsto (fun n => ∑ b ∈ Finset.univ.erase J,
      (P2norm (δ n) (I n) J b + P2norm (δ n) (I n) b J) ^ 2) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ.erase J) fun b hb =>
      (((hJb b (Finset.ne_of_mem_erase hb)).1.add (hJb b (Finset.ne_of_mem_erase hb)).2).pow 2)
    simpa using this
  have hl : Tendsto (fun n => (δ n J ^ 2)⁻¹ / ℓ n * (P2norm (δ n) (I n) J J - (∑ b ∈ Finset.univ.erase J,
      (P2norm (δ n) (I n) J b + P2norm (δ n) (I n) b J) ^ 2) / (4 * c))) atTop (𝓝 κ) := by
    simpa using hκ.mul (hJJ.sub (hS.div_const (4 * c)))
  have hu : Tendsto (fun n => (δ n J ^ 2)⁻¹ / ℓ n * P2norm (δ n) (I n) J J) atTop (𝓝 κ) := by
    simpa using hκ.mul hJJ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hG, hℓ] with n hn hp
    have := (P2effInfo_natural_55g (I n) (δ n) (hδ n) J hc hn).1
    calc _ = _ / ℓ n := by rw [div_mul_eq_mul_div]
      _ ≤ _ := div_le_div_of_nonneg_right this hp.le
  · filter_upwards [hG, hℓ] with n hn hp
    have := (P2effInfo_natural_55g (I n) (δ n) (hδ n) J hc hn).2
    calc _ ≤ _ / ℓ n := div_le_div_of_nonneg_right this hp.le
      _ = _ := by rw [div_mul_eq_mul_div]

/-- Normalised entry bound: `|x| ≤ ε(m_am_b)^{1/2}`, `m_a ≤ I_aa`, `m_b ≤ I_bb`, `δ_a²I_aa = δ_b²I_bb = 1` give
`|δ_axδ_b| ≤ ε`. -/
lemma nrm_entry_55g {δa δb Ia Ib ma mb x ε : ℝ} (hε : 0 ≤ ε) (ha : 0 < δa) (hb : 0 < δb) (hma : 0 < ma) (hmb : 0 < mb)
    (h1 : ma ≤ Ia) (h2 : mb ≤ Ib) (e1 : δa ^ 2 * Ia = 1) (e2 : δb ^ 2 * Ib = 1) (hx : x ^ 2 ≤ ε ^ 2 * (ma * mb)) :
    |δa * x * δb| ≤ ε := by
  refine abs_le_of_sq_le_sq ?_ hε
  have k1 : δa ^ 2 * ma ≤ 1 := by rw [← e1]; exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have k2 : δb ^ 2 * mb ≤ 1 := by rw [← e2]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  calc (δa * x * δb) ^ 2 = δa ^ 2 * δb ^ 2 * x ^ 2 := by ring
    _ ≤ δa ^ 2 * δb ^ 2 * (ε ^ 2 * (ma * mb)) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = ε ^ 2 * ((δa ^ 2 * ma) * (δb ^ 2 * mb)) := by ring
    _ ≤ ε ^ 2 * (1 * 1) := by gcongr
    _ = ε ^ 2 := by ring

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
  {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}

lemma rawInfo_symm_55g (n : ℕ) (a b : Fin (q + 1)) :
    P.rawInfo L K xd σ0sq n a b = P.rawInfo L K xd σ0sq n b a := by
  simp only [rawInfo, Matrix.of_apply]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

/-- The shear `w ↦ w + t w_β e_τ` on directions with `w_J = 1` (`J ≠ τ`). -/
def shear_55g (J : Fin q) (hJτ : J ≠ P.iτ) (t : ℝ) :
    {w : Fin (q + 1) → ℝ // w (Fin.castSucc J) = 1} ≃ {w : Fin (q + 1) → ℝ // w (Fin.castSucc J) = 1} where
  toFun w := ⟨w.1 + Pi.single (Fin.castSucc P.iτ) (t * w.1 (Fin.castSucc P.iβ)), by
    simp [w.2, Pi.single_apply, hJτ]⟩
  invFun w := ⟨w.1 + Pi.single (Fin.castSucc P.iτ) (-t * w.1 (Fin.castSucc P.iβ)), by
    simp [w.2, Pi.single_apply, hJτ]⟩
  left_inv w := by
    apply Subtype.ext; funext a
    have := P.τβ
    by_cases h : a = Fin.castSucc P.iτ
    · subst h; simp [Pi.single_apply, this.symm]
    · simp [Pi.single_apply, h, this.symm]
  right_inv w := by
    apply Subtype.ext; funext a
    have := P.τβ
    by_cases h : a = Fin.castSucc P.iτ
    · subst h; simp [Pi.single_apply, this.symm]
    · simp [Pi.single_apply, h, this.symm]

lemma quad_trace_55g (n : ℕ) (w : Fin (q + 1) → ℝ) :
    w ⬝ᵥ (P.rawInfo L K xd σ0sq n *ᵥ w) =
      ((P.rawS0 K xd σ0sq n)⁻¹ * (∑ a, w a • P.rawDS L K xd n a) * (P.rawS0 K xd σ0sq n)⁻¹ *
        (∑ b, w b • P.rawDS L K xd n b)).trace / 2 := by
  simp only [dotProduct, mulVec, rawInfo, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma rawDS_centre_55g (n : ℕ) (a : Fin (q + 1)) :
    P.rawDS L K xd n a = P.rawDS (fun _ => 0) K xd n a +
      (if a = Fin.castSucc P.iβ then 2 * L n else 0) • P.rawDS (fun _ => 0) K xd n (Fin.castSucc P.iτ) := by
  have hf : ∀ v : Fin q → ℝ, Integrable fun ω => P.Dℓ P.ϑ0 P.η0 ω v * Real.exp (P.ℓ P.ϑ0 P.η0 ω) :=
    fun v => P.integrable_Dℓ_mul_f0 v
  have hτ : P.rawDS (fun _ => 0) K xd n (Fin.castSucc P.iτ) = specCov volume (xd n) P.f0 := by
    simp only [rawDS, rawDF, Fin.castSucc_ne_last, dite_false, ite_false, Fin.castPred_castSucc, zero_smul, add_zero]
    congr 1; funext ω; rw [P.centred_symb_τ, one_mul]; rfl
  rw [hτ]
  induction a using Fin.lastCases with
  | last => simp [rawDS, rawDF, (Fin.castSucc_ne_last P.iβ).symm]
  | cast b =>
    by_cases hb : b = P.iβ
    · subst hb
      simp only [rawDS, rawDF, Fin.castSucc_ne_last, dite_false, ite_false, Fin.castPred_castSucc, zero_smul,
        add_zero, if_true]
      have hfi : Integrable P.f0 := P.integrable_exp _ _
      rw [← specCov_add_smul_55g (xd n) (hf _) hfi]
      congr 1; funext ω
      rw [P.centred_symb_β, P.centred_symb_β]; simp only [f0]; ring
    · have hne : Fin.castSucc b ≠ Fin.castSucc P.iβ := fun h => hb (Fin.castSucc_injective _ h)
      simp only [rawDS, rawDF, Fin.castSucc_ne_last, dite_false, ite_false, Fin.castPred_castSucc, zero_smul,
        add_zero, if_neg hne]
      congr 1; funext ω; rw [P.uncentre_pow_55a hb, P.uncentre_pow_55a hb]

/-- **The efficient information about `θ_J` does not depend on the centring**: it is the same in the centred
coordinates and in the raw coordinates (`L = 0`). -/
theorem effInfo_raw_eq_55g {J : Fin q} (hJτ : J ≠ P.iτ) (n : ℕ) :
    P2effInfo (P.rawInfo L K xd σ0sq n) (Fin.castSucc J) =
      P2effInfo (P.rawInfo (fun _ => 0) K xd σ0sq n) (Fin.castSucc J) := by
  unfold P2effInfo
  refine (P.shear_55g J hJτ (2 * L n)).iInf_congr fun w => ?_
  rw [P.quad_trace_55g, P.quad_trace_55g]
  have e : ∑ a, ((P.shear_55g J hJτ (2 * L n)) w).1 a • P.rawDS (fun _ => 0) K xd n a =
      ∑ a, w.1 a • P.rawDS L K xd n a := by
    have h1 : ∀ a, w.1 a • P.rawDS L K xd n a = w.1 a • P.rawDS (fun _ => 0) K xd n a +
        (if a = Fin.castSucc P.iβ then (2 * L n * w.1 (Fin.castSucc P.iβ)) •
          P.rawDS (fun _ => 0) K xd n (Fin.castSucc P.iτ) else 0) := fun a => by
      rw [P.rawDS_centre_55g L K xd n a, smul_add]
      congr 1
      by_cases ha : a = Fin.castSucc P.iβ
      · subst ha; simp only [if_true, smul_smul]; congr 1; ring
      · simp only [if_neg ha, zero_smul, smul_zero]
    have h2 : ∀ a, ((P.shear_55g J hJτ (2 * L n)) w).1 a • P.rawDS (fun _ => 0) K xd n a =
        w.1 a • P.rawDS (fun _ => 0) K xd n a +
        (if a = Fin.castSucc P.iτ then (2 * L n * w.1 (Fin.castSucc P.iβ)) •
          P.rawDS (fun _ => 0) K xd n (Fin.castSucc P.iτ) else 0) := fun a => by
      show (w.1 a + (Pi.single (Fin.castSucc P.iτ) (2 * L n * w.1 (Fin.castSucc P.iβ)) : Fin (q + 1) → ℝ) a) • _ = _
      rw [add_smul]
      congr 1
      by_cases ha : a = Fin.castSucc P.iτ
      · rw [ha, Pi.single_eq_same, if_pos rfl]
      · rw [Pi.single_eq_of_ne ha, if_neg ha, zero_smul]
    simp_rw [h1, h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  rw [e]

set_option maxHeartbeats 4000000 in
/-- **`prop:qucommute`, core** (see the module docstring): from `prop:nlbeta`(a) and `ass:design`. -/
theorem qucommute_core_55g (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {CG : ℝ}
    (hF : P.QuNearF3w Θ' γ CG) (hd : 1 ≤ d) (hLn : ∀ n, L n = Lsc P.β0 (K n))
    {J : Fin q} (hJτ : J ≠ P.iτ) (hJβ : J ≠ P.iβ) (hγJ : 2 * γ J = d)
    (hγa : ∀ a, a ≠ J → a ≠ P.iτ → a ≠ P.iβ → 2 * γ a < d)
    (hJ0 : DifferentiableAt ℝ (P.sJ_55g J) 0) {A : ℝ} (hA : 0 < A)
    (hlim : ∀ ε > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * P.sJ_55g J ω ^ 2 - A| ≤ ε)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, K n = n) (hxD : ∀ n j, xd n j ∈ D)
    (hdes : AssDesign D xd)
    (ha : P.NlBetaA_55a L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ γ (P2Atoms.triv (q + 1) r K)) :
    let M := P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)
    Tendsto (fun n : ℕ => P.rawInfo L K xd σ0sq n (Fin.castSucc J) (Fin.castSucc J) / Real.log n) atTop
        (𝓝 (kapJ_55g d D A P.β0)) ∧
      (∀ b, b ≠ Fin.castSucc J → Tendsto (fun n => M.Γn n P.η0 (Fin.castSucc J) b) atTop (𝓝 0)) ∧
      ∀ η ∈ H, Tendsto (fun n : ℕ => P2effInfo (M.Info n 0 η) (Fin.castSucc J) / Real.log n) atTop
        (𝓝 (kapJ_55g d D A P.β0)) := by
  classical
  intro M
  set AT : P2Atoms (q + 1) r K := P2Atoms.triv (q + 1) r K
  set Δ := P.natΔ L K xd σ0sq with hΔdef
  have hΔ : ∀ n a, 0 < Δ n a := P.natΔ_pos L K xd σ0sq
  have hK : Tendsto K atTop atTop := by simp only [show K = id from funext hKn]; exact tendsto_id
  have hInfo : ∀ n, M.Info n 0 P.η0 = P.rawInfo L K xd σ0sq n := fun n =>
    P.noisy_info_eq_raw L K xd Δ hΔ σ0sq hσ AT n
  set I := P.rawInfo L K xd σ0sq with hI
  set κ := kapJ_55g d D A P.β0 with hκ
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < P.β0 := by linarith [P.dim_lt]
  have hκ0 : 0 < κ := by have := Vd_pos (d := d) hd; simp only [κ, kapJ_55g]; positivity
  have hlogT : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJJ := P.info_JJ_sharp_55g L K xd σ0sq hσ h hF hd hJτ hJβ hγJ hJ0 hA hlim hD hfr hvol hKn hxD hdes
  have hup := P.sq_int_J_sharp_55g K xd σ0sq hσ h hd hJτ hJβ hγJ hA hlim hD hvol hxD
  -- lower bounds on the diagonal
  obtain ⟨hconcl, cw, hcw, hwt⟩ := ha
  have hwt' : ∀ᶠ n in atTop, ∀ b : Fin q, cw * wtK_53d d P.powS_55a γ (noiseFreq P.β0 (K n)) b ≤
      I n (Fin.castSucc b) (Fin.castSucc b) := by
    filter_upwards [hwt] with n hn b
    have := hn b
    rwa [show ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel AT).Info n 0
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel AT).η0 = I n from hInfo n] at this
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1
  have hwpos : ∀ n, 1 ≤ K n → ∀ b : Fin q, 0 < wtK_53d d P.powS_55a γ (noiseFreq P.β0 (K n)) b := fun n hn b => by
    have hN : 0 < noiseFreq P.β0 (K n) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    unfold wtK_53d; split_ifs with hb
    · exact powW_pos_53d (h.γ_nonneg b) hN hd
    · positivity
  have hJJlow : ∀ᶠ n : ℕ in atTop, κ / 2 * Real.log n ≤ I n (Fin.castSucc J) (Fin.castSucc J) := by
    filter_upwards [hJJ.eventually (lt_mem_nhds (by linarith : κ / 2 < κ)), hlogT.eventually_gt_atTop 0] with n h1 h2
    rw [lt_div_iff₀ h2] at h1; exact h1.le
  have hnoise := P.nlbeta_noise_lower L K xd Δ hΔ σ0sq hσ hd hD hxD AT hK
  have hee : ∀ᶠ n in atTop, 1 / (4 * σ0sq ^ 2) * (K n : ℝ) ≤ I n (Fin.last q) (Fin.last q) := by
    filter_upwards [hnoise] with n hn
    rwa [show ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel AT).Info n 0
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel AT).η0 = I n from hInfo n] at hn
  have hΓ : ∀ n a b, M.Γn n P.η0 a b = Δ n a * I n a b * Δ n b := fun n a b => by
    show P2norm (Δ n) (M.Info n 0 P.η0) a b = _
    rw [P2norm_apply, hInfo]
  have hsym : ∀ n a b, I n a b = I n b a := P.rawInfo_symm_55g L K xd σ0sq
  -- `(Γ_n)_{Jb} → 0`
  have hoff : ∀ b, b ≠ Fin.castSucc J → Tendsto (fun n => M.Γn n P.η0 (Fin.castSucc J) b) atTop (𝓝 0) := by
    intro b hbJ
    rw [Metric.tendsto_atTop']
    intro ε hε
    have hε2 : 0 < ε / 2 := by positivity
    suffices hev : ∀ᶠ n in atTop, |M.Γn n P.η0 (Fin.castSucc J) b| ≤ ε / 2 by
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      exact ⟨N, fun n hn => by
        rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt (hN n (le_of_lt hn)) (by linarith)⟩
    induction b using Fin.lastCases with
    | last =>
      -- the noise variance (`prop:nlnoise`)
      obtain ⟨hcross, -⟩ := NlBetaAss_52m.cross_up_55a P L K xd Δ hΔ σ0sq hσ h hd hLn hD hxD AT hK
      set cc : ℝ := cw * (1 / (4 * σ0sq ^ 2)) with hcc
      have hcc0 : 0 < cc := by positivity
      filter_upwards [hcross (ε / 2 * Real.sqrt cc) (by positivity), hwt', hee, hK1] with n h1 h2 h3 h4
      have hx := h1 J
      rw [show ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel AT).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel AT).η0 = I n from hInfo n, hsym n (Fin.last q) (Fin.castSucc J),
        ← two_mul, abs_mul, abs_two] at hx
      have hKp : (0 : ℝ) < K n := by exact_mod_cast h4
      have hw := hwpos n h4 J
      set w := wtK_53d d P.powS_55a γ (noiseFreq P.β0 (K n)) J
      have hx' : |I n (Fin.castSucc J) (Fin.last q)| ≤ ε / 2 * Real.sqrt cc * Real.sqrt (w * (K n : ℝ)) := by
        have : ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel AT).N n = K n := rfl
        rw [this] at hx; nlinarith
      have hx2 : I n (Fin.castSucc J) (Fin.last q) ^ 2 ≤
          (ε / 2) ^ 2 * ((cw * w) * (1 / (4 * σ0sq ^ 2) * (K n : ℝ))) := by
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) hx' 2).trans (le_of_eq ?_)
        rw [mul_pow, mul_pow, Real.sq_sqrt hcc0.le, Real.sq_sqrt (by positivity)]; simp only [cc]; ring
      rw [hΓ]
      have p1 : 0 < cw * w := by positivity
      have p2 : 0 < 1 / (4 * σ0sq ^ 2) * (K n : ℝ) := by positivity
      exact nrm_entry_55g hε2.le (hΔ n _) (hΔ n _) p1 p2 (h2 J) h3
        (P.natΔ_sq_mul L K xd σ0sq (lt_of_lt_of_le p1 (h2 J))) (P.natΔ_sq_mul L K xd σ0sq (lt_of_lt_of_le p2 h3)) hx2
    | cast b =>
      -- a jet coordinate: `lem:qucommute` and the cross integral
      have hbJ' : b ≠ J := fun hh => hbJ (by rw [hh])
      obtain ⟨C1, hC1, hcr⟩ := P.cross_int_55g L K xd σ0sq hσ h hd hLn hD hxD hJτ hJβ hγJ b (hγa b hbJ')
      obtain ⟨C2, hC2, hsq⟩ := P.sq_int_55g L K xd σ0sq hσ h hd hLn hD hxD b
      obtain ⟨C3, hC3, hsqJ⟩ := P.sq_int_55g L K xd σ0sq hσ h hd hLn hD hxD J
      set ρ : ℝ := (ε / 2) ^ 2 * (κ / 2 * cw)
      have hρ : 0 < ρ := by positivity
      set ε' : ℝ := ρ / (8 * (C2 + 1))
      have hε' : 0 < ε' := by positivity
      obtain ⟨N0, hN0⟩ := hup ε' hε'
      have hJJl : ∀ᶠ n : ℕ in atTop, (κ - ε') * Real.log n ≤ I n (Fin.castSucc J) (Fin.castSucc J) := by
        filter_upwards [hJJ.eventually (lt_mem_nhds (by linarith : κ - ε' < κ)), hlogT.eventually_gt_atTop 0]
          with n h1 h2
        rw [lt_div_iff₀ h2] at h1; exact h1.le
      filter_upwards [hJJl, hJJlow, hwt', hK1, eventually_ge_atTop N0,
        hlogT.eventually_ge_atTop (C1 ^ 2 / ρ + 1)] with n h1 h2 h3 h4 h5 h6
      have hKnR : ((K n : ℕ) : ℝ) = n := by rw [hKn]
      have hUp := hN0 n (by rw [hKn]; exact h5)
      rw [hKnR] at hUp
      have hw := hwpos n h4 b
      have hcr' := hcr n h4
      obtain ⟨hib, hsq'⟩ := hsq n h4
      obtain ⟨hiJ, -⟩ := hsqJ n h4
      set w := wtK_53d d P.powS_55a γ (noiseFreq P.β0 (K n)) b
      have hq := trB_decouple_55g (xd n) P.f0_pos_55g P.f0_meas (P.integrable_exp _ _) hσ (P.cs_meas_55g L n J) hiJ
        (P.cs_meas_55g L n b) hib
      rw [← P.rawInfo_eq_trB_55g, ← P.rawInfo_eq_trB_55g, ← P.rawInfo_eq_trB_55g] at hq
      change (I n _ _ - (∫ ω, P.cs_55g L n J ω * P.cs_55g L n b ω * P.kd_55g K xd σ0sq n ω) / 2) ^ 2 ≤
        ((∫ ω, P.cs_55g L n J ω ^ 2 * P.kd_55g K xd σ0sq n ω) / 2 - I n _ _) *
        ((∫ ω, P.cs_55g L n b ω ^ 2 * P.kd_55g K xd σ0sq n ω) / 2 - I n _ _) at hq
      have hcJ : (∫ ω, P.cs_55g L n J ω ^ 2 * P.kd_55g K xd σ0sq n ω) / 2 ≤ (κ + ε') * Real.log n := by
        rw [P.cs_eq_sJ_55g L hJβ]; exact hUp
      set X := ∫ ω, P.cs_55g L n J ω * P.cs_55g L n b ω * P.kd_55g K xd σ0sq n ω
      set UJ := (∫ ω, P.cs_55g L n J ω ^ 2 * P.kd_55g K xd σ0sq n ω) / 2
      set Ub := ∫ ω, P.cs_55g L n b ω ^ 2 * P.kd_55g K xd σ0sq n ω
      have hlog0 : 0 < Real.log n := by
        have : 0 ≤ C1 ^ 2 / ρ := by positivity
        linarith
      have hIb : 0 ≤ I n (Fin.castSucc b) (Fin.castSucc b) := le_trans (by positivity) (h3 b)
      have hDJ0 : 0 ≤ 2 * ε' * Real.log n := by positivity
      have hUb0 : 0 ≤ Ub := integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (P.kd_nonneg_55g K xd σ0sq hσ n ω)
      have hDb : (UJ - I n (Fin.castSucc J) (Fin.castSucc J)) * (Ub / 2 - I n (Fin.castSucc b) (Fin.castSucc b)) ≤
          2 * ε' * Real.log n * (C2 * w) := by
        have b1 : UJ - I n (Fin.castSucc J) (Fin.castSucc J) ≤ 2 * ε' * Real.log n := by linarith
        have b2 : Ub / 2 - I n (Fin.castSucc b) (Fin.castSucc b) ≤ C2 * w := by linarith
        have b3 : 0 ≤ UJ - I n (Fin.castSucc J) (Fin.castSucc J) := by
          have := trB_self_le_55g (xd n) P.f0_pos_55g P.f0_meas (P.integrable_exp _ _) hσ (P.cs_meas_55g L n J) hiJ
          rw [← P.rawInfo_eq_trB_55g] at this
          exact sub_nonneg.2 this
        exact (mul_le_mul_of_nonneg_left b2 b3).trans (mul_le_mul_of_nonneg_right b1 (by positivity))
      have hX2 : X ^ 2 ≤ C1 ^ 2 * w := by
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) hcr' 2).trans (le_of_eq ?_)
        rw [mul_pow, Real.sq_sqrt hw.le]
      have hx2 : I n (Fin.castSucc J) (Fin.castSucc b) ^ 2 ≤ (ε / 2) ^ 2 * ((κ / 2 * Real.log n) * (cw * w)) := by
        have t1 : I n (Fin.castSucc J) (Fin.castSucc b) ^ 2 ≤
            2 * (I n (Fin.castSucc J) (Fin.castSucc b) - X / 2) ^ 2 + 2 * (X / 2) ^ 2 := by
          nlinarith [sq_nonneg (I n (Fin.castSucc J) (Fin.castSucc b) - X)]
        have t2 : 4 * ε' * C2 ≤ ρ / 2 := by
          have : 4 * ε' * (C2 + 1) = ρ / 2 := by simp only [ε']; field_simp; norm_num
          linarith
        have t3 : C1 ^ 2 ≤ ρ * Real.log n := by
          have : C1 ^ 2 / ρ ≤ Real.log n := by linarith
          rwa [div_le_iff₀ hρ, mul_comm] at this
        have t4 : I n (Fin.castSucc J) (Fin.castSucc b) ^ 2 ≤ (4 * ε' * C2 * Real.log n + C1 ^ 2 / 2) * w := by
          have := hq.trans hDb
          linarith
        have t5 : 4 * ε' * C2 * Real.log n + C1 ^ 2 / 2 ≤ ρ * Real.log n := by
          have := mul_le_mul_of_nonneg_right t2 hlog0.le
          linarith
        refine (t4.trans (mul_le_mul_of_nonneg_right t5 hw.le)).trans (le_of_eq ?_)
        simp only [ρ]; ring
      rw [hΓ]
      have p1 : 0 < κ / 2 * Real.log n := by positivity
      have p2 : 0 < cw * w := by positivity
      exact nrm_entry_55g hε2.le (hΔ n _) (hΔ n _) p1 p2 h2 (h3 b)
        (P.natΔ_sq_mul L K xd σ0sq (lt_of_lt_of_le p1 h2)) (P.natΔ_sq_mul L K xd σ0sq (lt_of_lt_of_le p2 (h3 b))) hx2
  refine ⟨hJJ, hoff, fun η hη => ?_⟩
  -- the efficient information at `η`
  have hIE := P.infoEps_of_a_55a L K xd Δ hΔ σ0sq hσ h hd hLn hD hxD AT hK ⟨hconcl, cw, hcw, hwt⟩
  obtain ⟨⟨cE, hcE, hEig⟩, hst⟩ := P.nlbeta_lan_stab_55a L K xd σ0sq hσ h hLn hK hIE AT hd hD hxD
  obtain ⟨-, hdiff, -⟩ := hst η hη
  have hent : ∀ a b, Tendsto (fun n => M.Γn n η a b - M.Γn n P.η0 a b) atTop (𝓝 0) := fun a b =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hdiff a) b
  have hdiag : Tendsto (fun n => M.Γn n P.η0 (Fin.castSucc J) (Fin.castSucc J)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hJJlow, hlogT.eventually_gt_atTop 0] with n h1 h2
    have := P.natΔ_sq_mul L K xd σ0sq (n := n) (a := Fin.castSucc J) (lt_of_lt_of_le (by positivity) h1)
    rw [hΓ]; rw [← this]; ring
  have hsm : Tendsto (fun n => ∑ i, ∑ j, |(M.Γn n η - M.Γn n P.η0) i j|) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin (q + 1))) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin (q + 1))) fun j _ => (hent i j).abs
    simpa using this
  refine effInfo_tendsto_55g (δ := Δ) hΔ (c := cE / 2) (by positivity) ?_ ?_ ?_ (hlogT.eventually_gt_atTop 0) ?_
  · filter_upwards [hEig, hsm.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < cE / 2))] with n h1 h2 v
    have h3 := P2qf_abs_le (M.Γn n η - M.Γn n P.η0) (WithLp.toLp 2 v)
    rw [P2qf_sub] at h3
    have h4 := (h1 (WithLp.toLp 2 v)).1
    have hn : ‖(WithLp.toLp 2 v : P2Vec (q + 1))‖ ^ 2 = ∑ a, v a ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    rw [hn] at h3 h4
    have hs0 : 0 ≤ ∑ a, v a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    have h5 := mul_le_mul_of_nonneg_right h2 hs0
    have h6 := (abs_le.1 h3).1
    change _ ≤ P2qf (M.Γn n η) (WithLp.toLp 2 v)
    linarith
  · have := (hent (Fin.castSucc J) (Fin.castSucc J)).add hdiag
    simp only [sub_add_cancel, zero_add] at this; exact this
  · intro b hb
    constructor
    · have := (hent (Fin.castSucc J) b).add (hoff b hb)
      simp only [sub_add_cancel, zero_add] at this; exact this
    · have h0 : Tendsto (fun n => M.Γn n P.η0 b (Fin.castSucc J)) atTop (𝓝 0) := (hoff b hb).congr fun n => by
        rw [hΓ, hΓ, hsym n b]; ring
      have := (hent b (Fin.castSucc J)).add h0
      simp only [sub_add_cancel, zero_add] at this; exact this
  · refine hJJ.congr' ?_
    filter_upwards [hJJlow, hlogT.eventually_gt_atTop 0] with n h1 h2
    have h3 := P.natΔ_sq_mul L K xd σ0sq (n := n) (a := Fin.castSucc J) (lt_of_lt_of_le (by positivity) h1)
    congr 1
    exact eq_inv_of_mul_eq_one_right h3

/-- **`prop:qucommute` with measurement error, on designs of `prop:nlorders`** satisfying `ass:design` (the sharp
boundary constant with the smoothness unknown; `thm:part2`(c), "(a)(iii) with the smoothness estimated").

Hypotheses: `ass:nlbeta` (`NlBetaAss_52m`, `QuNearF3w`), which contains `ass:nlnondeg` for the jet; `s_J` differentiable
at the origin (`ass:nlnondeg`: `|∇s_J| ≤ C(1+|ω|)^{-γ_J-1}`; the package only asks for this off the origin); one coordinate
`J` of order `d/2` with `|ω|^ds_J² → A > 0`, all others of order `< d/2`; `n` locations in the bounded set `D`,
`|∂D| = 0`, `|D| > 0`, with `ass:design` and the hypothesis of `prop:nlorders`. Conclusions, with
`κ_J = |D|A|S^{d-1}|/(2d(2π)^d)`:
1. `I_{n,JJ}/log n → κ_Jd/(2β₀)`;
2. `(Γ_n)_{Jb} → 0` for every other coordinate, centred, natural norming;
3. the efficient information about `θ_J`, all other jet coordinates, the smoothness and `σ_ε²` unknown, in raw
   coordinates (`(τ, θ, β, σ_ε²)`), divided by `log n`, has the same limit;
4. so has it with the nuisance fixed at any `η ∈ H`. -/
theorem qucommute_paper_55g (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {CG : ℝ}
    (hF : P.QuNearF3w Θ' γ CG) (hd : 1 ≤ d) (hLn : ∀ n, L n = Lsc P.β0 (K n))
    {J : Fin q} (hJτ : J ≠ P.iτ) (hJβ : J ≠ P.iβ) (hγJ : 2 * γ J = d)
    (hγa : ∀ a, a ≠ J → a ≠ P.iτ → a ≠ P.iβ → 2 * γ a < d)
    (hJ0 : DifferentiableAt ℝ (P.sJ_55g J) 0) {A : ℝ} (hA : 0 < A)
    (hlim : ∀ ε > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * P.sJ_55g J ω ^ 2 - A| ≤ ε)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, K n = n)
    (hdes : AssDesign D xd) (hQ : QuasiUnifK2 D K xd) :
    let M := P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)
    Tendsto (fun n : ℕ => P.rawInfo L K xd σ0sq n (Fin.castSucc J) (Fin.castSucc J) / Real.log n) atTop
        (𝓝 (kapJ_55g d D A P.β0)) ∧
      (∀ b, b ≠ Fin.castSucc J → Tendsto (fun n => M.Γn n P.η0 (Fin.castSucc J) b) atTop (𝓝 0)) ∧
      Tendsto (fun n : ℕ => P2effInfo (P.rawInfo (fun _ => 0) K xd σ0sq n) (Fin.castSucc J) / Real.log n) atTop
        (𝓝 (kapJ_55g d D A P.β0)) ∧
      ∀ η ∈ H, Tendsto (fun n : ℕ => P2effInfo (M.Info n 0 η) (Fin.castSucc J) / Real.log n) atTop
        (𝓝 (kapJ_55g d D A P.β0)) := by
  intro M
  have hK : Tendsto K atTop atTop := by simp only [show K = id from funext hKn]; exact tendsto_id
  obtain ⟨h1, h2, h3⟩ := P.qucommute_core_55g L K xd σ0sq hσ h hF hd hLn hJτ hJβ hγJ hγa hJ0 hA hlim hD hfr hvol hKn
    hQ.1 hdes (P.nlbeta_a_paper_55a L K xd _ _ σ0sq hσ h hF hd hLn hD hQ _ hK)
  refine ⟨h1, h2, (h3 P.η0 h.η0mem).congr fun n => ?_, h3⟩
  rw [show M.Info n 0 P.η0 = P.rawInfo L K xd σ0sq n from P.noisy_info_eq_raw L K xd _ _ σ0sq hσ _ n,
    P.effInfo_raw_eq_55g L K xd σ0sq hJτ n]

/-- **`prop:qucommute` with measurement error, on `ass:nlregular` designs** (`NlRegData`, distinct locations)
satisfying `ass:design`; the conclusions of `qucommute_paper_55g`. -/
theorem qucommute_LR_55g (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {CG : ℝ}
    (hF : P.QuNearF3w Θ' γ CG) (hd : 1 ≤ d) (hLn : ∀ n, L n = Lsc P.β0 (K n))
    {J : Fin q} (hJτ : J ≠ P.iτ) (hJβ : J ≠ P.iβ) (hγJ : 2 * γ J = d)
    (hγa : ∀ a, a ≠ J → a ≠ P.iτ → a ≠ P.iβ → 2 * γ a < d)
    (hJ0 : DifferentiableAt ℝ (P.sJ_55g J) 0) {A : ℝ} (hA : 0 < A)
    (hlim : ∀ ε > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * P.sJ_55g J ω ^ 2 - A| ≤ ε)
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, K n = n) (hxD : ∀ n j, xd n j ∈ D)
    (hdes : AssDesign D xd) (hx : ∀ n, Function.Injective (xd n)) (hLR : NlRegData (2 * P.β0) K xd) :
    let M := P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)
    Tendsto (fun n : ℕ => P.rawInfo L K xd σ0sq n (Fin.castSucc J) (Fin.castSucc J) / Real.log n) atTop
        (𝓝 (kapJ_55g d D A P.β0)) ∧
      (∀ b, b ≠ Fin.castSucc J → Tendsto (fun n => M.Γn n P.η0 (Fin.castSucc J) b) atTop (𝓝 0)) ∧
      Tendsto (fun n : ℕ => P2effInfo (P.rawInfo (fun _ => 0) K xd σ0sq n) (Fin.castSucc J) / Real.log n) atTop
        (𝓝 (kapJ_55g d D A P.β0)) ∧
      ∀ η ∈ H, Tendsto (fun n : ℕ => P2effInfo (M.Info n 0 η) (Fin.castSucc J) / Real.log n) atTop
        (𝓝 (kapJ_55g d D A P.β0)) := by
  intro M
  have hK : Tendsto K atTop atTop := by simp only [show K = id from funext hKn]; exact tendsto_id
  obtain ⟨h1, h2, h3⟩ := P.qucommute_core_55g L K xd σ0sq hσ h hF hd hLn hJτ hJβ hγJ hγa hJ0 hA hlim hD hfr hvol hKn
    hxD hdes (P.nlbeta_a_LR_55a L K xd _ _ σ0sq hσ h hF hd hLn hD hxD hx hLR _ hK)
  refine ⟨h1, h2, (h3 P.η0 h.η0mem).congr fun n => ?_, h3⟩
  rw [show M.Info n 0 P.η0 = P.rawInfo L K xd σ0sq n from P.noisy_info_eq_raw L K xd _ _ σ0sq hσ _ n,
    P.effInfo_raw_eq_55g L K xd σ0sq hJτ n]

end NlBetaFamily

end MLEJets.NlBeta
end

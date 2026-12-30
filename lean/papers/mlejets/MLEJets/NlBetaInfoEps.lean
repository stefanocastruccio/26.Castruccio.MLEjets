import MLEJets.NlBetaMaternFamily
import MLEJets.NlOrders
import MLEJets.Bridge.P2NoisyPbLower

/-!
# `prop:nlbeta`: from `NlBetaInfoConcl` to `ass:infoeps` (the entry point of the (b)/(c) chain)

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a), last sentence: "Proposition `prop:nlnoise` (last sentence)
decouples the noise variance, and Assumption `ass:infoeps` follows as for Proposition `prop:nlorders`." The skeleton
chain for (b) and (c) (`P2_prop_nlbeta_ab`, `P2_prop_nlbeta_c`) takes `ass:infoeps` (`P2Design.InfoEps`) through the
named hypothesis `HypNlBetaInfo`.

* `P2CovData.info_psd` (general): the information at the truth of a concrete noisy model is positive semidefinite.
* **`eigIn_of_diagLower`** (general): `Iₙ ⪰ 0`, `c∑vₐ²Iₐₐ ≤ vᵀIv` and a norming with `δₐ²Iₐₐ ∈ [c₀,C₀]` give
  eigenvalues of `Γₙ = δIδ` in `[cc₀, qC₀]`.
* `rawInfo`, **`noisy_info_eq_raw`**: the information of the noisy model does not depend on the norming `Δ`;
  `natΔ` (`Δ = diag(Iₙ)^{-1/2}`), `natΔ_norm`, **`natΔ_hnorm`** (`Δₐ²Iₐₐ = 1` eventually), **`natΔ_orders`**
  (`Δₐ²N_n^d ∈ [c₁,C₁]` on the jet and `Δₐ log N_n → 0`, used in the proof of (b) for `U_n^+ ⊆ 𝒰_n`).
* **`NlBetaFamily.nlbeta_infoEps`**: `ass:infoeps` (`InfoEps`) for the noisy model of an `NlBetaFamily` from
  `NlBetaInfoConcl`, for any design record `D` whose envelopes satisfy `menv ≤ C_m N_n^d` on the jet (for jet
  `(τ,β)`: `∫_{|ω|≤N_n}m_β² ≍ N_n^d`, `∫_{|ω|≤N_n}1 ≍ N_n^d`), `Kₙ ≥ c_K n` (the index is the sample size), and a
  norming with `Δₐ²Iₐₐ ∈ [c₀,C₀]` (`Δ = diag(Iₙ)^{-1/2}` has `c₀ = C₀ = 1`).
* **`nlbeta_hypNlBetaInfo_maternFamily`**: `HypNlBetaInfo` (`prop:nlbeta`(a) as consumed by `P2_prop_nlbeta_ab`) for
  the Matérn family of `NlBetaMaternFamily` on fill-distance designs; `..._nat` with the natural norming (no norming
  hypothesis).
* **`nlbeta_ab_maternFamily_nat`**: `P2_prop_nlbeta_ab` (`prop:nlbeta`(a),(b)) for the Matérn family with
  `HypNlBetaInfo` discharged; what remains is `HypNlBetaLocal`, `P2LkMain` and the design atoms.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric Matrix GaussianLean Module GaussianLean.Skeleton MLEJets.Bridge

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The information of a concrete noisy model at the truth is positive semidefinite.** -/
theorem P2CovData.info_psd {q r : ℕ} (C : P2CovData q r d) (A : P2Atoms q r C.K) (n : ℕ) :
    ((C.toModel A).Info n 0 (C.toModel A).η0).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext a b
    simp only [conjTranspose_apply, star_trivial]
    exact info_symm C A n b a
  · simp only [star_trivial]
    rw [C.quad_Info_eq A n v]
    exact div_nonneg (trace_inv_mul_inv_self_nonneg _ _ (C.Sig_pd n 0 C.η0) (C.dSigv_symm n v)) zero_le_two

/-- **Eigenvalues of the normed information from a diagonal lower bound** (general). -/
theorem eigIn_of_diagLower {q : ℕ} {I : Matrix (Fin q) (Fin q) ℝ} (hpsd : I.PosSemidef) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ v : Fin q → ℝ, c * ∑ a, v a ^ 2 * I a a ≤ v ⬝ᵥ (I *ᵥ v)) (δ : Fin q → ℝ) {c₀ C₀ : ℝ}
    (hδ : ∀ a, c₀ ≤ δ a ^ 2 * I a a ∧ δ a ^ 2 * I a a ≤ C₀) :
    P2EigIn (P2norm δ I) (c * c₀) (q * C₀) := by
  intro u
  rw [P2qf_eq_dot, P2_norm_sq_eq]
  set w := WithLp.ofLp u
  have hΓpsd : (P2norm δ I).PosSemidef := by
    have hd : (P2diag δ)ᴴ = P2diag δ := by
      ext i j
      simp only [conjTranspose_apply, star_trivial, P2diag]
      by_cases h : i = j
      · subst h; rfl
      · simp [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
    have := hpsd.conjTranspose_mul_mul_same (P2diag δ)
    rwa [hd] at this
  have hdiag : ∀ a, P2norm δ I a a = δ a ^ 2 * I a a := fun a => by rw [P2norm_apply]; ring
  constructor
  · rw [P2norm_dot]
    refine le_trans ?_ (hlow _)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 := (hδ a).1
    have : c * c₀ * w a ^ 2 ≤ c * (w a ^ 2 * (δ a ^ 2 * I a a)) := by
      rw [show c * c₀ * w a ^ 2 = c * (w a ^ 2 * c₀) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) hc.le
    calc c * c₀ * w a ^ 2 ≤ c * (w a ^ 2 * (δ a ^ 2 * I a a)) := this
      _ = c * ((δ a * w a) ^ 2 * I a a) := by ring
  · have := psd_quad_le_of_diag_le hΓpsd (C := C₀) (fun a => (hdiag a).symm ▸ (hδ a).2) w
    linarith

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)


/-! ### The information does not depend on the norming; the natural norming -/

/-- The centred `u_a`-derivative of the field density at the truth, `Dℓ₀(uncentreCLM_{Lₙ}eₐ)f₀` (`0` for the noise). -/
def rawDF (n : ℕ) (a : Fin (q + 1)) : E → ℝ :=
  if h : a = Fin.last q then 0 else
    fun ω => P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single (a.castPred h) 1)) *
      Real.exp (P.ℓ P.ϑ0 P.η0 ω)

/-- `Σ'ₐ` in centred coordinates without norming. -/
def rawDS (n : ℕ) (a : Fin (q + 1)) : Matrix (Fin (K n)) (Fin (K n)) ℝ :=
  specCov volume (xd n) (P.rawDF L n a) + (if a = Fin.last q then (1 : ℝ) else 0) • 1

/-- `Σₙ(0,η₀) = Σ[f₀] + σ₀²I`. -/
def rawS0 (n : ℕ) : Matrix (Fin (K n)) (Fin (K n)) ℝ :=
  specCov volume (xd n) (fun ω => Real.exp (P.ℓ P.ϑ0 P.η0 ω)) + σ0sq • 1

/-- **The information in centred coordinates**, `½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'_b)`, without norming. -/
def rawInfo (n : ℕ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
  Matrix.of fun a b => ((P.rawS0 K xd σ0sq n)⁻¹ * P.rawDS L K xd n a * (P.rawS0 K xd σ0sq n)⁻¹ *
    P.rawDS L K xd n b).trace / 2

lemma noisyCov_Sig_zero (n : ℕ) :
    (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0 = P.rawS0 K xd σ0sq n := by
  simp only [P2CovData.Sig, rawS0, noisyCov]
  congr 2
  · funext ω; rw [P.cpt_zero]
  · simp

lemma noisyDF_eq_raw (n : ℕ) (a : Fin (q + 1)) :
    P.noisyDF L Δ n P.η0 a = fun ω => Δ n a * P.rawDF L n a ω := by
  funext ω
  by_cases h : a = Fin.last q
  · simp [noisyDF, rawDF, h]
  · simp only [noisyDF, rawDF, h, dite_false, cdir, map_smul, smul_eq_mul]
    simp only [MLEJets.Bridge.P1ScoreFamily.jetΔ, Fin.castSucc_castPred]
    ring

lemma noisyCov_dSig (n : ℕ) (a : Fin (q + 1)) :
    (P.noisyCov L K xd Δ hΔ σ0sq hσ).dSig n P.η0 a = P.rawDS L K xd n a := by
  have hΔa := (hΔ n a).ne'
  simp only [P2CovData.dSig, rawDS]
  show (Δ n a)⁻¹ • (specCov volume (xd n) (P.noisyDF L Δ n P.η0 a) +
    (if a = Fin.last q then Δ n (Fin.last q) else 0) • 1) = _
  rw [P.noisyDF_eq_raw L Δ n a, specCov_const_mul, smul_add, smul_smul, inv_mul_cancel₀ hΔa, one_smul, smul_smul]
  congr 2
  split_ifs with h
  · subst h; exact inv_mul_cancel₀ hΔa
  · simp

/-- **The information of the noisy model does not depend on the norming.** -/
theorem noisy_info_eq_raw (A : P2Atoms (q + 1) r K) (n : ℕ) :
    ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 =
      P.rawInfo L K xd σ0sq n := by
  rw [((P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel A).Info_eq n]
  ext a b
  simp only [rawInfo, of_apply]
  show (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ * (P.noisyCov L K xd Δ hΔ σ0sq hσ).dSig n P.η0 a *
    ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ * (P.noisyCov L K xd Δ hΔ σ0sq hσ).dSig n P.η0 b).trace / 2 = _
  rw [P.noisyCov_Sig_zero, P.noisyCov_dSig, P.noisyCov_dSig]
  rfl

/-- **The natural norming** `Δₙₐ = Iₙ,ₐₐ^{-1/2}` (`1` if `Iₙ,ₐₐ ≤ 0`). -/
def natΔ (n : ℕ) (a : Fin (q + 1)) : ℝ :=
  if 0 < P.rawInfo L K xd σ0sq n a a then (Real.sqrt (P.rawInfo L K xd σ0sq n a a))⁻¹ else 1

lemma natΔ_pos : ∀ n a, 0 < P.natΔ L K xd σ0sq n a := fun n a => by
  unfold natΔ
  split_ifs with h
  · exact inv_pos.2 (Real.sqrt_pos.2 h)
  · exact one_pos

/-- With the natural norming, `Δₐ²Iₐₐ = 1` as soon as `Iₐₐ > 0`. -/
lemma natΔ_sq_mul {n : ℕ} {a : Fin (q + 1)} (h : 0 < P.rawInfo L K xd σ0sq n a a) :
    P.natΔ L K xd σ0sq n a ^ 2 * P.rawInfo L K xd σ0sq n a a = 1 := by
  simp only [natΔ, h, ↓reduceIte, inv_pow, Real.sq_sqrt h.le]
  exact inv_mul_cancel₀ h.ne'

/-- **The natural norming satisfies the norming condition** of `nlbeta_infoEps`, given `NlBetaInfoConcl` for any
norming (the information does not depend on it) and the noise lower bound. -/
theorem natΔ_norm (hd : 1 ≤ d) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    {Dset : Set E} (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, xd n j ∈ Dset) (A : P2Atoms (q + 1) r K)
    (hK : Tendsto K atTop atTop)
    (hconcl : NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d) :
    ∀ᶠ n in atTop, ∀ a, 0 < P.rawInfo L K xd σ0sq n a a := by
  obtain ⟨c, C, hc, hev⟩ := hconcl
  have hnoise := P.nlbeta_noise_lower L K xd Δ hΔ σ0sq hσ hd hD hxD A hK
  filter_upwards [hev, hnoise, hK.eventually_ge_atTop 1] with n hn hnz hk1 a
  obtain ⟨hτl, -, hβl, -, -⟩ := hn
  rw [P.noisy_info_eq_raw L K xd Δ hΔ σ0sq hσ A n] at hτl hβl hnz
  have hN : 0 < noiseFreq P.β0 (K n) := by
    unfold noiseFreq
    exact Real.rpow_pos_of_pos (by exact_mod_cast hk1) _
  rcases Fin.eq_castSucc_or_eq_last a with ⟨j, rfl⟩ | rfl
  · rcases h2 j with rfl | rfl
    · exact lt_of_lt_of_le (by positivity) hτl
    · exact lt_of_lt_of_le (by positivity) hβl
  · refine lt_of_lt_of_le ?_ hnz
    have : (1 : ℝ) ≤ ((((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℕ) : ℝ) := by
      show (1 : ℝ) ≤ (K n : ℝ); exact_mod_cast hk1
    positivity


/-- **The norming condition for the natural norming**: `Δₐ²Iₐₐ = 1` eventually, from `NlBetaInfoConcl`. -/
theorem natΔ_hnorm (hd : 1 ≤ d) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    {Dset : Set E} (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, xd n j ∈ Dset) (A : P2Atoms (q + 1) r K)
    (hK : Tendsto K atTop atTop)
    (hconcl : NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in atTop, ∀ a,
      c₀ ≤ P.natΔ L K xd σ0sq n a ^ 2 * ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq
        hσ).toModel A).Info n 0 ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq
        hσ).toModel A).η0 a a ∧
      P.natΔ L K xd σ0sq n a ^ 2 * ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq
        hσ).toModel A).Info n 0 ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq
        hσ).toModel A).η0 a a ≤ C₀ := by
  refine ⟨1, 1, one_pos, ?_⟩
  filter_upwards [P.natΔ_norm L K xd Δ hΔ σ0sq hσ hd h2 hD hxD A hK hconcl] with n hn a
  rw [P.noisy_info_eq_raw L K xd _ _ σ0sq hσ A n, P.natΔ_sq_mul L K xd σ0sq (hn a)]
  exact ⟨le_rfl, le_rfl⟩


/-- **The orders of the natural norming** (`prop:nlbeta`(a): `Δ_{n,τ^cτ^c}^{-2}, Δ_{n,ββ}^{-2} ≍ N_n^d`; proof of (b):
`Δ_{n,ββ} = o(1/L_n)`): `c₁ ≤ Δₐ²N_n^d ≤ C₁` on the jet and `Δₐ log N_n → 0`. -/
theorem natΔ_orders (hd : 1 ≤ d) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    {Dset : Set E} (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, xd n j ∈ Dset) (A : P2Atoms (q + 1) r K)
    (hK : Tendsto K atTop atTop)
    (hconcl : NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d) :
    (∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
      c₁ ≤ P.natΔ L K xd σ0sq n (Fin.castSucc j) ^ 2 * noiseFreq P.β0 (K n) ^ d ∧
      P.natΔ L K xd σ0sq n (Fin.castSucc j) ^ 2 * noiseFreq P.β0 (K n) ^ d ≤ C₁) ∧
    ∀ j : Fin q, Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.castSucc j) * Real.log (noiseFreq P.β0 (K n)))
      atTop (𝓝 0) := by
  obtain ⟨c, C, hc, hev⟩ := hconcl
  have hev' : ∀ᶠ n in atTop, ∀ j : Fin q, 1 ≤ K n ∧
      c * noiseFreq P.β0 (K n) ^ d ≤ P.rawInfo L K xd σ0sq n (Fin.castSucc j) (Fin.castSucc j) ∧
      P.rawInfo L K xd σ0sq n (Fin.castSucc j) (Fin.castSucc j) ≤ C * noiseFreq P.β0 (K n) ^ d := by
    filter_upwards [hev, hK.eventually_ge_atTop 1] with n hn hk j
    obtain ⟨hτl, hτu, hβl, hβu, -⟩ := hn
    rw [P.noisy_info_eq_raw L K xd Δ hΔ σ0sq hσ A n] at hτl hτu hβl hβu
    refine ⟨hk, ?_⟩
    rcases h2 j with rfl | rfl
    · exact ⟨hτl, hτu⟩
    · exact ⟨hβl, hβu⟩
  have hNpos : ∀ n, 1 ≤ K n → 0 < noiseFreq P.β0 (K n) := fun n hk => by
    unfold noiseFreq; exact Real.rpow_pos_of_pos (by exact_mod_cast hk) _
  have hsq : ∀ᶠ n in atTop, ∀ j : Fin q, 0 < noiseFreq P.β0 (K n) ∧
      P.natΔ L K xd σ0sq n (Fin.castSucc j) ^ 2 * P.rawInfo L K xd σ0sq n (Fin.castSucc j) (Fin.castSucc j) = 1 := by
    filter_upwards [hev'] with n hn j
    obtain ⟨hk, hl, -⟩ := hn j
    have hN := hNpos n hk
    exact ⟨hN, P.natΔ_sq_mul L K xd σ0sq (lt_of_lt_of_le (by positivity) hl)⟩
  have hC : 0 < C := by
    obtain ⟨n, hn⟩ := (hev'.and hsq).exists
    by_contra h
    push Not at h
    cases q with
    | zero => exact (Fin.elim0 P.iτ)
    | succ q' =>
      obtain ⟨hk, hl, hu⟩ := hn.1 0
      have hN := (hn.2 0).1
      have : 0 < c * noiseFreq P.β0 (K n) ^ d := by positivity
      nlinarith [pow_pos hN d]
  refine ⟨⟨C⁻¹, c⁻¹, inv_pos.2 hC, ?_⟩, fun j => ?_⟩
  · filter_upwards [hev', hsq] with n hn hs j
    obtain ⟨-, hl, hu⟩ := hn j
    obtain ⟨hN, h1⟩ := hs j
    set x := P.natΔ L K xd σ0sq n (Fin.castSucc j) ^ 2
    set I := P.rawInfo L K xd σ0sq n (Fin.castSucc j) (Fin.castSucc j)
    set N := noiseFreq P.β0 (K n) ^ d
    have hNd : 0 < N := pow_pos hN d
    have hx : 0 ≤ x := sq_nonneg _
    constructor
    · have h : 1 ≤ C * (x * N) := by
        calc (1 : ℝ) = x * I := h1.symm
          _ ≤ x * (C * N) := mul_le_mul_of_nonneg_left hu hx
          _ = C * (x * N) := by ring
      calc C⁻¹ = C⁻¹ * 1 := by ring
        _ ≤ C⁻¹ * (C * (x * N)) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hC.le)
        _ = x * N := by field_simp
    · have h : c * (x * N) ≤ 1 := by
        calc c * (x * N) = x * (c * N) := by ring
          _ ≤ x * I := mul_le_mul_of_nonneg_left hl hx
          _ = 1 := h1
      calc x * N = c⁻¹ * (c * (x * N)) := by field_simp
        _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hc.le)
        _ = c⁻¹ := by ring
  · -- `0 ≤ Δ log N ≤ c^{-1/2} log N / N^{1/2}` and `N → ∞`
    have hNT : Tendsto (fun n => noiseFreq P.β0 (K n)) atTop atTop := by
      have hβ0 : 0 < P.β0 := by
        have : (0 : ℝ) < d := by exact_mod_cast hd
        linarith [P.dim_lt]
      exact (tendsto_rpow_atTop (by positivity)).comp (tendsto_natCast_atTop_atTop.comp hK)
    have hlo := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp hNT).const_mul
      (Real.sqrt c)⁻¹
    rw [mul_zero] at hlo
    refine squeeze_zero' ?_ ?_ hlo
    · filter_upwards [hsq, hNT.eventually_ge_atTop 1] with n hs hN1
      have : 0 ≤ P.natΔ L K xd σ0sq n (Fin.castSucc j) := (P.natΔ_pos L K xd σ0sq n _).le
      exact mul_nonneg this (Real.log_nonneg hN1)
    · filter_upwards [hev', hsq, hNT.eventually_ge_atTop 1] with n hn hs hN1
      obtain ⟨-, hl, -⟩ := hn j
      obtain ⟨hN, h1⟩ := hs j
      set N := noiseFreq P.β0 (K n)
      set δ := P.natΔ L K xd σ0sq n (Fin.castSucc j)
      set I := P.rawInfo L K xd σ0sq n (Fin.castSucc j) (Fin.castSucc j)
      have hδ0 : 0 < δ := P.natΔ_pos L K xd σ0sq n _
      have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
      -- `N ≤ N^d`, so `c N ≤ I`, `δ² ≤ 1/(cN)`, `δ ≤ (√c √N)⁻¹`
      have hNd : N ≤ N ^ d := by
        calc N = N ^ 1 := (pow_one N).symm
          _ ≤ N ^ d := pow_le_pow_right₀ hN1 hd
      have hcI : c * N ≤ I := le_trans (mul_le_mul_of_nonneg_left hNd hc.le) hl
      have hsqN : Real.sqrt N = N ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow N
      have hδsq : δ ^ 2 * (c * N) ≤ 1 := by
        calc δ ^ 2 * (c * N) ≤ δ ^ 2 * I := mul_le_mul_of_nonneg_left hcI (sq_nonneg _)
          _ = 1 := h1
      have hs : δ * (Real.sqrt c * Real.sqrt N) ≤ 1 := by
        have h0 : 0 ≤ δ * (Real.sqrt c * Real.sqrt N) := by positivity
        have : (δ * (Real.sqrt c * Real.sqrt N)) ^ 2 = δ ^ 2 * (c * N) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hN.le]
        nlinarith
      have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
      have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
      have hδle : δ ≤ (Real.sqrt c)⁻¹ * (Real.sqrt N)⁻¹ := by
        have hp : 0 < Real.sqrt c * Real.sqrt N := by positivity
        calc δ = δ * (Real.sqrt c * Real.sqrt N) * (Real.sqrt c * Real.sqrt N)⁻¹ := by field_simp
          _ ≤ 1 * (Real.sqrt c * Real.sqrt N)⁻¹ := mul_le_mul_of_nonneg_right hs (inv_nonneg.2 hp.le)
          _ = (Real.sqrt c)⁻¹ * (Real.sqrt N)⁻¹ := by rw [one_mul, mul_inv]
      calc δ * Real.log N ≤ (Real.sqrt c)⁻¹ * (Real.sqrt N)⁻¹ * Real.log N :=
            mul_le_mul_of_nonneg_right hδle hlog
        _ = (Real.sqrt c)⁻¹ * (Real.log N / N ^ (1 / 2 : ℝ)) := by rw [hsqN]; ring

/-- **`ass:infoeps` from `prop:nlbeta`(a)** on the noisy model of an `NlBetaFamily` with jet `(τ, β)`. -/
theorem nlbeta_infoEps (hd : 1 ≤ d) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    {Dset : Set E} (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, xd n j ∈ Dset) (A : P2Atoms (q + 1) r K)
    (hK : Tendsto K atTop atTop) {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (hconcl : NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d)
    (hnorm : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in atTop, ∀ a,
      c₀ ≤ Δ n a ^ 2 * ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 a a ∧
      Δ n a ^ 2 * ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 a a ≤ C₀)
    (Ds : P2Design ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A)) {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin q, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq P.β0 (K n) ^ d) :
    Ds.InfoEps (Fin.last q) := by
  obtain ⟨c, C, hc, hev⟩ := hconcl
  obtain ⟨c₀, C₀, hc₀, hnorm'⟩ := hnorm
  have hnoise := P.nlbeta_noise_lower L K xd Δ hΔ σ0sq hσ hd hD hxD A hK
  refine ⟨rfl, min (min (c / Cm) (cK / (4 * σ0sq ^ 2))) (c * c₀), (q + 1 : ℕ) * C₀, ?_, ?_⟩
  · exact lt_min (lt_min (div_pos hc hCm) (by positivity)) (mul_pos hc hc₀)
  filter_upwards [hev, hnorm', hnoise, hmenv, hKn] with n hn hnn hnz hme hkn
  obtain ⟨hτl, -, hβl, -, hq⟩ := hn
  refine ⟨fun a ha => ?_, ?_, ?_⟩
  · -- the jet coordinates
    have hae : a ≠ Fin.last q := fun h => ha (by rw [h]; rfl)
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hae
    have hlow : c * noiseFreq P.β0 (K n) ^ d ≤ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 (Fin.castSucc j) (Fin.castSucc j) := by
      rcases h2 j with rfl | rfl
      · exact hτl
      · exact hβl
    have hm := hme j
    have hmn : 0 ≤ Ds.menv n (Fin.castSucc j) ∨ Ds.menv n (Fin.castSucc j) < 0 := le_or_gt _ _
    have hmin : min (min (c / Cm) (cK / (4 * σ0sq ^ 2))) (c * c₀) ≤ c / Cm :=
      (min_le_left _ _).trans (min_le_left _ _)
    rcases hmn with hm0 | hm0
    · calc min (min (c / Cm) (cK / (4 * σ0sq ^ 2))) (c * c₀) * Ds.menv n (Fin.castSucc j)
          ≤ c / Cm * (Cm * noiseFreq P.β0 (K n) ^ d) := mul_le_mul hmin hm hm0 (div_pos hc hCm).le
        _ = c * noiseFreq P.β0 (K n) ^ d := by field_simp
        _ ≤ _ := hlow
    · have hI0 : 0 ≤ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 (Fin.castSucc j) (Fin.castSucc j) :=
        (P2CovData.info_psd _ A n).diag_nonneg
      have hpos : 0 < min (min (c / Cm) (cK / (4 * σ0sq ^ 2))) (c * c₀) :=
        lt_min (lt_min (div_pos hc hCm) (by positivity)) (mul_pos hc hc₀)
      nlinarith
  · -- the noise coordinate
    have hmin : min (min (c / Cm) (cK / (4 * σ0sq ^ 2))) (c * c₀) ≤ cK / (4 * σ0sq ^ 2) :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hN : ((((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℕ) : ℝ) = K n := rfl
    rw [hN] at hnz
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc min (min (c / Cm) (cK / (4 * σ0sq ^ 2))) (c * c₀) * (n : ℝ) ≤ cK / (4 * σ0sq ^ 2) * n :=
          mul_le_mul_of_nonneg_right hmin hn0
      _ = 1 / (4 * σ0sq ^ 2) * (cK * n) := by ring
      _ ≤ 1 / (4 * σ0sq ^ 2) * K n := mul_le_mul_of_nonneg_left hkn (by positivity)
      _ ≤ _ := hnz
  · -- the eigenvalues of `Γₙ`
    have hE := eigIn_of_diagLower (P2CovData.info_psd _ A n) hc hq (Δ n) (c₀ := c₀) (C₀ := C₀) hnn
    intro u
    obtain ⟨h1, h2'⟩ := hE u
    have hmin : min (min (c / Cm) (cK / (4 * σ0sq ^ 2))) (c * c₀) ≤ c * c₀ := min_le_right _ _
    have hu : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
    have hq1 : ((Fintype.card (Fin (q + 1)) : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) := by simp
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_right hmin hu) h1
    · show P2qf (P2norm (Δ n) _) u ≤ _
      simpa using h2'

end NlBetaFamily

section Matern

variable {r : ℕ} (a : P2Vec r → ℝ) (βm β0 : ℝ) (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0)
  (τ0 : ℝ) (η0 : P2Vec r)

open GaussianLean.Taper in
/-- **`HypNlBetaInfo` for the Matérn family** (smoothness and log scale as the jet, range as a nuisance): the
named hypothesis `prop:nlbeta`(a) of `P2_prop_nlbeta_ab` holds for the noisy model on fill-distance designs, for
every design record whose envelopes are `O(N_n^d)` on the jet, when `Kₙ ≥ c_Kn` and the norming has
`Δₐ²Iₐₐ ∈ [c₀,C₀]`. -/
theorem nlbeta_hypNlBetaInfo_maternFamily (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (hnorm : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in atTop, ∀ b,
      c₀ ≤ Δ n b ^ 2 * (((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        (((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 b b ∧
      Δ n b ^ 2 * (((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        (((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 b b ≤ C₀)
    (Ds : P2Design (((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d) :
    Ds.HypNlBetaInfo (Fin.last 2) := fun _ _ =>
  (maternNlBeta a βm β0 ha hdm hmβ τ0 η0).nlbeta_infoEps L K xd Δ hΔ σ0sq hσ hd
    (fun b => by fin_cases b <;> simp [maternNlBeta]) hD hxD A hK hcK hKn
    (nlbeta_infoConcl_maternFamily a βm β0 ha hdm hmβ τ0 η0 hd L K xd Δ hΔ σ0sq hσ hL hD hDi hxD hx A hK hfill)
    hnorm Ds hCm hmenv

open GaussianLean.Taper in
/-- **`HypNlBetaInfo` for the Matérn family with the natural norming `Δₙ = diag(Iₙ)^{-1/2}`**: no norming
hypothesis is left. -/
theorem nlbeta_hypNlBetaInfo_maternFamily_nat (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (Ds : P2Design (((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyCov L K xd
      ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d) :
    Ds.HypNlBetaInfo (Fin.last 2) := by
  have h2 : ∀ b : Fin 2, b = (maternNlBeta a βm β0 ha hdm hmβ τ0 η0).iτ ∨
      b = (maternNlBeta a βm β0 ha hdm hmβ τ0 η0).iβ := fun b => by fin_cases b <;> simp [maternNlBeta]
  exact nlbeta_hypNlBetaInfo_maternFamily a βm β0 ha hdm hmβ τ0 η0 hd L K xd
    ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ hL hD hDi hxD hx A hK
    hfill hcK hKn ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ_hnorm L K xd
      ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ hd h2 hD hxD A hK
      (nlbeta_infoConcl_maternFamily a βm β0 ha hdm hmβ τ0 η0 hd L K xd
      ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ hL hD hDi hxD hx A hK hfill))
    Ds hCm hmenv

open GaussianLean.Taper in
/-- **`prop:nlbeta`(a),(b) for the Matérn family** (`P2_prop_nlbeta_ab` with `HypNlBetaInfo` discharged): with the
natural norming, `ass:infoeps`, LAN at `η₀`, stability in the nuisance and efficiency of the one-step estimator.
Remaining named hypotheses: `HypNlBetaLocal` (the verification of `sec:lk-hyp` in centred coordinates, proof of (b)),
the tools `P2LkMain` (`thm:lk-main`), and the design record's `nlbeta`, `fill ∨ locregBeta` atoms. -/
theorem nlbeta_ab_maternFamily_nat (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (Ds : P2Design (((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyCov L K xd
      ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    (nobs : ℕ → ℝ) (tool : P2LkMain (((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyCov L K xd
      ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A) nobs)
    (H : Set (P2Vec r)) (hloc : Ds.HypNlBetaLocal nobs H) (hb : Ds.nlbeta)
    (hdes : Ds.fill ∨ Ds.locregBeta) :
    let M := ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyCov L K xd
      ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A
    Ds.InfoEps (Fin.last 2) ∧ M.LAN M.η0 ∧
    (∀ η ∈ H, Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0) ∧
    (∀ (ηs : P2Vec r), ηs ∈ H → ∀ (calU : ℕ → Set (P2Vec (2 + 1))), (∀ n, Convex ℝ (calU n)) →
      (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ calU n) →
      ∀ ut Ihat T, P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat → M.IsOneStep ηs calU ut Ihat T →
        ∀ η ∈ H, M.Expand T η) :=
  P2_prop_nlbeta_ab Ds nobs (Fin.last 2) tool H
    (nlbeta_hypNlBetaInfo_maternFamily_nat a βm β0 ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A hK hfill
      hcK hKn Ds hCm hmenv) hloc hb hdes

end Matern

end MLEJets.NlBeta

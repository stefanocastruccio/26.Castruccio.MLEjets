import MLEJets.NlBetaQuFarAt
import MLEJets.CorFar
import MLEJets.GridTaper.FarGridBlocksSeq

/-!
# `prop:qumle`, far region: the block data of `cor:far`(b) along the sequence

Paper: `supp/tool_far.tex`, `cor:far`(b) (quasi-uniform designs, `𝓛 = (1/d)log n`, `ρ = 𝓛^{-κ₃}`,
`K = n^{1/d}𝓛^{-κ₁}`, `κ₃ > (κ₁+2)d + 3`, `κ = n𝓛^{-(κ₁+2)d-2}`), for the noiseless model of `prop:qumle`.

* `psd_sub_smul_of_form` / `psd_smul_sub_of_form`: quadratic-form bounds to Loewner order.
* `farSet_eig`: at every `n`, `λI ≤ Σₙ(u,η) ≤ ΛI` on the far set (Wendland-type bound and `‖Σ[g]‖ ≤ n∫g`), so the
  trivial block data of `farBlockData_crude` exist at every `n`.
* **`quFar_blocks`**: from the paper's hypotheses (`QuNearF`, `QuFarF`, the quasi-uniform design with separation
  `c_sn^{-1/d}`, `|Lₙ − (1/d)log n| ≤ B_L`, `C₀ > 1`) and the named input `QuFR2` (`lem:nlsparse`(b)) with
  `εₙ ≤ C𝓛^{-1-η}`: a `FarBlockData` on the far set `Afₙ` at every `n`, the budget of `prop:far` eventually,
  `κₙ → ∞`, `log 𝒩ₙ = o(κₙ)` and `κₙ ≥ cn(log n)^{-C}`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Matrix MLEJets.QuFar MLEJets.FarBlocks
open MLEJets.Bridge GaussianLean.Skeleton
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma smul_one_isHermitian {n : ℕ} (c : ℝ) : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; simp

/-- Lower quadratic-form bound to Loewner order. -/
lemma psd_sub_smul_of_form {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) {c : ℝ}
    (h : ∀ b : Fin n → ℝ, c * ∑ i, b i ^ 2 ≤ b ⬝ᵥ (M *ᵥ b)) : (M - c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hM.sub (smul_one_isHermitian c)) fun b => ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have : b ⬝ᵥ b = ∑ i, b i ^ 2 := by simp [dotProduct, sq]
  rw [this]; linarith [h b]

/-- Upper quadratic-form bound to Loewner order. -/
lemma psd_smul_sub_of_form {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) {c : ℝ}
    (h : ∀ b : Fin n → ℝ, b ⬝ᵥ (M *ᵥ b) ≤ c * ∑ i, b i ^ 2) : (c • (1 : Matrix (Fin n) (Fin n) ℝ) - M).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ((smul_one_isHermitian c).sub hM) fun b => ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have : b ⬝ᵥ b = ∑ i, b i ^ 2 := by simp [dotProduct, sq]
  rw [this]; linarith [h b]

lemma specCov_isHermitian {n : ℕ} (x : Fin n → E) (g : E → ℝ) : (specCov volume x g).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact specCov_symm _ _


/-! ### Scalar rates of `cor:far`(b) -/

open NlBetaFamily

lemma lf_tendsto (hd : 1 ≤ d) {Kd : ℕ → ℕ} (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) :
    Tendsto (fun n => Lf d Kd n) atTop atTop := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  exact (Real.tendsto_log_atTop.comp hK).atTop_div_const hd0

lemma sF_le {Lχ Λ : ℝ} (hLχ : 0 < Lχ) (hΛ : 1 ≤ Λ) : sF Lχ Λ ≤ 4 * Real.pi * Λ ^ 2 / Lχ := by
  have h1 : (⌈Λ ^ 2⌉₊ : ℝ) ≤ 2 * Λ ^ 2 := by
    have := Nat.ceil_lt_add_one (sq_nonneg Λ)
    nlinarith
  unfold sF
  rw [div_le_div_iff_of_pos_right hLχ]
  nlinarith [Real.pi_pos]

lemma sF_pos {Lχ Λ : ℝ} (hLχ : 0 < Lχ) (hΛ : 1 ≤ Λ) : 0 < sF Lχ Λ := by
  have : (1 : ℝ) ≤ ⌈Λ ^ 2⌉₊ := by
    have : (1 : ℝ) ≤ Λ ^ 2 := by nlinarith
    exact this.trans (Nat.le_ceil _)
  unfold sF; positivity

lemma KF_eq (κ₁ Λ : ℝ) : KF κ₁ Λ = Real.exp (1 * Λ) / Λ ^ κ₁ := by
  rw [KF, one_mul, div_eq_inv_mul]

lemma KF_tendsto (κ₁ : ℝ) : Tendsto (fun Λ => KF κ₁ Λ) atTop atTop := by
  simp_rw [KF_eq]; exact tendsto_exp_mul_div_rpow_atTop κ₁ 1 one_pos

lemma KF_pos {κ₁ Λ : ℝ} (hΛ : 0 < Λ) : 0 < KF κ₁ Λ := by unfold KF; positivity

/-- `Λ²s/K ≤ (4π/L_χ)Λ^{4+κ₁}e^{-Λ}` for `Λ ≥ 1`. -/
lemma sF_div_KF_le {Lχ κ₁ Λ : ℝ} (hLχ : 0 < Lχ) (hΛ : 1 ≤ Λ) :
    Λ ^ 2 * (sF Lχ Λ / KF κ₁ Λ) ≤ 4 * Real.pi / Lχ * (Λ ^ (4 + κ₁) * Real.exp (-1 * Λ)) := by
  have hΛ0 : 0 < Λ := by linarith
  have hK : 0 < KF κ₁ Λ := KF_pos hΛ0
  have e : Λ ^ (4 + κ₁) * Real.exp (-1 * Λ) = Λ ^ 4 * (1 / KF κ₁ Λ) := by
    rw [KF, Real.rpow_add hΛ0, neg_one_mul, Real.exp_neg]
    rw [show Λ ^ (4 : ℝ) = Λ ^ (4 : ℕ) by norm_cast]
    field_simp
  rw [e]
  have h := sF_le (Λ := Λ) hLχ hΛ
  have hs0 := (sF_pos (Λ := Λ) hLχ hΛ).le
  calc Λ ^ 2 * (sF Lχ Λ / KF κ₁ Λ) ≤ Λ ^ 2 * (4 * Real.pi * Λ ^ 2 / Lχ / KF κ₁ Λ) := by gcongr
    _ = 4 * Real.pi / Lχ * (Λ ^ 4 * (1 / KF κ₁ Λ)) := by ring

lemma sF_div_KF_tendsto {Lχ κ₁ : ℝ} (hLχ : 0 < Lχ) :
    Tendsto (fun Λ => Λ ^ 2 * (sF Lχ Λ / KF κ₁ Λ)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 + κ₁) 1 one_pos).const_mul (4 * Real.pi / Lχ)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Λ hΛ
    have := sF_pos (Λ := Λ) hLχ hΛ
    have := KF_pos (κ₁ := κ₁) (by linarith : (0 : ℝ) < Λ)
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Λ hΛ
    exact sF_div_KF_le hLχ hΛ

/-- **The band scale is large enough for `eq:far-bandK`**: for `C₀ > 1` and any `A`, eventually
`C₀(Λ − κ₁log Λ) ≥ Λ + A`. -/
lemma log_gap {C0 κ₁ A : ℝ} (hC0 : 1 < C0) (hκ₁ : 0 ≤ κ₁) :
    ∀ᶠ Λ in atTop, Λ + A ≤ C0 * (Λ - κ₁ * Real.log Λ) := by
  have hc : 0 < (C0 - 1) / (2 * (C0 * κ₁ + 1)) := div_pos (by linarith) (by positivity)
  have h1 := Real.isLittleO_log_id_atTop.def hc
  filter_upwards [h1, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * (|A| + 1) / (C0 - 1))]
    with Λ hl hΛ hΛA
  simp only [Real.norm_eq_abs, id] at hl
  have hl0 : 0 ≤ Real.log Λ := Real.log_nonneg hΛ
  rw [abs_of_nonneg hl0, abs_of_nonneg (by linarith)] at hl
  have h2 : C0 * κ₁ * Real.log Λ ≤ (C0 - 1) / 2 * Λ := by
    have : C0 * κ₁ * Real.log Λ ≤ (C0 * κ₁ + 1) * Real.log Λ := by nlinarith
    refine this.trans ?_
    calc (C0 * κ₁ + 1) * Real.log Λ ≤ (C0 * κ₁ + 1) * ((C0 - 1) / (2 * (C0 * κ₁ + 1)) * Λ) := by gcongr
      _ = (C0 - 1) / 2 * Λ := by field_simp
  have h3 : |A| + 1 ≤ (C0 - 1) / 2 * Λ := by
    rw [div_le_iff₀ (by linarith)] at hΛA; linarith
  have := le_abs_self A
  nlinarith

/-- The eigenvalue condition of `farFR1_sep` for large `n`: with `t = n^{-1/d}`, `ϱ = min(c_st, 1) ≥ min(c_s,1)t`,
so `n^{-(e/d+1)} ≤ c ϱ^e` once `n ≥ 1/(c·min(c_s,1)^e)`. -/
lemma cl_bound {cc cs e Kn dd : ℝ} (hcc : 0 < cc) (hcs : 0 < cs) (hdd : 0 < dd) (he : 0 ≤ e) (hK1 : 1 ≤ Kn)
    (hlarge : 1 / (cc * min cs 1 ^ e) ≤ Kn) :
    Kn ^ (-(e / dd + 1)) ≤ cc * (min (cs * Kn ^ (-(1 / dd))) 1) ^ e := by
  have hK0 : 0 < Kn := by linarith
  set t := Kn ^ (-(1 / dd)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hK0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK1 (by have := div_pos one_pos hdd; linarith)
  have hm0 : 0 < min cs 1 := lt_min hcs one_pos
  have hmin : min cs 1 * t ≤ min (cs * t) 1 := by
    refine le_min (mul_le_mul_of_nonneg_right (min_le_left _ _) ht0.le) ?_
    calc min cs 1 * t ≤ 1 * 1 := mul_le_mul (min_le_right _ _) ht1 ht0.le zero_le_one
      _ = 1 := one_mul 1
  have h1 : (min cs 1 * t) ^ e ≤ (min (cs * t) 1) ^ e :=
    Real.rpow_le_rpow (by positivity) hmin he
  have h2 : (min cs 1 * t) ^ e = min cs 1 ^ e * Kn ^ (-(e / dd)) := by
    rw [Real.mul_rpow hm0.le ht0.le, ht, ← Real.rpow_mul hK0.le]; congr 2; ring
  have h3 : Kn ^ (-(e / dd + 1)) = Kn ^ (-(e / dd)) * Kn⁻¹ := by
    rw [show -(e / dd + 1) = -(e / dd) + -1 by ring, Real.rpow_add hK0, Real.rpow_neg_one]
  have hcm : 0 < cc * min cs 1 ^ e := by positivity
  have h4 : Kn⁻¹ ≤ cc * min cs 1 ^ e := by
    rw [div_le_iff₀ hcm] at hlarge
    rw [inv_le_iff_one_le_mul₀ hK0]; linarith
  have hKe : 0 < Kn ^ (-(e / dd)) := Real.rpow_pos_of_pos hK0 _
  calc Kn ^ (-(e / dd + 1)) = Kn ^ (-(e / dd)) * Kn⁻¹ := h3
    _ ≤ Kn ^ (-(e / dd)) * (cc * min cs 1 ^ e) := mul_le_mul_of_nonneg_left h4 hKe.le
    _ = cc * (min cs 1 * t) ^ e := by rw [h2]; ring
    _ ≤ cc * (min (cs * t) 1) ^ e := mul_le_mul_of_nonneg_left h1 hcc.le

/-- `m ≍ n𝓛^{-(κ₁+2)d}`: `K^d/s^d ≥ (L_χ/(4π))^d n 𝓛^{-(κ₁+2)d}` for `K = 𝓛^{-κ₁}e^𝓛`, `e^{d𝓛} = n`. -/
lemma KF_div_sF_pow_ge {Lχ κ₁ Λ Kn : ℝ} (hLχ : 0 < Lχ) (hΛ : 1 ≤ Λ) (hK : Real.exp (d * Λ) = Kn) :
    (Lχ / (4 * Real.pi)) ^ d * Kn * Λ ^ (-((κ₁ + 2) * d)) ≤ KF κ₁ Λ ^ d / sF Lχ Λ ^ d := by
  have hΛ0 : 0 < Λ := by linarith
  have hs0 := sF_pos (Λ := Λ) hLχ hΛ
  have hsle := sF_le (Λ := Λ) hLχ hΛ
  have h1 : ((Λ ^ κ₁)⁻¹) ^ d = Λ ^ (-(κ₁ * d)) := by
    rw [← Real.rpow_neg hΛ0.le, ← Real.rpow_natCast, ← Real.rpow_mul hΛ0.le]; ring_nf
  have hKd : KF κ₁ Λ ^ d = Kn * Λ ^ (-(κ₁ * d)) := by
    rw [KF, mul_pow, h1, ← Real.exp_natCast_mul, hK]; ring
  have hsd : sF Lχ Λ ^ d ≤ (4 * Real.pi / Lχ) ^ d * Λ ^ ((2 * d : ℕ) : ℝ) := by
    calc sF Lχ Λ ^ d ≤ (4 * Real.pi * Λ ^ 2 / Lχ) ^ d := pow_le_pow_left₀ hs0.le hsle d
      _ = (4 * Real.pi / Lχ) ^ d * Λ ^ ((2 * d : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, pow_mul, ← mul_pow]; ring
  rw [hKd, le_div_iff₀ (by positivity)]
  have e1 : Λ ^ (-((κ₁ + 2) * d)) * Λ ^ ((2 * d : ℕ) : ℝ) = Λ ^ (-(κ₁ * d)) := by
    rw [← Real.rpow_add hΛ0]; congr 1; push_cast; ring
  have hKn : 0 ≤ Kn := by rw [← hK]; positivity
  calc (Lχ / (4 * Real.pi)) ^ d * Kn * Λ ^ (-((κ₁ + 2) * d)) * sF Lχ Λ ^ d
      ≤ (Lχ / (4 * Real.pi)) ^ d * Kn * Λ ^ (-((κ₁ + 2) * d)) *
          ((4 * Real.pi / Lχ) ^ d * Λ ^ ((2 * d : ℕ) : ℝ)) := by gcongr
    _ = ((Lχ / (4 * Real.pi)) * (4 * Real.pi / Lχ)) ^ d * Kn *
          (Λ ^ (-((κ₁ + 2) * d)) * Λ ^ ((2 * d : ℕ) : ℝ)) := by rw [mul_pow]; ring
    _ = Kn * Λ ^ (-(κ₁ * d)) := by
          rw [e1, show Lχ / (4 * Real.pi) * (4 * Real.pi / Lχ) = 1 by field_simp]; ring

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **Uniform eigenvalue bounds on the far set at one `n`** (for the trivial block data at small `n`). -/
theorem farSet_eig (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (Δ : ℕ → Fin q → ℝ) {Θc Θn : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)}
    {βm βp cP CP Mη G cb K₀ : ℝ} {Lω : (Fin q → ℝ) → P2Vec r → E → (E →L[ℝ] ℝ)}
    (hF : P.QuFarF Θc Θn H H₁ βm βp cP CP Mη G cb K₀ Lω) (hβp : 0 ≤ βp) {cs : ℝ} (hcs : 0 < cs) (b : ℕ → ℝ)
    (n : ℕ) (hK1 : 1 ≤ Kd n) (hsep : ∀ j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k)) :
    ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧ ∀ θ ∈ P.farSet L Δ Θn H₁ b n,
      (specCov volume (x n) ((P.p1CovC L Kd x Δ).F n θ.1 θ.2) -
        lam • (1 : Matrix (Fin (Kd n)) (Fin (Kd n)) ℝ)).PosSemidef ∧
      (Lam • (1 : Matrix (Fin (Kd n)) (Fin (Kd n)) ℝ) -
        specCov volume (x n) ((P.p1CovC L Kd x Δ).F n θ.1 θ.2)).PosSemidef := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨cW, hcW, hW⟩ := hypMinEig_sep (d := d) hβp
  set ϱ := min (cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ)))) 1 with hϱ
  have hϱ0 : 0 < ϱ :=
    lt_min (mul_pos hcs (Real.rpow_pos_of_pos (by exact_mod_cast hK1) _)) one_pos
  have hcP := hF.cP_pos
  set lam := cW * cP * ϱ ^ (2 * βp - d) with hlam
  have hlam0 : 0 < lam := mul_pos (mul_pos hcW hcP) (Real.rpow_pos_of_pos hϱ0 _)
  have hs : (Module.finrank ℝ E : ℝ) < 2 * βm := by simpa using hF.βlo
  set I0 := ∫ ω : E, (1 + ‖ω‖) ^ (-(2 * βm)) with hI0
  have hint0 : Integrable (fun ω : E => (1 + ‖ω‖) ^ (-(2 * βm))) := integrable_one_add_norm hs
  set Lam := max lam ((Kd n : ℝ) * (CP * I0)) with hLam
  refine ⟨lam, Lam, hlam0, le_max_left _ _, fun θ hθ => ?_⟩
  obtain ⟨hθn, -, hη⟩ := hθ
  have hθc := hF.sub hθn
  have hηH := hF.sub1 hη
  set g := (P.p1CovC L Kd x Δ).F n θ.1 θ.2 with hg
  have hgi : Integrable g := (P.p1CovC L Kd x Δ).F_int n θ.1 θ.2
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => (Real.exp_pos _).le
  have hglo : ∀ ω, cP * (1 + ‖ω‖) ^ (-(2 * βp)) ≤ g ω := by
    intro ω
    refine le_trans ?_ (hF.lo _ hθc _ hηH ω)
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) ?_)
      hcP.le
    linarith [(hF.βrange _ hθc).2]
  have hCP : 0 ≤ CP := by
    have h := (Real.exp_pos _).le.trans (hF.hi _ hθc _ hηH 0)
    have : 0 < (1 + ‖(0 : E)‖) ^ (-(2 * P.cptN L Δ n θ.1 P.iβ)) := by positivity
    exact nonneg_of_mul_nonneg_left h this
  have hghi : ∀ ω, g ω ≤ CP * (1 + ‖ω‖) ^ (-(2 * βm)) := by
    intro ω
    refine (hF.hi _ hθc _ hηH ω).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) ?_) hCP
    linarith [(hF.βrange _ hθc).1]
  have hquad : ∀ b : Fin (Kd n) → ℝ, b ⬝ᵥ (specCov volume (x n) g *ᵥ b) =
      gramForm volume (innerSL ℝ) (x n) g b := fun b => by
    rw [specCov_eq_covMat]; exact covMat_quad volume (innerSL ℝ) (x n) hgi b
  refine ⟨psd_sub_smul_of_form (specCov_isHermitian _ _) fun b => ?_,
    psd_smul_sub_of_form (specCov_isHermitian _ _) fun b => ?_⟩
  · rw [hquad]
    exact hW g hgi cP hcP.le hglo ϱ hϱ0 (min_le_right _ _) (Kd n) (x n)
      (fun j k hjk => (min_le_left _ _).trans (hsep j k hjk)) b
  · rw [hquad]
    have h1 := gramForm_le_card volume (innerSL ℝ) (x n) hgi hg0 b
    have h2 : ∫ ω, g ω ≤ CP * I0 := by
      rw [hI0, ← integral_const_mul]
      exact integral_mono hgi (hint0.const_mul _) hghi
    have hb : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    simp only [Fintype.card_fin] at h1
    calc gramForm volume (innerSL ℝ) (x n) g b ≤ (Kd n : ℝ) * (∫ ω, g ω) * ∑ i, b i ^ 2 := h1
      _ ≤ (Kd n : ℝ) * (CP * I0) * ∑ i, b i ^ 2 := by gcongr
      _ ≤ Lam * ∑ i, b i ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) hb

end NlBetaFamily

end MLEJets.NlBeta

import MLEJets.Bridge.P1CorVerifyA

/-!
# `cor:verify`(a): `ass:ident` (`lem:gdkl`) on the concrete Part 1 model, `τ` and one boundary coordinate

Paper: `supp/part1.tex`, Corollary `cor:verify`(a) (l.243-262), Lemma `lem:gdkl` (l.387-401).

General (any `P1CovData`, any whitening):
* `hsS`: `‖M‖²_HS = ∑ᵢₗ Mᵢₗ²`; `hsS_add_ge` (`‖A+B‖² ≥ ½‖A‖² - ‖B‖²`), `hsS_smul`, `hsS_const_add`
  (`‖c I + B‖² = c²k + 2c tr B + ‖B‖²`);
* `l2MatF`: the compression `ΠgΠ` of a frequency symbol; `l2MatF_add`, `l2MatF_const_mul`, `l2MatF_const`;
* `hsS_l2MatF_le_w`: `‖ΠgΠ‖²_HS ≤ C B²` for `|g| ≤ B(1+|ω|)^{-d}` (`lem:gdhs`, `gdhs_d_paper`);
  `abs_trace_l2MatF_le`: `|tr ΠgΠ| = |∫g dμ_T| ≤ C B n^{1/2}` for `|g| ≤ B(1+|ω|)^{-d/2}`.
* `exp_sub_one_sub_le`, `abs_exp_sub_one_ge`: elementary exponential bounds.

The route differs from the paper's proof of `lem:gdkl` in one point: the band bound is not obtained from
`ass:L`(iv) and `pa-eq:single` for each symbol `g_θ`, but from the Taylor expansion `g_θ/g_{θ₀} - 1 = (θ-θ₀)s_θ + R_θ`,
`|R_θ| ≤ C(θ-θ₀)²(1+|ω|)^{-d}` (from `ass:L`(ii) on the convex `Θ'`), whose remainder has bounded Hilbert–Schmidt
norm, so `tr{(Πg_θΠ)²} ≥ ½(θ-θ₀)²tr{(Πs_θΠ)²} - C = (θ-θ₀)²I_{θθ} - C` uniformly on `Θ`, and
`I_{θθ} ~ κ log n` (`gd-cor:universal`). In particular `ass:L`(iv) is not needed in this case: it follows from
(ii)–(iii).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin

set_option linter.unusedSectionVars false

/-! ### Hilbert–Schmidt algebra -/

section HS

variable {k : ℕ}

/-- `‖M‖²_HS = ∑ᵢₗ Mᵢₗ²`. -/
def hsS (M : Matrix (Fin k) (Fin k) ℝ) : ℝ := ∑ i, ∑ l, M i l ^ 2

lemma hsS_nonneg (M : Matrix (Fin k) (Fin k) ℝ) : 0 ≤ hsS M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma hsS_add_ge (A B : Matrix (Fin k) (Fin k) ℝ) : (1 / 2) * hsS A - hsS B ≤ hsS (A + B) := by
  unfold hsS
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  simp only [Matrix.add_apply]
  nlinarith [sq_nonneg (A i l + 2 * B i l)]

lemma hsS_smul (c : ℝ) (M : Matrix (Fin k) (Fin k) ℝ) : hsS (c • M) = c ^ 2 * hsS M := by
  unfold hsS
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]; ring

lemma hsS_const_add (c : ℝ) (B : Matrix (Fin k) (Fin k) ℝ) :
    hsS (c • (1 : Matrix (Fin k) (Fin k) ℝ) + B) = c ^ 2 * k + 2 * c * B.trace + hsS B := by
  unfold hsS
  have e : ∀ i l, ((c • (1 : Matrix (Fin k) (Fin k) ℝ) + B) i l) ^ 2 =
      (if i = l then c ^ 2 + 2 * c * B i l else 0) + B i l ^ 2 := by
    intro i l
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  simp_rw [e, Finset.sum_add_distrib]
  congr 1
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.trace, Matrix.diag, ← Finset.mul_sum]
  ring

lemma hsS_eq_trace {M : Matrix (Fin k) (Fin k) ℝ} (hM : Mᵀ = M) : (M * M).trace = hsS M :=
  trace_mul_self_eq_sum_sq hM

end HS

/-! ### Compressions of frequency symbols -/

namespace P1CovData

variable {q : ℕ} {N : Type*} {d : ℕ} {C : P1CovData q N d}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The compression `ΠgΠ` of a frequency symbol in the coordinates of a whitening. -/
noncomputable def l2MatF (Wh : C.Whitening) (n : ℕ) (g : E → ℝ) : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ :=
  l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => g p.1)

variable (Wh : C.Whitening)

lemma ortho_basis (n : ℕ) : L2Ortho (csMeas (volume : Measure E)) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) :=
  (C.l2Rep Wh 0 0 0).ortho n

lemma l2MatF_add (n : ℕ) {g h : E → ℝ} {B B' : ℝ} (hgm : Measurable g) (hg : ∀ ω, |g ω| ≤ B)
    (hhm : Measurable h) (hh : ∀ ω, |h ω| ≤ B') :
    l2MatF Wh n (fun ω => g ω + h ω) = l2MatF Wh n g + l2MatF Wh n h :=
  l2Mat_add (ortho_basis Wh n) (bddSymb_fst hgm hg) (bddSymb_fst hhm hh)

lemma l2MatF_const_mul (n : ℕ) (c : ℝ) (g : E → ℝ) :
    l2MatF Wh n (fun ω => c * g ω) = c • l2MatF Wh n g := by
  ext i l
  simp only [l2MatF, l2Mat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

lemma l2MatF_const (n : ℕ) (c : ℝ) : l2MatF Wh n (fun _ => c) = c • (1 : Matrix _ _ ℝ) := by
  ext i l
  simp only [l2MatF, l2Mat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  rw [integral_const_mul, (ortho_basis Wh n).orth i l]

lemma l2MatF_symm (n : ℕ) (g : E → ℝ) : (l2MatF Wh n g)ᵀ = l2MatF Wh n g := l2Mat_transpose _ _

/-- `‖ΠgΠ‖²_HS ≤ ∫ g² dμ_T` (`hs_le_integral_μT`). -/
lemma hsS_l2MatF_le (n : ℕ) {g : E → ℝ} {B : ℝ} (hgm : Measurable g) (hg : ∀ ω, |g ω| ≤ B) :
    hsS (l2MatF Wh n g) ≤ ∫ ω, g ω ^ 2 ∂C.μT n :=
  hs_le_integral_μT (Wh := Wh) n hgm hg

/-- `tr(ΠgΠ) = ∫ g dμ_T`. -/
lemma trace_l2MatF (n : ℕ) {g : E → ℝ} {B : ℝ} (hgm : Measurable g) (hg : ∀ ω, |g ω| ≤ B) :
    (l2MatF Wh n g).trace = ∫ ω, g ω ∂C.μT n :=
  trace_eq_integral_μT (Wh := Wh) n hgm hg


/-- **`lem:gdhs`, square-integrable symbols**: `‖ΠgΠ‖²_HS ≤ C₁B²` for `|g| ≤ B(1+|ω|)^{-d}`, uniformly over designs of
`Kₙ ≥ 1` distinct points in a bounded `D` (`gdhs_d_paper`, fourth clause). -/
theorem hsS_l2MatF_le_w (hd : 0 < d) {D : Set E} (hD : Bornology.IsBounded D) {CF M : ℝ} (hCF : 0 ≤ CF)
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω) (hratio : ∀ ω ζ, C.f0 ω ≤ CF * (1 + ‖ζ‖) ^ M * C.f0 (ω - ζ)) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (Wh : C.Whitening) (n : ℕ), (∀ j, C.x n j ∈ D) → Function.Injective (C.x n) →
      1 ≤ C.K n → ∀ (g : E → ℝ) (B : ℝ), Measurable g → 0 ≤ B →
      (∀ ω, |g ω| ≤ B * (1 + ‖ω‖) ^ (-(d : ℝ))) → hsS (l2MatF Wh n g) ≤ C₁ * B ^ 2 := by
  haveI : Nontrivial (Freq d) := by
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  obtain ⟨C₀, hC₀, hmain⟩ := Gdhs.gdhs_d_paper (d := d) hD CF M hCF
  set I : ℝ := ∫ ω : E, (1 + ‖ω‖) ^ (-(2 * (d : ℝ))) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun ω => by positivity
  refine ⟨C₀ * I, by positivity, fun Wh n hxD hx hn g B hgm hB hg => ?_⟩
  have hfin : (Module.finrank ℝ (Freq d) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  obtain ⟨-, -, -, h4⟩ := hmain C.f0 C.f0_pos heven C.f0_meas C.f0_int hratio (C.x n) hx hxD hn
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h := h4 (γ := (d : ℝ)) (B := B) g (by rw [hfin]; linarith) hg
  have hgB : ∀ ω, |g ω| ≤ B := fun ω => (hg ω).trans
    (mul_le_of_le_one_right hB (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω])
      (by linarith)))
  refine (hsS_l2MatF_le Wh n hgm hgB).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg (g ω))
    ((hgm.pow_const 2).aestronglyMeasurable)]
  refine (ENNReal.toReal_mono (by finiteness) h).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **`lem:gdhs`(d)**: `|tr ΠgΠ| = |∫g dμ_T| ≤ C₂B Kₙ^{1/2}` for `|g| ≤ B(1+|ω|)^{-d/2}`, uniformly over designs of
`Kₙ ≥ 1` distinct points in a bounded `D` (`gdhs_d_paper`, second clause). -/
theorem abs_trace_l2MatF_le (hd : 0 < d) {D : Set E} (hD : Bornology.IsBounded D) {CF M : ℝ} (hCF : 0 ≤ CF)
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω) (hratio : ∀ ω ζ, C.f0 ω ≤ CF * (1 + ‖ζ‖) ^ M * C.f0 (ω - ζ)) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (Wh : C.Whitening) (n : ℕ), (∀ j, C.x n j ∈ D) → Function.Injective (C.x n) →
      1 ≤ C.K n → ∀ (g : E → ℝ) (B : ℝ), Measurable g → 0 ≤ B →
      (∀ ω, |g ω| ≤ B * (1 + ‖ω‖) ^ (-((d : ℝ) / 2))) →
      |(l2MatF Wh n g).trace| ≤ C₂ * B * √(C.K n) := by
  have : NeZero d := ⟨hd.ne'⟩
  haveI : Nontrivial (Freq d) := by
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  obtain ⟨C₀, hC₀, hmain⟩ := Gdhs.gdhs_d_paper (d := d) hD CF M hCF
  set Mx : ENNReal := max (ENNReal.ofReal C₀) (volume (Metric.ball (0 : Freq d) 1))⁻¹ with hMx
  have hMx : Mx ≠ ⊤ := (max_lt ENNReal.ofReal_lt_top
    (ENNReal.inv_lt_top.2 (Metric.measure_ball_pos _ _ one_pos))).ne
  set c := Taper.ballRpowConst (Freq d) (-((d : ℝ) / 2))
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  refine ⟨Mx.toReal * c, by positivity, fun Wh n hxD hx hn g B hgm hB hg => ?_⟩
  have hfin : (Module.finrank ℝ (Freq d) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨-, h2, -, -⟩ := hmain C.f0 C.f0_pos heven C.f0_meas C.f0_int hratio (C.x n) hx hxD hn
  have hgg := h2 (γ := (d : ℝ) / 2) (B := B) g (by positivity) (by rw [hfin]; linarith) hB hg
  have hexp : ((C.K n : ℕ) : ℝ) ^ (1 - (d : ℝ) / 2 / (Module.finrank ℝ (Freq d) : ℝ)) = √(C.K n) := by
    rw [hfin, Real.sqrt_eq_rpow]
    congr 1
    field_simp; ring
  rw [hexp] at hgg
  have hgB : ∀ ω, |g ω| ≤ B := fun ω => (hg ω).trans
    (mul_le_of_le_one_right hB (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω])
      (by linarith)))
  rw [trace_l2MatF Wh n hgm hgB]
  have h1 := norm_integral_le_lintegral_norm (μ := C.μT n) g
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have hlin : ∫⁻ ω, ENNReal.ofReal ‖g ω‖ ∂C.μT n = ∫⁻ ω, ENNReal.ofReal |g ω| ∂(volume.withDensity
      fun ω => ENNReal.ofReal (gramDens volume (C.x n) C.f0 ω)) := by
    simp only [Real.norm_eq_abs]; rfl
  rw [hlin]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hMx ENNReal.ofReal_ne_top) hgg).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

end P1CovData


/-! ### Elementary exponential bounds -/

lemma exp_facts (y : ℝ) : y ≤ Real.exp y - 1 ∧ Real.exp y - 1 ≤ y * Real.exp y := by
  have a := Real.add_one_le_exp y
  have b := Real.add_one_le_exp (-y)
  have e : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos y
  refine ⟨by linarith, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left b hp.le]

lemma exp_sub_one_sub_le (y : ℝ) : |Real.exp y - 1 - y| ≤ y ^ 2 * Real.exp |y| := by
  obtain ⟨h1, h2⟩ := exp_facts y
  have hp := Real.exp_pos y
  rw [abs_of_nonneg (by linarith)]
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    have : y * (Real.exp y - 1) ≤ y * (y * Real.exp y) := mul_le_mul_of_nonneg_left h2 hy
    nlinarith
  · rw [abs_of_neg hy]
    have h3 : 1 ≤ Real.exp (-y) := Real.one_le_exp (by linarith)
    have h4 : 1 - Real.exp y ≤ -y := by linarith [Real.add_one_le_exp y]
    have : (-y) * (1 - Real.exp y) ≤ (-y) * (-y) := mul_le_mul_of_nonneg_left h4 (by linarith)
    nlinarith [sq_nonneg y]

lemma abs_exp_sub_one_le (y : ℝ) : |Real.exp y - 1| ≤ |y| * Real.exp |y| := by
  obtain ⟨h1, h2⟩ := exp_facts y
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonneg (show (0 : ℝ) ≤ Real.exp y - 1 by linarith)]; exact h2
  · rw [abs_of_neg hy, abs_of_nonpos (by linarith [(by have := Real.exp_lt_exp.2 hy; rwa [Real.exp_zero] at this)])]
    have h3 : 1 ≤ Real.exp (-y) := Real.one_le_exp (by linarith)
    nlinarith [Real.add_one_le_exp y]

lemma abs_exp_sub_one_ge (y : ℝ) : Real.exp (-|y|) * |y| ≤ |Real.exp y - 1| := by
  obtain ⟨h1, h2⟩ := exp_facts y
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonneg (show (0 : ℝ) ≤ Real.exp y - 1 by linarith)]
    have : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  · rw [abs_of_neg hy, abs_of_nonpos (by linarith [(by have := Real.exp_lt_exp.2 hy; rwa [Real.exp_zero] at this)]), neg_neg]
    nlinarith

/-! ### Taylor expansion of `log f` along a coordinate (`ass:L`(ii) and the mean value theorem) -/

namespace P1ScoreFamily

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma seg_mem (J : Fin q) {δ : ℝ} (hδ : P.θ0 + δ • (Pi.single J (1 : ℝ) : Fin q → ℝ) ∈ P.U) {t : ℝ}
    (ht : t ∈ uIcc 0 δ) : P.θ0 + t • (Pi.single J (1 : ℝ) : Fin q → ℝ) ∈ P.U := by
  rcases eq_or_ne δ 0 with h0 | h0
  · subst h0
    simp only [uIcc_self, mem_singleton_iff] at ht
    subst ht; simpa using P.θ0_mem
  · have hs : t / δ ∈ Icc (0 : ℝ) 1 := by
      rcases lt_or_gt_of_ne h0 with hn | hp
      · rw [uIcc_of_ge hn.le] at ht
        exact ⟨div_nonneg_of_nonpos ht.2 hn.le, (div_le_one_of_neg hn).2 ht.1⟩
      · rw [uIcc_of_le hp.le] at ht
        exact ⟨div_nonneg ht.1 hp.le, (div_le_one hp).2 ht.2⟩
    have := P.U_convex.add_smul_mem P.θ0_mem hδ hs
    rwa [smul_smul, div_mul_cancel₀ _ h0] at this

/-- **`ass:L`(ii) + mean value theorem, first order**: on the segment `θ₀ + [0,δ]e_J ⊆ U`,
`|ℓ(θ₀+δe_J) - ℓ(θ₀)| ≤ C_ℓ w_{γ_J}|δ|`. -/
theorem taylor1 (J : Fin q) {δ : ℝ} (hδ : P.θ0 + δ • (Pi.single J (1 : ℝ) : Fin q → ℝ) ∈ P.U) (ω : E) :
    |P.ℓ (P.θ0 + δ • (Pi.single J (1 : ℝ) : Fin q → ℝ)) P.η0 ω - P.ℓ P.θ0 P.η0 ω| ≤
      P.Cℓ * wN (P.γ J) ‖ω‖ * |δ| := by
  set e : Fin q → ℝ := Pi.single J 1
  have hd : ∀ t : ℝ, HasDerivAt (fun t => P.ℓ (P.θ0 + t • e) P.η0 ω) (P.Dℓ (P.θ0 + t • e) P.η0 ω e) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => P.θ0 + t • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add P.θ0
    exact (P.d1 _ P.η0 ω).comp_hasDerivAt t h1
  have h := (convex_uIcc (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => P.ℓ (P.θ0 + t • e) P.η0 ω) (C := P.Cℓ * wN (P.γ J) ‖ω‖)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact P.b1 _ (P.seg_mem J hδ ht) P.η0 P.η0_mem J ω)
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using h

/-- **`ass:L`(ii) + mean value theorem, second order**: `|ℓ(θ₀+δe_J) - ℓ(θ₀) - δs_J| ≤ C_ℓw_{γ_J}²δ²`. -/
theorem taylor2 (J : Fin q) {δ : ℝ} (hδ : P.θ0 + δ • (Pi.single J (1 : ℝ) : Fin q → ℝ) ∈ P.U) (ω : E) :
    |P.ℓ (P.θ0 + δ • (Pi.single J (1 : ℝ) : Fin q → ℝ)) P.η0 ω - P.ℓ P.θ0 P.η0 ω -
      δ * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1)| ≤ P.Cℓ * wN (P.γ J) ‖ω‖ ^ 2 * δ ^ 2 := by
  set e : Fin q → ℝ := Pi.single J 1
  set w := wN (P.γ J) ‖ω‖
  have hw : 0 ≤ w := by unfold w wN; positivity
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => P.θ0 + t • e) e t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const e).const_add P.θ0
  have hd : ∀ t : ℝ, HasDerivAt (fun t => P.ℓ (P.θ0 + t • e) P.η0 ω) (P.Dℓ (P.θ0 + t • e) P.η0 ω e) t :=
    fun t => (P.d1 _ P.η0 ω).comp_hasDerivAt t (h1 t)
  have hd2 : ∀ t : ℝ, HasDerivAt (fun t => P.Dℓ (P.θ0 + t • e) P.η0 ω e)
      (P.D2ℓ J (P.θ0 + t • e) P.η0 ω e) t :=
    fun t => (P.d2 J _ P.η0 ω).comp_hasDerivAt t (h1 t)
  -- `|φ'(t) - φ'(0)| ≤ C_ℓ w² |δ|` on the segment
  have hφ' : ∀ t ∈ uIcc 0 δ, |P.Dℓ (P.θ0 + t • e) P.η0 ω e - P.Dℓ P.θ0 P.η0 ω e| ≤ P.Cℓ * w ^ 2 * |δ| := by
    intro t ht
    have h := (convex_uIcc (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => P.Dℓ (P.θ0 + t • e) P.η0 ω e) (C := P.Cℓ * w ^ 2)
      (fun t _ => (hd2 t).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs, sq]
        exact P.b2 _ (P.seg_mem J hδ ht) P.η0 P.η0_mem J J ω)
      left_mem_uIcc ht
    simp only [zero_smul, add_zero, Real.norm_eq_abs, sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by have := P.Cℓ_nonneg; positivity))
    simpa using Set.abs_sub_left_of_mem_uIcc ht
  have h := (convex_uIcc (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => P.ℓ (P.θ0 + t • e) P.η0 ω - t * P.Dℓ P.θ0 P.η0 ω e) (C := P.Cℓ * w ^ 2 * |δ|)
    (fun t _ => ((hd t).sub ((hasDerivAt_id t).mul_const _)).hasDerivWithinAt)
    (fun t ht => by simpa [Real.norm_eq_abs] using hφ' t ht)
    left_mem_uIcc right_mem_uIcc
  simp only [zero_smul, add_zero, zero_mul, sub_zero, Real.norm_eq_abs] at h
  calc _ = |P.ℓ (P.θ0 + δ • e) P.η0 ω - δ * P.Dℓ P.θ0 P.η0 ω e - P.ℓ P.θ0 P.η0 ω| := by ring_nf
    _ ≤ P.Cℓ * w ^ 2 * |δ| * |δ| := h
    _ = P.Cℓ * w ^ 2 * δ ^ 2 := by rw [mul_assoc, ← sq, sq_abs]


lemma wN_half_eq {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) :
    wN ((d : ℝ) / 2) ‖ω‖ = (1 + ‖ω‖) ^ (-((d : ℝ) / 2)) := by
  simp [wN, abs_norm]

lemma rpow_half_sq {d : ℕ} (r : ℝ) (hr : 0 ≤ r) :
    ((1 + r) ^ (-((d : ℝ) / 2))) ^ 2 = (1 + r) ^ (-(d : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  congr 1; push_cast; ring

/-- **The symbol `g_θ/g_{θ₀} - 1` along a boundary coordinate** (`γ_J = d/2`): with `L = ℓ(θ₀+δe_J) - ℓ(θ₀)` and
`|δ| ≤ T`, `|L| ≤ C_ℓT`, `|e^L - 1| ≤ C_ℓe^{C_ℓT}|δ|(1+|ω|)^{-d/2}` and
`|e^L - 1 - δs_J| ≤ (C_ℓ²e^{C_ℓT} + C_ℓ)δ²(1+|ω|)^{-d}` (`lem:gdkl`, first display, with the second order). -/
theorem symb_bounds (J : Fin q) (hγ : P.γ J = (d : ℝ) / 2) {δ T : ℝ}
    (hδ : P.θ0 + δ • (Pi.single J (1 : ℝ) : Fin q → ℝ) ∈ P.U) (hδT : |δ| ≤ T) (ω : E) :
    |P.ℓ (P.θ0 + δ • (Pi.single J (1 : ℝ) : Fin q → ℝ)) P.η0 ω - P.ℓ P.θ0 P.η0 ω| ≤ P.Cℓ * T ∧
    |Real.exp (P.ℓ (P.θ0 + δ • (Pi.single J (1 : ℝ) : Fin q → ℝ)) P.η0 ω - P.ℓ P.θ0 P.η0 ω) - 1| ≤
      (P.Cℓ * Real.exp (P.Cℓ * T) * |δ|) * (1 + ‖ω‖) ^ (-((d : ℝ) / 2)) ∧
    |Real.exp (P.ℓ (P.θ0 + δ • (Pi.single J (1 : ℝ) : Fin q → ℝ)) P.η0 ω - P.ℓ P.θ0 P.η0 ω) - 1 -
      δ * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1)| ≤
      ((P.Cℓ ^ 2 * Real.exp (P.Cℓ * T) + P.Cℓ) * δ ^ 2) * (1 + ‖ω‖) ^ (-(d : ℝ)) := by
  set L := P.ℓ (P.θ0 + δ • (Pi.single J (1 : ℝ) : Fin q → ℝ)) P.η0 ω - P.ℓ P.θ0 P.η0 ω with hL
  set w := (1 + ‖ω‖) ^ (-((d : ℝ) / 2)) with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω])
    (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have hw2 : w ^ 2 = (1 + ‖ω‖) ^ (-(d : ℝ)) := rpow_half_sq _ (norm_nonneg ω)
  have hC := P.Cℓ_nonneg
  have hT : 0 ≤ T := (abs_nonneg δ).trans hδT
  have h1 : |L| ≤ P.Cℓ * w * |δ| := by
    have := P.taylor1 J hδ ω; rwa [hγ, wN_half_eq] at this
  have h2 : |L - δ * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1)| ≤ P.Cℓ * w ^ 2 * δ ^ 2 := by
    have := P.taylor2 J hδ ω; rwa [hγ, wN_half_eq] at this
  have hLT : |L| ≤ P.Cℓ * T := h1.trans (by
    calc P.Cℓ * w * |δ| ≤ P.Cℓ * 1 * T := by gcongr
      _ = P.Cℓ * T := by ring)
  have hexp : Real.exp |L| ≤ Real.exp (P.Cℓ * T) := Real.exp_le_exp.2 hLT
  refine ⟨hLT, ?_, ?_⟩
  · refine (abs_exp_sub_one_le L).trans ?_
    calc |L| * Real.exp |L| ≤ (P.Cℓ * w * |δ|) * Real.exp (P.Cℓ * T) :=
          mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  · have e : Real.exp L - 1 - δ * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) =
        (Real.exp L - 1 - L) + (L - δ * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h3 : |Real.exp L - 1 - L| ≤ P.Cℓ ^ 2 * Real.exp (P.Cℓ * T) * w ^ 2 * δ ^ 2 := by
      refine (exp_sub_one_sub_le L).trans ?_
      have hL2 : L ^ 2 ≤ (P.Cℓ * w * |δ|) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc L ^ 2 * Real.exp |L| ≤ (P.Cℓ * w * |δ|) ^ 2 * Real.exp (P.Cℓ * T) :=
            mul_le_mul hL2 hexp (Real.exp_pos _).le (by positivity)
        _ = _ := by rw [mul_pow, mul_pow, sq_abs]; ring
    rw [← hw2]
    nlinarith [h2, h3]

/-- `I_{bb} = ½‖Πs_bΠ‖²_HS` in the coordinates of any whitening of `Σₙ(0,η₀)`. -/
lemma Iθ_eq_hs (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n))
    (Δ : ℕ → Fin q → ℝ) (Wh : (P.cov K x Δ).Whitening) (n : ℕ) (b : Fin q) :
    P.Iθ K x hx n b b = (1 / 2) * hsS (P1CovData.l2MatF Wh n (P.sc b)) := by
  rw [P.Iθ_eq K x hx n b b]
  set W : Matrix (Fin (K n)) (Fin (K n)) ℝ := Wh.W n with hWdef
  set Wi : Matrix (Fin (K n)) (Fin (K n)) ℝ := W⁻¹ with hWi
  have hM : l2Mat (csMeas volume) (csBasis (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) (x n) Wi)
      (fun p => P.sc b p.1) =
      Wi * specCov volume (x n) (fun ω => P.sc b ω * Real.exp (P.ℓ P.θ0 P.η0 ω)) * Wiᵀ :=
    l2Mat_csBasis (fun ω => (Real.exp_pos _).le) (Real.measurable_exp.comp (P.meas _ _))
      (P.sc_meas b).aestronglyMeasurable (P.integrable_sc_mul b) (x n) Wi
  have he : W * Wᵀ = specCov volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) :=
    Wh.eq_f0 n
  have hGinv : (specCov volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)))⁻¹ = Wiᵀ * Wi := by
    rw [← he, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  rw [P1CovData.trace_whiten_sq _ _ _ _ hGinv hM (l2Mat_transpose _ _)]
  rfl

end P1ScoreFamily

/-! ### `lem:gdkl` on the concrete model: `τ` and one boundary coordinate -/

section Gdkl

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `2c M ≥ -(½Kc² + 2C_m²δ²)` for `|M| ≤ C_m|δ|√K`. -/
lemma cross_ge {K c M Cm δ : ℝ} (hK : 0 ≤ K) (hM : |M| ≤ Cm * |δ| * √K) :
    -((1 / 2) * K * c ^ 2 + 2 * Cm ^ 2 * δ ^ 2) ≤ 2 * c * M := by
  have hs := Real.sq_sqrt hK
  have h1 : |2 * c * M| ≤ 2 * |c| * (Cm * |δ| * √K) := by
    rw [abs_mul, abs_mul, abs_two]; gcongr
  have h2 : 2 * |c| * (Cm * |δ| * √K) ≤ (1 / 2) * K * c ^ 2 + 2 * Cm ^ 2 * δ ^ 2 := by
    nlinarith [sq_nonneg (√K * |c| - 2 * Cm * |δ|), sq_abs c, sq_abs δ]
  have := neg_abs_le (2 * c * M)
  linarith

namespace P1ScoreFamily

variable (P : P1ScoreFamily 2 N d)

set_option maxHeartbeats 2000000 in
/-- **`lem:gdkl` with `lem:kl-main`(a) on the concrete Part 1 model** (`τ` and one boundary coordinate, the paper's
`f_ϑ = e^τg_θ`): on designs of `Kₙ ≥ 1` distinct points in a bounded `D`, if `s_τ ≡ 1`, `γ_θ = d/2`,
`c log Kₙ ≤ I_{n,θθ} ≤ C log Kₙ` eventually (`gd-cor:universal`), `Kₙ ≥ 2` eventually, and on `Θ`:
`ℓ(ϑ) = (τ - τ₀) + ℓ(τ₀, θ)` (scale structure), `(τ₀,θ) ∈ U` (where `ass:L`(ii), i.e. `ass:score`(a), holds),
`|τ - τ₀|, |θ - θ₀| ≤ T`, then the genuine Gaussian divergence `KL(P_{ϑ,η₀} ‖ P₀)` satisfies
`KL ≥ c|u|² - C` for all `u ∈ Uₙ = Δₙ⁻¹(Θ - ϑ₀)`, eventually, with the model's `Δₙ = diag(Iₙ)^{-1/2}`.
Proof: `KL ≥ tr(E²)/(2(√b+1)²)` (`kl_both_bounds_of_l2`, eigenvalues of `I + E` in `[e^{-L},e^L]`);
`E = c_τI + e^{τ-τ₀}Πg_θΠ` with `tr(E²) = Kc_τ² + 2c_τe^{τ-τ₀}∫g_θdμ_T + e^{2(τ-τ₀)}tr{(Πg_θΠ)²}`;
`|∫g_θdμ_T| ≤ C|θ-θ₀|√K` (`lem:gdhs`(d)); `g_θ = (θ-θ₀)s_θ + R_θ`, `|R_θ| ≤ C(θ-θ₀)²(1+|ω|)^{-d}`
(`symb_bounds`), so `tr{(Πg_θΠ)²} ≥ (θ-θ₀)²I_{θθ} - C` (`hsS_add_ge`, `hsS_l2MatF_le_w`). -/
theorem klG_ge_boundary (hd : 0 < d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n))
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK1 : ∀ n, 1 ≤ K n)
    (hu : ∀ ω, P.sc 0 ω = 1) (hγ1 : P.γ 1 = (d : ℝ) / 2)
    {clo : ℝ} (hclo : 0 < clo) (hlo : ∀ᶠ n in atTop, clo * Real.log (K n) ≤ P.Iθ K x hx n 1 1)
    {Cup : ℝ} (hup : ∀ᶠ n in atTop, P.Iθ K x hx n 1 1 ≤ Cup * Real.log (K n))
    (hK2 : ∀ᶠ n in atTop, 2 ≤ K n)
    {Θ : Set (Fin 2 → ℝ)} {T : ℝ} (hT0 : 0 ≤ T)
    (hΘU : ∀ ϑ ∈ Θ, P.θ0 + (ϑ 1 - P.θ0 1) • (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) ∈ P.U)
    (hscale : ∀ ϑ ∈ Θ, ∀ ω, P.ℓ ϑ P.η0 ω =
      (ϑ 0 - P.θ0 0) + P.ℓ (P.θ0 + (ϑ 1 - P.θ0 1) • (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ)) P.η0 ω)
    (hT : ∀ ϑ ∈ Θ, |ϑ 0 - P.θ0 0| ≤ T ∧ |ϑ 1 - P.θ0 1| ≤ T) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.locSet (P.Δn K x hx) Θ n,
      c * ‖u‖ ^ 2 - C ≤ P.klG K x hx n u := by
  set Δ := P.Δn K x hx with hΔ
  set Pc := P.cov K x Δ with hPc
  set Wh := Pc.sqrtWhitening hx with hWh
  have hCℓ := P.Cℓ_nonneg
  have heven : ∀ ω, Pc.f0 (-ω) = Pc.f0 ω := fun ω => by
    show Real.exp _ = Real.exp _; rw [P.even]
  have hratio : ∀ ω ζ, Pc.f0 ω ≤ P.C0 / P.c0 * (1 + ‖ζ‖) ^ P.s * Pc.f0 (ω - ζ) := P.f0_ratio
  have hCF : 0 ≤ P.C0 / P.c0 := div_nonneg P.C0_pos.le P.c0_pos.le
  obtain ⟨C₁, hC₁, hHS⟩ := P1CovData.hsS_l2MatF_le_w (C := Pc) hd hD hCF heven hratio
  obtain ⟨C₂, hC₂, hTR⟩ := P1CovData.abs_trace_l2MatF_le (C := Pc) hd hD hCF heven hratio
  -- constants
  set Lm : ℝ := T + P.Cℓ * T with hLm
  set bK : ℝ := Real.exp Lm with hbK
  set KLc : ℝ := 1 / (2 * (√bK + 1) ^ 2) with hKLc
  have hKLc0 : 0 < KLc := by positivity
  set BR : ℝ := P.Cℓ ^ 2 * Real.exp (P.Cℓ * T) + P.Cℓ with hBR
  set BG : ℝ := P.Cℓ * Real.exp (P.Cℓ * T) with hBG
  set Cm : ℝ := Real.exp T * C₂ * BG with hCm
  set a : ℝ := Real.exp (-(2 * T)) * clo with ha
  have ha0 : 0 < a := by positivity
  set Cc : ℝ := Real.exp (2 * T) * (C₁ * BR ^ 2 * T ^ 4) + 2 * Cm ^ 2 * T ^ 2 with hCc
  set Cu : ℝ := max Cup 1 with hCu
  have hCu1 : 1 ≤ Cu := le_max_right _ _
  set mm : ℝ := min (Real.exp (-(2 * T))) (a / Cu) with hmm
  have hmm0 : 0 < mm := lt_min (Real.exp_pos _) (div_pos ha0 (by linarith))
  refine ⟨KLc * mm, KLc * Cc, mul_pos hKLc0 hmm0, ?_⟩
  filter_upwards [hlo, hup, hK2] with n hlon hupn hK2n
  intro u hu'
  set ϑ := p3Loc P.θ0 (Δ n) u with hϑdef
  have hϑ : ϑ ∈ Θ := hu'
  set t := ϑ 0 - P.θ0 0 with ht
  set δ := ϑ 1 - P.θ0 1 with hδ
  obtain ⟨htT, hδT⟩ := hT ϑ hϑ
  set e1 : Fin 2 → ℝ := Pi.single 1 1 with he1
  have hϑ1 : P.θ0 + δ • e1 ∈ P.U := hΘU ϑ hϑ
  have hsb := fun ω => P.symb_bounds 1 hγ1 hϑ1 hδT ω
  -- the symbols
  set L : E → ℝ := fun ω => P.ℓ (P.θ0 + δ • e1) P.η0 ω - P.ℓ P.θ0 P.η0 ω with hLdef
  set G : E → ℝ := fun ω => Real.exp (L ω) - 1 with hGdef
  set Rf : E → ℝ := fun ω => G ω - δ * P.sc 1 ω with hRdef
  set rf : E → ℝ := fun ω => Real.exp (P.ℓ ϑ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1 with hrdef
  have hLm' : Measurable L := (P.meas _ _).sub (P.meas _ _)
  have hGm : Measurable G := (Real.measurable_exp.comp hLm').sub_const 1
  have hsm : Measurable (P.sc 1) := P.sc_meas 1
  have hRm : Measurable Rf := hGm.sub (hsm.const_mul δ)
  have hpow1 : ∀ (ω : E) (γ : ℝ), 0 ≤ γ → (1 + ‖ω‖) ^ (-γ) ≤ 1 := fun ω γ hγ =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have hd2 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hd1 : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hGb : ∀ ω, |G ω| ≤ (BG * |δ|) * (1 + ‖ω‖) ^ (-((d : ℝ) / 2)) := fun ω => by
    have := (hsb ω).2.1; simpa only [hBG] using this
  have hRb : ∀ ω, |Rf ω| ≤ (BR * δ ^ 2) * (1 + ‖ω‖) ^ (-(d : ℝ)) := fun ω => (hsb ω).2.2
  have hGB : ∀ ω, |G ω| ≤ BG * |δ| := fun ω =>
    (hGb ω).trans (mul_le_of_le_one_right (by positivity) (hpow1 ω _ hd2))
  have hRB : ∀ ω, |Rf ω| ≤ BR * δ ^ 2 := fun ω =>
    (hRb ω).trans (mul_le_of_le_one_right (by positivity) (hpow1 ω _ hd1))
  have hsB : ∀ ω, |P.sc 1 ω| ≤ P.Cℓ := fun ω =>
    (P.sc_abs_le 1 ω).trans (mul_le_of_le_one_right hCℓ (wN_le_one (P.γ_nonneg 1) _))
  -- `r = c_τ + e^t g`
  have hr_eq : ∀ ω, rf ω = (Real.exp t - 1) + Real.exp t * G ω := fun ω => by
    have h1 : P.ℓ ϑ P.η0 ω = t + P.ℓ (P.θ0 + δ • e1) P.η0 ω := hscale ϑ hϑ ω
    show Real.exp (P.ℓ ϑ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1 = (Real.exp t - 1) +
      Real.exp t * (Real.exp (P.ℓ (P.θ0 + δ • e1) P.η0 ω - P.ℓ P.θ0 P.η0 ω) - 1)
    rw [h1, Real.exp_add, Real.exp_sub (P.ℓ (P.θ0 + δ • e1) P.η0 ω)]
    ring
  have hMr : P1CovData.l2MatF Wh n rf = (Real.exp t - 1) • (1 : Matrix _ _ ℝ) +
      Real.exp t • P1CovData.l2MatF Wh n G := by
    have e1' : P1CovData.l2MatF Wh n rf =
        P1CovData.l2MatF Wh n (fun ω => (Real.exp t - 1) + Real.exp t * G ω) := by
      congr 1; funext ω; exact hr_eq ω
    rw [e1', P1CovData.l2MatF_add Wh n (g := fun _ => Real.exp t - 1) (h := fun ω => Real.exp t * G ω)
      measurable_const (B := |Real.exp t - 1|) (fun _ => le_rfl) (hGm.const_mul _)
      (B' := Real.exp t * (BG * |δ|)) (fun ω => by
        rw [abs_mul, abs_of_pos (Real.exp_pos t)]
        exact mul_le_mul_of_nonneg_left (hGB ω) (Real.exp_pos t).le),
      P1CovData.l2MatF_const, P1CovData.l2MatF_const_mul]
  have hMG : P1CovData.l2MatF Wh n G = δ • P1CovData.l2MatF Wh n (P.sc 1) + P1CovData.l2MatF Wh n Rf := by
    have e1' : P1CovData.l2MatF Wh n G =
        P1CovData.l2MatF Wh n (fun ω => δ * P.sc 1 ω + Rf ω) := by
      congr 1; funext ω; simp only [hRdef]; ring
    rw [e1', P1CovData.l2MatF_add Wh n (g := fun ω => δ * P.sc 1 ω) (h := Rf) (hsm.const_mul δ)
      (B := |δ| * P.Cℓ) (fun ω => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsB ω) (abs_nonneg δ)) hRm hRB,
      P1CovData.l2MatF_const_mul]
  -- Hilbert–Schmidt bounds
  have hK1n := hK1 n
  have hKr1 : (1 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hK1n
  have hKr0 : (0 : ℝ) ≤ (K n : ℝ) := by linarith
  have hLg0 : 0 ≤ Real.log (K n) := Real.log_nonneg hKr1
  have hLgp : 0 < Real.log (K n) := Real.log_pos (by exact_mod_cast hK2n)
  set S11 := P.Iθ K x hx n 1 1 with hS11
  have hSs : hsS (P1CovData.l2MatF Wh n (P.sc 1)) = 2 * S11 := by
    have h := P.Iθ_eq_hs K x hx Δ Wh n 1
    rw [← hS11] at h
    linarith
  have hHR : hsS (P1CovData.l2MatF Wh n Rf) ≤ C₁ * (BR * δ ^ 2) ^ 2 :=
    hHS Wh n (hxD n) (hx n) hK1n Rf (BR * δ ^ 2) hRm (by positivity) hRb
  have hTRn : |(P1CovData.l2MatF Wh n G).trace| ≤ C₂ * (BG * |δ|) * √(K n : ℝ) :=
    hTR Wh n (hxD n) (hx n) hK1n G (BG * |δ|) hGm (by positivity) hGb
  have hGlow : δ ^ 2 * S11 - C₁ * (BR * δ ^ 2) ^ 2 ≤ hsS (P1CovData.l2MatF Wh n G) := by
    have h := hsS_add_ge (δ • P1CovData.l2MatF Wh n (P.sc 1)) (P1CovData.l2MatF Wh n Rf)
    rw [← hMG, hsS_smul, hSs] at h
    linarith
  have hKeq : ((Pc.K n : ℕ) : ℝ) = (K n : ℝ) := rfl
  have hX : hsS (P1CovData.l2MatF Wh n rf) = (Real.exp t - 1) ^ 2 * (K n : ℝ) +
      2 * (Real.exp t - 1) * (Real.exp t * (P1CovData.l2MatF Wh n G).trace) +
      Real.exp t ^ 2 * hsS (P1CovData.l2MatF Wh n G) := by
    rw [hMr, hsS_const_add, Matrix.trace_smul, hsS_smul, smul_eq_mul, hKeq]
  -- scalar bounds
  have hδ2 : δ ^ 2 ≤ T ^ 2 := by
    have := abs_le.1 hδT; nlinarith
  have hδ4 : (BR * δ ^ 2) ^ 2 ≤ BR ^ 2 * T ^ 4 := by
    have h0 : 0 ≤ δ ^ 2 := sq_nonneg _
    have : (δ ^ 2) ^ 2 ≤ (T ^ 2) ^ 2 := pow_le_pow_left₀ h0 hδ2 2
    calc (BR * δ ^ 2) ^ 2 = BR ^ 2 * (δ ^ 2) ^ 2 := by ring
      _ ≤ BR ^ 2 * (T ^ 2) ^ 2 := by gcongr
      _ = BR ^ 2 * T ^ 4 := by ring
  have htT' := abs_le.1 htT
  have hE2lo : Real.exp (-(2 * T)) ≤ Real.exp t ^ 2 := by
    rw [sq, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hE2hi : Real.exp t ^ 2 ≤ Real.exp (2 * T) := by
    rw [sq, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hEhi : Real.exp t ≤ Real.exp T := Real.exp_le_exp.2 (by linarith)
  -- third term
  have hA0 : 0 ≤ clo * δ ^ 2 * Real.log (K n) := by positivity
  have hA : clo * δ ^ 2 * Real.log (K n) ≤ δ ^ 2 * S11 := by
    have h := mul_le_mul_of_nonneg_left hlon (sq_nonneg δ)
    calc clo * δ ^ 2 * Real.log (K n) = δ ^ 2 * (clo * Real.log (K n)) := by ring
      _ ≤ δ ^ 2 * S11 := h
  have hB0 : 0 ≤ C₁ * (BR * δ ^ 2) ^ 2 := by positivity
  have hT3 : Real.exp (-(2 * T)) * (clo * δ ^ 2 * Real.log (K n)) - Real.exp (2 * T) * (C₁ * BR ^ 2 * T ^ 4) ≤
      Real.exp t ^ 2 * hsS (P1CovData.l2MatF Wh n G) := by
    have h1 : Real.exp t ^ 2 * (δ ^ 2 * S11 - C₁ * (BR * δ ^ 2) ^ 2) ≤
        Real.exp t ^ 2 * hsS (P1CovData.l2MatF Wh n G) :=
      mul_le_mul_of_nonneg_left hGlow (sq_nonneg _)
    have h2 : Real.exp (-(2 * T)) * (clo * δ ^ 2 * Real.log (K n)) ≤ Real.exp t ^ 2 * (δ ^ 2 * S11) :=
      mul_le_mul hE2lo hA hA0 (sq_nonneg _)
    have h3 : Real.exp t ^ 2 * (C₁ * (BR * δ ^ 2) ^ 2) ≤ Real.exp (2 * T) * (C₁ * BR ^ 2 * T ^ 4) :=
      mul_le_mul hE2hi (by have := mul_le_mul_of_nonneg_left hδ4 hC₁; linarith) hB0 (Real.exp_pos _).le
    nlinarith
  -- second term
  have hT2 : -((1 / 2) * (K n : ℝ) * (Real.exp t - 1) ^ 2 + 2 * Cm ^ 2 * δ ^ 2) ≤
      2 * (Real.exp t - 1) * (Real.exp t * (P1CovData.l2MatF Wh n G).trace) := by
    refine cross_ge hKr0 ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos t)]
    calc Real.exp t * |(P1CovData.l2MatF Wh n G).trace| ≤ Real.exp T * (C₂ * (BG * |δ|) * √(K n : ℝ)) :=
          mul_le_mul hEhi hTRn (abs_nonneg _) (Real.exp_pos _).le
      _ = Cm * |δ| * √(K n : ℝ) := by simp only [hCm]; ring
  -- first term
  have hc2 : Real.exp (-(2 * T)) * t ^ 2 ≤ (Real.exp t - 1) ^ 2 := by
    have h := abs_exp_sub_one_ge t
    have h' : Real.exp (-T) * |t| ≤ |Real.exp t - 1| :=
      le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (abs_nonneg t)) h
    have := pow_le_pow_left₀ (by positivity) h' 2
    rw [mul_pow, sq_abs, sq_abs, ← Real.exp_natCast_mul] at this
    convert this using 2; push_cast; ring_nf
  -- the norm of `u`
  have hI00 : P.Iθ K x hx n 0 0 = K n / 2 := P.Iθ_self_of_unit K x hx n hu
  have hS11p : 0 < S11 := lt_of_lt_of_le (mul_pos hclo hLgp) hlon
  have hcoord : ∀ a : Fin 2, 0 < P.Iθ K x hx n a a →
      u a ^ 2 = (ϑ a - P.θ0 a) ^ 2 * P.Iθ K x hx n a a := by
    intro a ha
    have hϑa : ϑ a - P.θ0 a = 1 / √(P.Iθ K x hx n a a) * u a := by
      simp only [hϑdef, p3Loc, Pi.add_apply, hΔ, Δn]; ring
    have hsq := Real.sq_sqrt ha.le
    have hsp := Real.sqrt_pos.2 ha
    rw [hϑa, mul_pow, div_pow, one_pow, hsq]
    field_simp
  have hu0 : u 0 ^ 2 = t ^ 2 * (K n / 2) := by
    rw [hcoord 0 (by rw [hI00]; positivity), hI00]
  have hu1 : u 1 ^ 2 = δ ^ 2 * S11 := hcoord 1 hS11p
  have hnorm : ‖u‖ ^ 2 ≤ u 0 ^ 2 + u 1 ^ 2 := by
    have hle : ‖u‖ ≤ √(u 0 ^ 2 + u 1 ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => ?_
      rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      fin_cases a
      · simp; nlinarith [sq_nonneg (u 1)]
      · simp; nlinarith [sq_nonneg (u 0)]
    have := pow_le_pow_left₀ (norm_nonneg u) hle 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hS11up : S11 ≤ Cu * Real.log (K n) :=
    hupn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hLg0)
  -- assembly: `tr(E²) ≥ mm|u|² - Cc`
  have hXlow : mm * ‖u‖ ^ 2 - Cc ≤ hsS (P1CovData.l2MatF Wh n rf) := by
    have hm1 : mm * (t ^ 2 * (K n / 2)) ≤ (1 / 2) * (K n : ℝ) * (Real.exp t - 1) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (min_le_left (Real.exp (-(2 * T))) (a / Cu))
        (show 0 ≤ t ^ 2 * (K n / 2) by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (K n : ℝ) / 2 by positivity)]
    have hm2 : mm * (δ ^ 2 * S11) ≤ a * δ ^ 2 * Real.log (K n) := by
      have h1 : mm * (δ ^ 2 * S11) ≤ a / Cu * (δ ^ 2 * (Cu * Real.log (K n))) :=
        mul_le_mul (min_le_right _ _) (mul_le_mul_of_nonneg_left hS11up (sq_nonneg δ))
          (by positivity) (by positivity)
      have h2 : a / Cu * (δ ^ 2 * (Cu * Real.log (K n))) = a * δ ^ 2 * Real.log (K n) := by
        field_simp
      linarith
    have hnu : mm * ‖u‖ ^ 2 ≤ mm * (t ^ 2 * (K n / 2)) + mm * (δ ^ 2 * S11) := by
      rw [← mul_add, ← hu0, ← hu1]; exact mul_le_mul_of_nonneg_left hnorm hmm0.le
    have hCm2 : 2 * Cm ^ 2 * δ ^ 2 ≤ 2 * Cm ^ 2 * T ^ 2 := by gcongr
    have ha' : a * δ ^ 2 * Real.log (K n) = Real.exp (-(2 * T)) * (clo * δ ^ 2 * Real.log (K n)) := by
      simp only [ha]; ring
    rw [hX]
    simp only [hCc]
    linarith
  -- the divergence
  have hpos : ∀ n u η ω, 0 < Pc.F n u η ω := fun _ _ _ _ => Real.exp_pos _
  have hrng : ∀ ω, Real.exp (-Lm) ≤ 1 + rf ω ∧ 1 + rf ω ≤ bK := by
    intro ω
    have e : 1 + rf ω = Real.exp (t + L ω) := by
      rw [hr_eq ω]; simp only [hGdef]; rw [Real.exp_add]; ring
    have hb : |t + L ω| ≤ Lm := (abs_add_le _ _).trans (add_le_add htT (hsb ω).1)
    rw [e]
    exact ⟨Real.exp_le_exp.2 (by linarith [(abs_le.1 hb).1]),
      Real.exp_le_exp.2 (by linarith [(abs_le.1 hb).2])⟩
  have hrm : Measurable rf :=
    ((Real.measurable_exp.comp (P.meas _ _)).div (Real.measurable_exp.comp (P.meas _ _))).sub_const 1
  have hrB : ∀ ω, |rf ω| ≤ bK + 1 := fun ω => by
    obtain ⟨h1, h2⟩ := hrng ω
    have : 0 < Real.exp (-Lm) := Real.exp_pos _
    rw [abs_le]; constructor <;> linarith
  have heig := fun i => eigen_l2Mat_of_range (P1CovData.ortho_basis Wh n) (P1CovData.bddSymb_fst hrm hrB)
    (c := Real.exp (-Lm)) (C := bK) (Eventually.of_forall fun p => hrng p.1) i
  obtain ⟨-, h1, -⟩ := kl_both_bounds_of_l2 (Pc.toCovData hx hpos (P.DrE Δ))
    (R := Pc.l2Rep Wh (P.DrE Δ) (P.D2rE Δ) 0) (Pc.l2Rep_whitens (Wh := Wh) (P.DrE Δ) (P.D2rE Δ) 0) rfl n u
    (Real.exp_pos _) heig
  have hTX : ((Pc.l2Rep Wh (P.DrE Δ) (P.D2rE Δ) 0).Eη n u Pc.η0 *
      (Pc.l2Rep Wh (P.DrE Δ) (P.D2rE Δ) 0).Eη n u Pc.η0).trace = hsS (P1CovData.l2MatF Wh n rf) :=
    hsS_eq_trace (l2Mat_transpose _ _)
  have hKL : hsS (P1CovData.l2MatF Wh n rf) / (2 * (√bK + 1) ^ 2) ≤ P.klG K x hx n u := by
    rw [← hTX]
    exact h1
  have e : hsS (P1CovData.l2MatF Wh n rf) / (2 * (√bK + 1) ^ 2) = KLc * hsS (P1CovData.l2MatF Wh n rf) := by
    simp only [hKLc]; ring
  rw [e] at hKL
  have := mul_le_mul_of_nonneg_left hXlow hKLc0.le
  nlinarith

/-- **`ass:ident` for `cor:verify`(a)** (`τ` and one boundary coordinate) on the Part 1 model of the family, with the
genuine Gaussian divergence `kl₁ = KL(P_{ϑ,η₀} ‖ P₀)`: from `I_{n,θθ}/log Kₙ → κ > 0` (`gd-cor:universal`,
`Iθ_boundary_limit`), `Kₙ → ∞`, the scale structure on `Θ` and `klG_ge_boundary`; `H ⊆ H'` compact convex with
`η₀ ∈ H` and nonempty intrinsic interior. -/
theorem identAss_boundary (hd : 0 < d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n))
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK1 : ∀ n, 1 ≤ K n)
    (hKt : Tendsto (fun n => (K n : ℝ)) atTop atTop)
    (hu : ∀ ω, P.sc 0 ω = 1) (hγ1 : P.γ 1 = (d : ℝ) / 2) {κ : ℝ} (hκ : 0 < κ)
    (hlim : Tendsto (fun n => P.Iθ K x hx n 1 1 / Real.log (K n)) atTop (𝓝 κ))
    {Θ : Set (Fin 2 → ℝ)} {T : ℝ} (hT0 : 0 ≤ T)
    (hΘU : ∀ ϑ ∈ Θ, P.θ0 + (ϑ 1 - P.θ0 1) • (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) ∈ P.U)
    (hscale : ∀ ϑ ∈ Θ, ∀ ω, P.ℓ ϑ P.η0 ω =
      (ϑ 0 - P.θ0 0) + P.ℓ (P.θ0 + (ϑ 1 - P.θ0 1) • (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ)) P.η0 ω)
    (hT : ∀ ϑ ∈ Θ, |ϑ 0 - P.θ0 0| ≤ T ∧ |ϑ 1 - P.θ0 1| ≤ T)
    (Dset : Set E) (O : GaussianLean.Skeleton.LK.Opq (fun n => EuclideanSpace ℝ (Fin (K n))) 2 N)
    (trE2 kl₂ : ℕ → (Fin 2 → ℝ) → ℝ) {H : Set N} (hH : H ⊆ P.H') (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) :
    GaussianLean.Skeleton.LK.IdentAss (P.model K x hx Θ Dset O trE2 (P.klG K x hx) kl₂) H := by
  have hK2 : ∀ᶠ n in atTop, 2 ≤ K n := by
    filter_upwards [hKt.eventually_ge_atTop 2] with n hn
    exact_mod_cast hn
  have hLp : ∀ᶠ n in atTop, 0 < Real.log (K n) := by
    filter_upwards [hK2] with n hn
    exact Real.log_pos (by exact_mod_cast hn)
  have hlo : ∀ᶠ n in atTop, κ / 2 * Real.log (K n) ≤ P.Iθ K x hx n 1 1 := by
    filter_upwards [hLp, hlim.eventually (eventually_ge_nhds (by linarith : κ / 2 < κ))] with n h1 h2
    rwa [le_div_iff₀ h1] at h2
  have hup : ∀ᶠ n in atTop, P.Iθ K x hx n 1 1 ≤ 2 * κ * Real.log (K n) := by
    filter_upwards [hLp, hlim.eventually (eventually_le_nhds (by linarith : κ < 2 * κ))] with n h1 h2
    rwa [div_le_iff₀ h1] at h2
  obtain ⟨c, C, hc, hev⟩ := P.klG_ge_boundary hd K x hx hD hxD hK1 hu hγ1 (by linarith) hlo hup hK2 hT0 hΘU
    hscale hT
  exact ⟨hH, hHc, hHv, hη₀, hint, c, C, hc, hev⟩

end P1ScoreFamily

end Gdkl

end MLEJets.Bridge

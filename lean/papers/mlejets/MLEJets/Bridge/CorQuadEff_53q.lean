import Mathlib
import MLEJets.Bridge.CorQuadPaper_53k
import MLEJets.Bridge.InfoUnif_53q
import MLEJets.GridTaper.TaperEff
import MLEJets.GridTaper.PcLowerConstruction

/-!
# `cor:quad`: the paper's `V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}` and the uniform (b) bounds

Paper: `supp/part1.tex` l.867 (`cor:quad`): `V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}`, `κ_χ = L^d∫χ⁴/(∫χ²)² = L^d/{|D|eff(χ)}`,
`eff(χ) = (∫χ²)²/(|D|∫χ⁴)` (main text l.96, `supp/part3.tex` l.110; the library's `TaperEff.effTap`).

D1:
* `volReal_closure_53q`: `|D̄| = |D|` when `|∂D| = 0`.
* `integral_sq_pos_53q`, `integral_four_pos_53q`, `effTap_pos_53q`.
* **`kappaChi_eq_effTap_53q`**: `κ_χ = L^d/(|D̄| eff(χ))` with `eff(χ) = TaperEff.effTap volume χ D`.
* `gcContBd_J0_53q`: `G = 1` for `J = 0`; `ginv_J1_53q`, `ginv_J0_53q`: `(G⁻¹)_{jj} = 1` in setting (a);
  `ginv_diag_pos_53q`: `(G⁻¹)_{jj} > 0` for every jet (`gcContBd_posDef_53b`).
* **`V_paper_eq_53q`**: `κ_χ(G⁻¹)_{jj}/D = L^d/(|D̄| eff(χ))·(G⁻¹)_{jj}/D`, the form used by the 53b–53k clauses.

D4 (`∃ C` before `∀ design`; the constants depend only on `P`, `d`, `D`, the band and the variances):
* **`b_upper_designI_unif_53q`**: `∃ C, ∀ᶠ n, ∀ design of n distinct points of D, (I_n)_{bb}V_j ≤ C(n/N^d)^{1-2γ_j/d}`.
* **`b_upper_strat_unif_53q`**: the same for every realisation of the stratified design.

M4: `bdConst_eq_53q` (`e_j = ‖ẽ_j‖²` for a boundary coordinate of any jet), `V_clause_boundary_53q`.

M8: `quadMuHat_designI_eq_53q`, `quadMuHat_strat_eq_53q` (the estimator is the quadrature sum).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics Set
open scoped Topology NNReal

namespace MLEJets.CorQuadR53q

open GaussianLean GaussianLean.Skeleton.LK MLEJets.Bridge MLEJets.StratInfoR53i AsymptoticStats.RandomDesign
open GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e
open MLEJets.QuadCoupR53e MLEJets.QuadMLR53i

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `|D̄| = |D|` when the boundary is null. -/
lemma volReal_closure_53q {D : Set E} (hfr : volume (frontier D) = 0) :
    (volume (closure D)).toReal = volume.real D := by
  have h1 : volume (closure D) ≤ volume D := by
    calc volume (closure D) = volume (D ∪ frontier D) := by rw [closure_eq_self_union_frontier]
      _ ≤ volume D + volume (frontier D) := measure_union_le _ _
      _ = volume D := by rw [hfr, add_zero]
  have h2 : volume D ≤ volume (closure D) := measure_mono subset_closure
  rw [Measure.real, le_antisymm h1 h2]

lemma integral_sq_pos_53q {χ : E → ℝ} (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) : 0 < ∫ x, χ x ^ 2 :=
  MLEJets.PcLower.integral_taper_pow_pos hχ hχ0 (p := 2) (by norm_num) (by decide)

lemma integral_four_pos_53q {χ : E → ℝ} (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) : 0 < ∫ x, χ x ^ 4 :=
  MLEJets.PcLower.integral_taper_pow_pos hχ hχ0 (p := 4) (by norm_num) (by decide)

/-- `eff(χ) > 0`. -/
lemma effTap_pos_53q {χ : E → ℝ} (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {D : Set E}
    (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal) :
    0 < MLEJets.TaperEff.effTap volume χ D := by
  rw [volReal_closure_53q hfr] at hvol
  unfold MLEJets.TaperEff.effTap
  exact div_pos (pow_pos (integral_sq_pos_53q hχ hχ0) 2) (mul_pos hvol (integral_four_pos_53q hχ hχ0))

/-- **`κ_χ = L^d/(|D̄| eff(χ))`**, `eff(χ) = (∫χ²)²/(|D|∫χ⁴)` the paper's taper efficiency (`TaperEff.effTap`),
`|D̄| = |D|` (`|∂D| = 0`). -/
theorem kappaChi_eq_effTap_53q {χ : E → ℝ} (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) (L : ℝ) {D : Set E}
    (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal) :
    kappaChi_53b L χ = L ^ (d : ℝ) / ((volume (closure D)).toReal * MLEJets.TaperEff.effTap volume χ D) := by
  have h2 := integral_sq_pos_53q hχ hχ0
  have h4 := integral_four_pos_53q hχ hχ0
  rw [volReal_closure_53q hfr] at hvol ⊢
  unfold kappaChi_53b MLEJets.TaperEff.effTap
  rw [rpow_natCast]
  field_simp

/-- `G = 1` for the jet `τ` alone (`J = 0`). -/
lemma gcContBd_J0_53q {b e : Fin 1 → E → ℝ} {β γR : ℝ} {γ : Fin 1 → ℝ}
    (HV : ContBasisValue_52s b e β γ γR) (he_even : ∀ j y, e j (-y) = e j y) (hd : 0 < d)
    (hne : ∀ j, ∃ y ∈ sphere (0 : E) 1, e j y ≠ 0) : GcContBd_52y e γ = 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : γ 0 = 0 := HV.gamma_zero
  have h00 : γ 0 ≠ d / 2 := by rw [h0]; linarith
  have hI := integral_profC_sq_pos_52s HV he_even hd 0 (by rw [h0]; linarith) (hne 0)
  ext i j
  fin_cases i; fin_cases j
  simp only [Fin.zero_eta, Fin.isValue, GcContBd_52y, h00, or_self, ↓reduceIte, Matrix.one_apply_eq]
  rw [GcCont_52s, sqrt_mul_self hI.le, div_self hI.ne']

/-- `(G⁻¹)_{jj} = 1` in setting (a) with one boundary coefficient (`J = 1`, `γ₁ = d/2`). -/
lemma ginv_J1_53q {b e : Fin 2 → E → ℝ} {β γR : ℝ} {γ : Fin 2 → ℝ}
    (HC : Microergodic.AssC b e β γ γR) (hd : 0 < d) (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0)
    (hγ1 : γ 1 = d / 2) (hγR : (d : ℝ) / 2 < γR) (j : Fin 2) : ((GcContBd_52y e γ)⁻¹) j j = 1 := by
  have hβ : 0 ≤ β := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hmono : StrictMono γ := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, hγ0, hγ1]
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hR : ∀ j, γ j < γR := fun j => by
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, hγ0]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
    · simp only [Fin.mk_one, Fin.isValue, hγ1]; exact hγR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR
  rw [gcContBd_J1_boundary_53b HV HC.e_even hd hγ1 HC.e_ne, inv_one, Matrix.one_apply_eq]

/-- `(G⁻¹)_{00} = 1` for the jet `τ` alone (`J = 0`). -/
lemma ginv_J0_53q {b e : Fin 1 → E → ℝ} {β γR : ℝ} {γ : Fin 1 → ℝ}
    (HC : Microergodic.AssC b e β γ γR) (hd : 0 < d) (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0)
    (hγR : (d : ℝ) / 2 < γR) (j : Fin 1) : ((GcContBd_52y e γ)⁻¹) j j = 1 := by
  have hβ : 0 ≤ β := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hmono : StrictMono γ := fun i j hij => absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  have hR : ∀ j, γ j < γR := fun j => by
    rw [Subsingleton.elim j 0, hγ0]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR
  rw [gcContBd_J0_53q HV HC.e_even hd HC.e_ne, inv_one, Matrix.one_apply_eq]

/-- `(G⁻¹)_{jj} > 0` for every jet (`G ≻ 0`, `gcContBd_posDef_53b`). -/
lemma ginv_diag_pos_53q {J : ℕ} {b e : Fin (J + 1) → E → ℝ} {β γR : ℝ} {γ : Fin (J + 1) → ℝ}
    (HC : Microergodic.AssC b e β γ γR) (hd : 0 < d) (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0)
    (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2) (hγR : (d : ℝ) / 2 < γR) (j : Fin (J + 1)) :
    0 < ((GcContBd_52y e γ)⁻¹) j j := by
  have hβ : 0 ≤ β := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hR : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR
  exact (gcContBd_posDef_53b HV HC.e_even hd hγle HC.e_ne).inv.diag_pos

/-- **The paper's variance is the 53b–53k form with `eff = eff(χ)` and `G_j = (G⁻¹)_{jj}`**:
`κ_χ(G⁻¹)_{jj}/X = L^d/(|D̄| eff(χ))·(G⁻¹)_{jj}/X`. -/
lemma V_paper_eq_53q {J : ℕ} {e : Fin (J + 1) → E → ℝ} {γ : Fin (J + 1) → ℝ} {χ : E → ℝ}
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) (L : ℝ) {D : Set E}
    (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal) (j : Fin (J + 1)) (X : ℝ) :
    kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) j j / X =
      L ^ (d : ℝ) / ((volume (closure D)).toReal * MLEJets.TaperEff.effTap volume χ D) *
        ((GcContBd_52y e γ)⁻¹) j j / X := by
  rw [kappaChi_eq_effTap_53q hχ hχ0 L hfr hvol]

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

set_option maxHeartbeats 4000000 in
/-- **`cor:quad`(b), upper bound, design (I), constant uniform over designs**: `∃ C`, and eventually in `n`, for
**every** design sequence of distinct points of `D`, `(I_n)_{bb}V_j ≤ C(n/N^d)^{1-2γ_j/d}` (`h = n^{-1/d}`,
`N = h^{-a}`). -/
theorem b_upper_designI_unif_53q (P : P1ScoreFamily q N d) {J : ℕ} {b e : Fin (J + 1) → E → ℝ}
    {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ} {χ : E → ℝ} (HV : ContBasisValue_52s b e β γ γR)
    (he_even : ∀ j y, e j (-y) = e j y) (hne : ∀ j, ∃ y ∈ sphere (0 : E) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀)
    {a : ℝ} (ha0 : 0 < a) (j : Fin (J + 1)) (hj : γ j < d / 2) {Dvol eff Gj : ℝ} (hDvol : 0 < Dvol)
    (heff : 0 < eff) (hGj : 0 < Gj) {V : ℕ → ℝ}
    (hV : ∀ n : ℕ, V n = L ^ (d : ℝ) / (Dvol * eff) * Gj /
      contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) j)
    {D : Set E} (hDb : Bornology.IsBounded D) (bI : Fin q) (hγb : P.γ bI = γ j) :
    ∃ C, ∀ᶠ n : ℕ in atTop, ∀ (x : ∀ n, Fin n → E) (hx : ∀ n, Function.Injective (x n)),
      (∀ n k, x n k ∈ D) → P.Iθ (fun n => n) x hx n bI bI * V n ≤
        C * ((n : ℝ) / (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-a)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hx' : 0 < (d : ℝ) - 2 * γ j := by linarith
  have hI := integral_profC_sq_pos_52s HV he_even hd j (by linarith) (hne j)
  have hej : 0 < ejConst_53b e γ j := mul_pos hx' hI
  set K := 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * Gj / (Dvol * eff * ejConst_53b e γ j)
  have hKpos : 0 < K := by positivity
  have hh := tendsto_hIid_53e hd
  have hV' := contV_equiv_53b HV he_even hne hχ hcs hχ0 hd hL hK ha0 hh j hj hDvol heff hV
  obtain ⟨Cb, hCb⟩ := MLEJets.Bridge.P1ScoreFamily.UnifR53q.info_upper_unif_53q P hd hDb bI
    (by rw [hγb]; exact hj)
  have hf : ∀ᶠ n : ℕ in atTop, 0 < (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-a)) ^ (-((d : ℝ) - 2 * γ j)) := by
    filter_upwards [hh self_mem_nhdsWithin] with n hn
    exact rpow_pos_of_pos (rpow_pos_of_pos hn _) _
  have hb := MLEJets.Quad.bounds_of_isEquivalent hKpos hf hV'
  refine ⟨max Cb 0 * (2 * K), ?_⟩
  filter_upwards [hb, hh self_mem_nhdsWithin, eventually_ge_atTop 1] with n hVb hhn hn1 x hx hxD
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hN : 0 < ((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-a) := rpow_pos_of_pos hhn _
  have hV0 : 0 ≤ V n := le_trans (by positivity) hVb.1
  have h1 := hCb (fun n => n) x hx hxD n hn1
  rw [hγb] at h1
  have hIi : P.Iθ (fun n => n) x hx n bI bI ≤ max Cb 0 * (n : ℝ) ^ (1 - 2 * γ j / d) :=
    h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact MLEJets.Quad.quad_c_upper hn0 hN hdR hV0 (le_max_right _ _) hIi hVb.2

set_option maxHeartbeats 4000000 in
/-- **`cor:quad`(b), upper bound, design (II), constant uniform over realisations**: `∃ C`, and eventually, for
**every** realisation `T` of the stratified design, `(I_n)_{bb}V_j ≤ C(n/N^d)^{1-2γ_j/d}`, `n = #cells`. -/
theorem b_upper_strat_unif_53q (P : P1ScoreFamily q N d) {J : ℕ} {b e : Fin (J + 1) → E → ℝ}
    {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ} {χ : E → ℝ} (HV : ContBasisValue_52s b e β γ γR)
    (he_even : ∀ j y, e j (-y) = e j y) (hne : ∀ j, ∃ y ∈ sphere (0 : E) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀)
    {a : ℝ} (ha0 : 0 < a) (j : Fin (J + 1)) (hj : γ j < d / 2) {Dvol eff Gj : ℝ} (hDvol : 0 < Dvol)
    (heff : 0 < eff) (hGj : 0 < Gj)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {ι : Type*} {l : Filter ι} {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0)) (hhpos : ∀ i, 0 < h i)
    {V : ι → ℝ} (hV : ∀ i, V i = L ^ (d : ℝ) / (Dvol * eff) * Gj / contD_53b b χ L K₀ (cutoff_53b a (h i)) j)
    (bI : Fin q) (hγb : P.γ bI = γ j) :
    ∃ C, ∀ᶠ i in l, ∀ (T : ι → (Fin d → ℤ) → E) (hT : ∀ i j, cube (h i) j ⊆ D → T i j ∈ cube (h i) j),
      designInfo_53i P (stratDesign_53i D (h i) (T i)) (stratInj_53i hDb hhpos hT i) bI bI * V i ≤
        C * (((stratCells_53i D (h i)).ncard : ℝ) / (h i ^ (-a)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hx' : 0 < (d : ℝ) - 2 * γ j := by linarith
  have hI := integral_profC_sq_pos_52s HV he_even hd j (by linarith) (hne j)
  have hej : 0 < ejConst_53b e γ j := mul_pos hx' hI
  set K := 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * Gj / (Dvol * eff * ejConst_53b e γ j)
  have hKpos : 0 < K := by positivity
  have hV' := contV_equiv_53b HV he_even hne hχ hcs hχ0 hd hL hK ha0 hh j hj hDvol heff hV
  obtain ⟨hn, -⟩ := tendsto_n_strat_53i hd hDb hfr hvol hh
  obtain ⟨Cb, hCb⟩ := MLEJets.Bridge.P1ScoreFamily.UnifR53q.designInfo_upper_unif_53q P hd hDb bI
    (by rw [hγb]; exact hj)
  have hf : ∀ᶠ i in l, 0 < (h i ^ (-a)) ^ (-((d : ℝ) - 2 * γ j)) := by
    filter_upwards [hh self_mem_nhdsWithin] with i hi
    exact rpow_pos_of_pos (rpow_pos_of_pos hi _) _
  have hb := MLEJets.Quad.bounds_of_isEquivalent hKpos hf hV'
  refine ⟨max Cb 0 * (2 * K), ?_⟩
  filter_upwards [hb, hh self_mem_nhdsWithin, hn.eventually_ge_atTop 1] with i hVb hhi hn1 T hT
  have hn0 : (0 : ℝ) < (stratCells_53i D (h i)).ncard := by exact_mod_cast hn1
  have hN : 0 < h i ^ (-a) := rpow_pos_of_pos hhi _
  have hV0 : 0 ≤ V i := le_trans (by positivity) hVb.1
  have h1 := hCb _ (stratDesign_53i D (h i) (T i)) (stratInj_53i hDb hhpos hT i)
    (fun k => stratDesign_mem_53i (stratCells_finite_53i hDb (hhpos i)) (hT i) k) hn1
  rw [hγb] at h1
  have hIi : designInfo_53i P (stratDesign_53i D (h i) (T i)) (stratInj_53i hDb hhpos hT i) bI bI ≤
      max Cb 0 * ((stratCells_53i D (h i)).ncard : ℝ) ^ (1 - 2 * γ j / d) :=
    h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact MLEJets.Quad.quad_c_upper hn0 hN hdR hV0 (le_max_right _ _) hIi hVb.2

/-! ### M8: the estimator is the quadrature sum, computed from the data only -/

/-- **Design (I)**: the quadrature estimator `μ̂^T_N = H_N⁻¹Σ_k a(k)|X^T_k|²/B₀(k)` with
`X^T_k = n⁻¹Σ_i χ(t_i)/p(t_i) e^{-ik·t_i} Y(t_i)` (`quadCoeffI`): the form `X_k + (X^T_k - X_k)` of `quadMuHat_53e`
is identically the quadrature sum, which uses only the observations `Y(t_1), …, Y(t_n)`, the design density `p`,
`χ`, `b`, `L`, `K₀`, `N`. -/
lemma quadMuHat_designI_eq_53q {J : ℕ} (b : Fin (J + 1) → E → ℝ) (χ : E → ℝ) (L K₀ : ℝ)
    (Y' : E → (E → ℝ) → ℝ) (p : E → ℝ≥0) (n N : ℕ) (ω : (E → ℝ) × (ℕ → E)) :
    quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k)) N ω =
      toLp 2 (contEst_52s (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) (contB0_52s (b 0) χ (2 * π / L))
        (fun k => quadCoeffI n p Y' χ (freqPt L k) ω.1 (firstN_53e n ω.2))) := by
  simp only [quadMuHat_53e, quadErrI_53e, add_sub_cancel]

/-- **Design (II)**: the same with `X^T_k = h^dΣ_j χ(t_j)e^{-ik·t_j}Y(t_j)` over the cubes inside `D`
(`quadCoeffII`). -/
lemma quadMuHat_strat_eq_53q {J : ℕ} (b : Fin (J + 1) → E → ℝ) (χ : E → ℝ) (L K₀ : ℝ)
    (Y' : E → (E → ℝ) → ℝ) {D : Set E} {h : ℕ → ℝ} (m N : ℕ) (ω : (E → ℝ) × StratSpace_53i D h) :
    quadMuHat_53e b χ L K₀ Y' (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) N ω =
      toLp 2 (contEst_52s (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) (contB0_52s (b 0) χ (2 * π / L))
        (fun k => quadCoeffII (h m ^ d) Y' χ (freqPt L k) ω.1 (ω.2 m))) := by
  simp only [quadMuHat_53e, quadErrII_53i, add_sub_cancel]

/-! ### M4: the boundary constant of any jet is `‖ẽ_j‖²` -/

/-- **`e_j = ‖ẽ_j‖²` for a boundary coordinate of any jet** (`e1Const_eq_53e` was stated for `J = 1` only):
`2C_j/(L/2π)^d = ∫_{S^{d-1}} ẽ_j²`, `ẽ_j = e_j/e_0`. -/
theorem bdConst_eq_53q {J : ℕ} {e : Fin (J + 1) → E → ℝ} {L : ℝ} (hd : 0 < d) (hL : 0 < L) (j : Fin (J + 1)) :
    2 * bdConst_53b d L e j / (L / (2 * π)) ^ (d : ℝ) = sphNormSq_53e e j := by
  have hX : (0 : ℝ) < (L / (2 * π)) ^ d := by positivity
  have hI : ∫ u in closedBall (0 : E) 1,
      ‖u‖ ^ (-(d : ℝ)) * ((if 1 / 2 < ‖u‖ then 1 else 0) * (e j (‖u‖⁻¹ • u) / e 0 (‖u‖⁻¹ • u)) ^ 2) =
      sphNormSq_53e e j * Real.log 2 := by
    have := setIntegral_closedBall_polar_53e hd (fun y => (e j y / e 0 y) ^ 2)
      (fun t => t ^ (-(d : ℝ)) * (if 1 / 2 < t then 1 else 0))
    rw [radial_boundary_53e hd] at this
    rw [sphNormSq_53e, ← this]
    exact setIntegral_congr_fun measurableSet_closedBall fun u _ => by ring
  unfold bdConst_53b
  rw [hI, rpow_natCast]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp

/-- **The variance clause for a boundary coordinate of any jet, with the paper's `V_j` and constant** (M4):
`γ_j = d/2`, `V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj} ∼ 2(2π)^d(G⁻¹)_{jj}/(|D̄| eff(χ) ‖ẽ_j‖² a log(1/h))`, i.e. of order
`1/log N`, with `‖ẽ_j‖² = ∫_{S^{d-1}}(e_j/e_0)²`. -/
theorem V_clause_boundary_53q {J : ℕ} {f χ : E → ℝ} {b e : Fin (J + 1) → E → ℝ} {μ : Fin (J + 1) → ℝ} {β : ℝ}
    {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ} (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR)
    (hd : 0 < d) (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    (j : Fin (J + 1)) (hj : γ j = d / 2) {D : Set E} (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {ι : Type*} {l : Filter ι} {a : ℝ} (ha0 : 0 < a) {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0)) {V : ι → ℝ}
    (hV : ∀ i, V i = kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) j j / contD_53b b χ L K₀ (cutoff_53b a (h i)) j) :
    V ~[l] (fun i => 2 * (2 * π) ^ (d : ℝ) * ((GcContBd_52y e γ)⁻¹) j j /
      ((volume (closure D)).toReal * MLEJets.TaperEff.effTap volume χ D * sphNormSq_53e e j *
        (a * Real.log (1 / h i)))) := by
  have H := MLEJets.StratMLR53k.V_clause_boundary_53k HC HAB hd hβd hγ0 hmono hγle hγR hχ hχ0 hL hK j hj ha0 hh hvol
    (effTap_pos_53q hχ hχ0 hfr hvol) (Gj := ((GcContBd_52y e γ)⁻¹) j j) (V := V)
    (fun i => by rw [hV i, V_paper_eq_53q hχ hχ0 L hfr hvol])
  rwa [bdConst_eq_53q hd hL j] at H

end MLEJets.CorQuadR53q

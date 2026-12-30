import MLEJets.GridTaper.FoldGridHyp
import MLEJets.GridTaper.FarBlockGrid
import GaussianLean.Tapers.LaurentSymbol
import GaussianLean.Tapers.GridCross
import Microergodic.GIJZero
import GaussianLean.Lattice.CofiniteConv
/-!
# The companion's grid coefficients as tapered grid exponentials: uniform Lemma `lem:loc`
(companion paper: `proofs.tex`, Lemma `lem:loc`; `appendix.tex`, Section `app:grid`, "Uniform versions", items 1-4)

The companion paper's grid model (`Microergodic.GridDesign`) writes the data covariance as the real matrix
`[K(t_i - t_j)]`, `K(x) = ∫ f(ω) cos(ω·x) dω`, and the coefficients `X^h_k = h^d ∑_t χ(t) e^{-ik·t} Y(t)` through
weights `gridWeights`. The MLE-jets library (`GaussianLean.TaperGrid`, `MLEJets.GridTaper`) writes the same objects as
`P_{kl}(f_h) = ∫_{C_h} f_h conj(\widehat{a^k}) \widehat{a^l}` with the folded density `f_h`. Here:

* `coefCov_eq_Pkl`: `Σ^h_{kl} = E X_k conj X_l = P_{kl}((f_sym)_h)`; `coefPCov_eq_Pkl`: `Π^h_{kl} = P_{k,-l}`;
  `coefVar_eq_Nk`: `v^h_k = N_k`. Only the even part `f_sym` of `f` enters the covariance (`gridCov_fsym`).
* `loc_bound`: **uniform `lem:loc`(b)**: for every `M` there are `C`, `h₀` with
  `|Σ^h_{kl}|/√(v_kv_l) ≤ C(1+|k-l|)^{-M} + Ch^M` and `|Π^h_{kl}|/√(v_kv_l) ≤ C(1+|k+l|)^{-M} + Ch^M`
  for `h_N ≤ h₀`, `k, l ∈ 𝒦_N`, from the paper's Assumption `ass:A` only (via `taper_two` of the MLE-jets library).
-/

open MeasureTheory Filter Complex GaussianLean GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson
open scoped Real RealInnerProductSpace ComplexConjugate Topology

noncomputable section

namespace Microergodic.CompanionLoc

variable {d : ℕ}

/-- The dot-product bilinear form on `ℝ^d`. -/
def dotB (d : ℕ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ :=
  let T : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  (((innerSL ℝ).comp T).flip.comp T).flip

lemma dotB_apply (ω x : Fin d → ℝ) : dotB d ω x = ∑ j, ω j * x j := by
  simp [dotB, PiLp.inner_apply, mul_comm]

/-- The even part of a spectral density. -/
def fsym (f : Freq d → ℝ) : Freq d → ℝ := fun ω => (f ω + f (-ω)) / 2

/-- The even part in coordinates `ℝ^d`. -/
def gE (f : Freq d → ℝ) : (Fin d → ℝ) → ℝ := fun y => fsym f (WithLp.toLp 2 y)

lemma specCov_fsym {f : Freq d → ℝ} (hf : Integrable f) (x : Freq d) : specCov (fsym f) x = specCov f x := by
  have h1 : Integrable fun ω => f ω * Real.cos ⟪ω, x⟫ := integrable_mul_cos hf x
  have h2 : Integrable fun ω => f (-ω) * Real.cos ⟪ω, x⟫ := by
    have := (integrable_mul_cos hf x).comp_neg
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp [inner_neg_left, Real.cos_neg]
  have e2 : ∫ ω, f (-ω) * Real.cos ⟪ω, x⟫ = ∫ ω, f ω * Real.cos ⟪ω, x⟫ := by
    rw [← integral_neg_eq_self (fun ω => f ω * Real.cos ⟪ω, x⟫)]
    simp [inner_neg_left, Real.cos_neg]
  unfold specCov fsym
  have : (fun ω => (f ω + f (-ω)) / 2 * Real.cos ⟪ω, x⟫) =
      fun ω => (1 / 2 : ℝ) * (f ω * Real.cos ⟪ω, x⟫ + f (-ω) * Real.cos ⟪ω, x⟫) := by
    funext ω; ring
  rw [this, integral_const_mul, integral_add h1 h2, e2]; ring

lemma gridCov_fsym {n : ℕ} {f : Freq d → ℝ} (hf : Integrable f) (t : Fin n → Freq d) :
    gridCov (fsym f) t = gridCov f t := by
  ext i j; exact specCov_fsym hf _

/-- The companion's covariance matrix is the library's `covMat` of `gE f` on the grid `t_i = h m_i`. -/
lemma gridCov_eq_covMat {n : ℕ} {f : Freq d → ℝ} (hf : Integrable f) (h : ℝ) (m : Fin n → Fin d → ℤ) :
    gridCov f (fun i => latticePt d h (m i)) = covMat volume (dotB d) (fun i => h • intVec (m i)) (gE f) := by
  rw [← gridCov_fsym hf]
  ext i j
  simp only [gridCov, specCov, covMat, gE]
  rw [← (PiLp.volume_preserving_ofLp (ι := Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding]
  congr 1


/-! ### Weights, covariances and pseudo-covariances -/

/-- The companion's weights are the conjugated grid vectors: `X_k = ∑_i conj(a^k_i) Y(t_i)`. -/
lemma gridWeights_eq_conj (χ : Freq d → ℝ) (h : ℝ) {n : ℕ} (m : Fin n → Fin d → ℤ) (k : Freq d) (i : Fin n) :
    gridWeights χ h (fun i => latticePt d h (m i)) k i = conj (gridVec h χ k (m i)) := by
  simp only [gridWeights, gridVec, latticePt_eq_smul_zE, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  push_cast
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma Pkl_self (F : Freq d → ℝ) (h : ℝ) (χ : Freq d → ℝ) (k : Freq d) :
    Pkl F h χ k k = ((Nk F h χ k : ℝ) : ℂ) := by
  unfold Pkl Nk
  rw [← integral_complex_ofReal]
  congr 1; funext ω
  rw [Complex.conj_mul']
  push_cast; ring

variable {n : ℕ} {f : Freq d → ℝ} {h : ℝ} {m : Fin n → Fin d → ℤ} {χ : Freq d → ℝ}

/-- **`Σ^h_{kl} = P_{kl}(f_h)`** (the paper's "Representation", `app:grid`). -/
theorem coefCov_eq_Pkl (hf : Integrable f) (hh : 0 < h) (hm : Function.Injective m)
    (hχ : ∀ q, q ∉ Set.range m → χ (h • zE q) = 0) (hg : FoldDens h (gE f)) (k l : Freq d) :
    coefCov (gridCov f fun i => latticePt d h (m i)) (gridWeights χ h (fun i => latticePt d h (m i)) k)
      (gridWeights χ h (fun i => latticePt d h (m i)) l) = Pkl (foldE h (gE f)) h χ k l := by
  rw [gridCov_eq_covMat hf, ← covMat_grid_quad_gridVec (dotB d) hh dotB_apply hm hχ hg k l]
  unfold coefCov
  simp only [gridWeights_eq_conj, Complex.conj_conj]

/-- **`Π^h_{kl} = P_{k,-l}(f_h)`**. -/
theorem coefPCov_eq_Pkl (hf : Integrable f) (hh : 0 < h) (hm : Function.Injective m)
    (hχ : ∀ q, q ∉ Set.range m → χ (h • zE q) = 0) (hg : FoldDens h (gE f)) (k l : Freq d) :
    coefPCov (gridCov f fun i => latticePt d h (m i)) (gridWeights χ h (fun i => latticePt d h (m i)) k)
      (gridWeights χ h (fun i => latticePt d h (m i)) l) = Pkl (foldE h (gE f)) h χ k (-l) := by
  rw [gridCov_eq_covMat hf, ← covMat_grid_quad_gridVec (dotB d) hh dotB_apply hm hχ hg k (-l)]
  unfold coefPCov
  simp only [gridWeights_eq_conj, conj_gridVec]

/-- **`v^h_k = N_k(f_h)`**. -/
theorem coefVar_eq_Nk (hf : Integrable f) (hh : 0 < h) (hm : Function.Injective m)
    (hχ : ∀ q, q ∉ Set.range m → χ (h • zE q) = 0) (hg : FoldDens h (gE f)) (k : Freq d) :
    coefVar (gridCov f fun i => latticePt d h (m i)) (gridWeights χ h (fun i => latticePt d h (m i))) k =
      Nk (foldE h (gE f)) h χ k := by
  unfold coefVar
  rw [coefCov_eq_Pkl hf hh hm hχ hg, Pkl_self, Complex.ofReal_re]


lemma coefCov_conj (S : Matrix (Fin n) (Fin n) ℝ) (w w' : Fin n → ℂ) :
    coefCov S (fun t => conj (w t)) (fun t => conj (w' t)) = conj (coefCov S w w') := by
  simp [coefCov, map_sum, map_mul, Complex.conj_ofReal]

lemma gridWeights_neg (χ : Freq d → ℝ) (h : ℝ) (t : Fin n → Freq d) (k : Freq d) :
    gridWeights χ h t (-k) = fun i => conj (gridWeights χ h t k i) := by
  funext i
  simp only [gridWeights, inner_neg_left, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg,
    Complex.conj_I]
  push_cast; ring_nf

lemma coefVar_neg (S : Matrix (Fin n) (Fin n) ℝ) (χ : Freq d → ℝ) (h : ℝ) (t : Fin n → Freq d) (k : Freq d) :
    coefVar S (fun k => gridWeights χ h t k) (-k) = coefVar S (fun k => gridWeights χ h t k) k := by
  unfold coefVar
  simp only [gridWeights_neg, coefCov_conj, Complex.conj_re]

/-- `‖ω‖_2 ≤ (1+d)‖ω‖_∞`. -/
lemma norm_toLp_le (η : Fin d → ℝ) : ‖(WithLp.toLp 2 η : Freq d)‖ ≤ (1 + d) * ‖η‖ := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : ∑ i, ‖(WithLp.toLp 2 η : Freq d) i‖ ^ 2 ≤ ∑ _i : Fin d, ‖η‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := norm_le_pi_norm η i
    simp only [PiLp.toLp_apply]
    gcongr
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  refine h1.trans ?_
  have : (d : ℝ) ≤ (1 + d) ^ 2 := by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right this (by positivity)

end Microergodic.CompanionLoc

namespace Microergodic.GridModelPaper

open CompanionLoc

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

lemma gE_meas : Measurable (gE f) := by
  have hf := M.density.meas
  have h1 : Measurable fun ω : Freq d => fsym f ω :=
    ((hf.add (hf.comp measurable_neg)).div_const 2)
  exact h1.comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable

lemma gE_even (η : Fin d → ℝ) : gE f (-η) = gE f η := by
  simp only [gE, fsym, WithLp.toLp_neg, neg_neg]; ring

lemma gE_bounds : ∃ c C : ℝ, 0 < c ∧ ∀ η : Fin d → ℝ, c * (1 + ‖η‖) ^ (-(2 * β)) ≤ gE f η ∧
    gE f η ≤ C * (1 + ‖η‖) ^ (-(2 * β)) := by
  obtain ⟨c₁, c₂, hc₁, hb⟩ := M.density.asymp
  have hβ := M.beta_nonneg
  refine ⟨c₁ * (1 + d) ^ (-(2 * β)), c₂, by positivity, fun η => ?_⟩
  set ω : Freq d := WithLp.toLp 2 η
  have hn : ‖-ω‖ = ‖ω‖ := norm_neg ω
  have hup : (1 + ‖ω‖) ^ (-(2 * β)) ≤ (1 + ‖η‖) ^ (-(2 * β)) := by
    have : ‖η‖ ≤ ‖ω‖ := by simpa [ω] using MLEJets.PcLower.norm_ofLp_le ω
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hlo : (1 + d : ℝ) ^ (-(2 * β)) * (1 + ‖η‖) ^ (-(2 * β)) ≤ (1 + ‖ω‖) ^ (-(2 * β)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    have := norm_toLp_le η
    nlinarith [norm_nonneg η, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have b1 := hb ω
  have b2 := hb (-ω)
  rw [hn] at b2
  have hc₂ : 0 ≤ c₂ := by
    have := b1.1.trans b1.2
    by_contra hneg
    push Not at hneg
    have : c₂ * (1 + ‖ω‖) ^ (-(2 * β)) < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
    have : 0 < c₁ * (1 + ‖ω‖) ^ (-(2 * β)) := by positivity
    linarith
  simp only [gE, fsym]
  constructor
  · have : c₁ * (1 + ‖ω‖) ^ (-(2 * β)) ≤ (f ω + f (-ω)) / 2 := by linarith [b1.1, b2.1]
    refine le_trans ?_ this
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlo hc₁.le
  · have : (f ω + f (-ω)) / 2 ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β)) := by linarith [b1.2, b2.2]
    exact this.trans (mul_le_mul_of_nonneg_left hup hc₂)

lemma foldDens_gE {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) : FoldDens h (gE f) := by
  obtain ⟨c, C, hc, hb⟩ := M.gE_bounds
  exact MLEJets.FarGrid.foldDens_of_bounds hc (fun η => (hb η).1) (fun η => (hb η).2) M.two_beta M.gE_meas
    M.gE_even hh hh1

lemma gridHyp_gE : ∃ Cf c0 CI, GridHyp (fun h => foldE h (gE f)) β Cf c0 CI := by
  obtain ⟨c, C, hc, hb⟩ := M.gE_bounds
  have := gridHyp_foldE hc (fun η => (hb η).1) (fun η => (hb η).2) M.two_beta M.gE_meas
  rw [show 2 * β / 2 = β by ring] at this
  exact ⟨_, _, _, this⟩

lemma chi_off (N : ℕ) : ∀ q, q ∉ Set.range (D.pts N) → D.χ (D.h N • zE q) = 0 := by
  intro q hq
  by_contra hne
  rw [← latticePt_eq_smul_zE] at hne
  obtain ⟨i, hi⟩ := M.design.pts_cover N q hne
  exact hq ⟨i, hi⟩

lemma isTaper : IsTaper D.χ := ⟨M.design.chi_smooth, M.design.chi_compact⟩

lemma mem_Chd {N : ℕ} {k : Fin d → ℤ} (hk : k ∈ D.K N) : freqPt D.L k ∈ Chd (D.h N) (1 - D.c) := by
  intro i
  have h1 := abs_apply_le_norm (freqPt D.L k) i
  have h2 := M.norm_freq_le hk
  rw [show (1 - (1 - D.c)) * π / D.h N = D.c * π / D.h N by ring]
  exact h1.trans h2

lemma neg_mem_Chd {N : ℕ} {k : Fin d → ℤ} (hk : k ∈ D.K N) : -freqPt D.L k ∈ Chd (D.h N) (1 - D.c) := by
  intro i
  have := M.mem_Chd hk i
  simpa [abs_neg] using this

/-- **Uniform Lemma `lem:loc`(b) on the grid** ("Uniform versions", items 1-4 of `app:grid`): for every `M ≥ 0`
there are `C` and `h₀ > 0` with, for `h_N ≤ h₀` and `k, l ∈ 𝒦_N`,
`|Σ^h_{kl}|/√(v_kv_l) ≤ C(1+|k-l|)^{-M} + Ch^M` and `|Π^h_{kl}|/√(v_kv_l) ≤ C(1+|k+l|)^{-M} + Ch^M`. -/
theorem loc_bound (Mx : ℝ) (hMx : 0 ≤ Mx) : ∃ C, 0 ≤ C ∧ ∃ h0 > 0, h0 ≤ 1 ∧ ∀ N, D.h N ≤ h0 →
    ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    ‖coefCov (D.S f N) (D.w N k) (D.w N l)‖ /
        Real.sqrt (coefVar (D.S f N) (D.w N) k * coefVar (D.S f N) (D.w N) l) ≤
      C * (1 + ‖freqPt D.L k - freqPt D.L l‖) ^ (-Mx) + C * D.h N ^ Mx ∧
    ‖coefPCov (D.S f N) (D.w N k) (D.w N l)‖ /
        Real.sqrt (coefVar (D.S f N) (D.w N) k * coefVar (D.S f N) (D.w N) l) ≤
      C * (1 + ‖freqPt D.L k + freqPt D.L l‖) ^ (-Mx) + C * D.h N ^ Mx := by
  obtain ⟨Cf, c0, CI, hF⟩ := M.gridHyp_gE
  have hc := M.design.c_pos
  have hc1 := M.design.c_lt_one
  obtain ⟨C, hC, h0, hh0, H⟩ := taper_two hF M.isTaper (GridModelPaper.chi_ne M) (by linarith : 0 < 1 - D.c)
    (by linarith) Mx hMx
  refine ⟨C, hC, min h0 1, by positivity, min_le_right _ _, fun N hN k hk l hl => ?_⟩
  have hh := M.design.h_pos N
  have hh1 : D.h N ≤ 1 := hN.trans (min_le_right _ _)
  have hhh0 : D.h N ≤ h0 := hN.trans (min_le_left _ _)
  have hg := M.foldDens_gE hh hh1
  have hf : Integrable f := M.positivity.f_int
  have hm := M.design.pts_inj N
  have hχ := M.chi_off N
  have eC := coefCov_eq_Pkl (χ := D.χ) hf hh hm hχ hg (freqPt D.L k) (freqPt D.L l)
  have eP := coefPCov_eq_Pkl (χ := D.χ) hf hh hm hχ hg (freqPt D.L k) (freqPt D.L l)
  have eV : ∀ q : Fin d → ℤ, coefVar (D.S f N) (D.w N) q = Nk (foldE (D.h N) (gE f)) (D.h N) D.χ (freqPt D.L q) :=
    fun q => coefVar_eq_Nk (χ := D.χ) hf hh hm hχ hg (freqPt D.L q)
  have eVn : Nk (foldE (D.h N) (gE f)) (D.h N) D.χ (-freqPt D.L l) =
      Nk (foldE (D.h N) (gE f)) (D.h N) D.χ (freqPt D.L l) := by
    rw [← latticePt_neg', ← eV, ← eV]
    unfold coefVar GridDesign.w
    rw [show freqPt D.L (-l) = -freqPt D.L l from latticePt_neg' _ _, gridWeights_neg, coefCov_conj, Complex.conj_re]
  rw [show coefCov (D.S f N) (D.w N k) (D.w N l) = _ from eC,
    show coefPCov (D.S f N) (D.w N k) (D.w N l) = _ from eP, eV k, eV l]
  refine ⟨H (D.h N) hh hhh0 _ (M.mem_Chd hk) _ (M.mem_Chd hl), ?_⟩
  have := H (D.h N) hh hhh0 _ (M.mem_Chd hk) _ (M.neg_mem_Chd hl)
  rw [sub_neg_eq_add] at this
  rwa [eVn] at this


end Microergodic.GridModelPaper

namespace Microergodic.CompanionLoc

variable {d : ℕ}

lemma latticePt_sub' (a : ℝ) (k l : Fin d → ℤ) : latticePt d a k - latticePt d a l = latticePt d a (k - l) := by
  ext i; simp [latticePt]; ring

lemma latticePt_add' (a : ℝ) (k l : Fin d → ℤ) : latticePt d a k + latticePt d a l = latticePt d a (k + l) := by
  ext i; simp [latticePt]; ring

/-- Lattice sums of `(1+|q|)^{-M}`, `M > d`, are bounded uniformly over finite sets. -/
lemma lattice_bracket_sum_le {M : ℝ} (hM : (d : ℝ) < M) {a : ℝ} (ha : 0 < a) :
    ∃ Z, ∀ S : Finset (Fin d → ℤ), ∑ q ∈ S, (1 + ‖latticePt d a q‖) ^ (-M) ≤ Z := by
  classical
  obtain ⟨C0, hC0, H⟩ := lattice_sep_sum hM
  refine ⟨1 + C0 * a ^ (-M), fun S => ?_⟩
  have hsub : S ⊆ insert 0 (S.erase 0) := fun q hq => by
    by_cases h0 : q = 0
    · simp [h0]
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h0, hq⟩)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  rw [Finset.sum_insert (Finset.notMem_erase 0 S)]
  have h1 : (1 + ‖latticePt d a 0‖) ^ (-M) = 1 := by
    simp [show latticePt d a 0 = 0 by ext i; simp [latticePt]]
  have h2 := H a ha (S.erase 0) (Finset.notMem_erase 0 S)
  simp only [latticePt_eq_smul_zE] at h1 ⊢
  linarith

/-- Shifted lattice sums: `∑_{l ∈ T} (1+|k ∓ l|)^{-M} ≤ Z` uniformly in `k` and `T`. -/
lemma shift_sum_le {M : ℝ} (hM : (d : ℝ) < M) {a : ℝ} (ha : 0 < a) :
    ∃ Z, ∀ (k : Fin d → ℤ) (T : Finset (Fin d → ℤ)),
      ∑ l ∈ T, (1 + ‖latticePt d a k - latticePt d a l‖) ^ (-M) ≤ Z ∧
      ∑ l ∈ T, (1 + ‖latticePt d a k + latticePt d a l‖) ^ (-M) ≤ Z := by
  classical
  obtain ⟨Z, hZ⟩ := lattice_bracket_sum_le hM ha
  refine ⟨Z, fun k T => ⟨?_, ?_⟩⟩
  · simp only [latticePt_sub']
    rw [← Finset.sum_image (f := fun q => (1 + ‖latticePt d a q‖) ^ (-M)) (g := fun l => k - l)
      (fun x _ y _ hxy => by simpa using hxy)]
    exact hZ _
  · simp only [latticePt_add']
    rw [← Finset.sum_image (f := fun q => (1 + ‖latticePt d a q‖) ^ (-M)) (g := fun l => k + l)
      (fun x _ y _ hxy => by simpa using hxy)]
    exact hZ _

end Microergodic.CompanionLoc

namespace Microergodic.GridModelPaper

open CompanionLoc

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- `#𝒦_N h_N^{d+1} ≤ (cL+1)^d` for `h_N ≤ 1`. -/
lemma card_K_mul_le {N : ℕ} (hh1 : D.h N ≤ 1) :
    ((D.K N).card : ℝ) * D.h N ^ ((d : ℝ) + 1) ≤ (D.c * D.L + 1) ^ d := by
  have hh := M.design.h_pos N
  have hL := M.design.L_pos
  have hc := M.design.c_pos
  have hcard := card_lat_le_of_norm_le hL (by positivity : 0 ≤ D.c * π / D.h N)
    (T := D.K N) fun m hm => M.norm_freq_le hm
  have e1 : D.c * π / D.h N * D.L / π + 1 = (D.c * D.L + D.h N) / D.h N := by
    field_simp
  rw [e1] at hcard
  rw [Real.rpow_add_one hh.ne', Real.rpow_natCast]
  calc ((D.K N).card : ℝ) * (D.h N ^ d * D.h N) ≤ ((D.c * D.L + D.h N) / D.h N) ^ d * (D.h N ^ d * D.h N) := by
        gcongr
    _ = (D.c * D.L + D.h N) ^ d * D.h N := by
        rw [div_pow]; field_simp
    _ ≤ (D.c * D.L + 1) ^ d * 1 := by gcongr
    _ = _ := mul_one _

/-- **The uniform `lem:loc` row-sum bound** (Schur test): `∑_{ℓ ∈ 𝒦_N} (|Σ^h_{kℓ}| + |Π^h_{kℓ}|)/√(v_kv_ℓ) ≤ ρ`
for all `N` and `k ∈ 𝒦_N`. -/
theorem loc_rowSum : ∃ ρ, ∀ N, ∀ k ∈ D.K N, locRowSum (D.S f N) (D.w N) (D.K N) k ≤ ρ := by
  have hd : (d : ℝ) < (d : ℝ) + 1 := by linarith
  obtain ⟨C, hC, h0, hh0, hh01, H⟩ := M.loc_bound ((d : ℝ) + 1) (by positivity)
  obtain ⟨Z, hZ⟩ := shift_sum_le hd (a := 2 * π / D.L) (by have := M.design.L_pos; positivity)
  have hnn : ∀ N k, 0 ≤ locRowSum (D.S f N) (D.w N) (D.K N) k := fun N k =>
    Finset.sum_nonneg fun l _ => div_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hev : ∀ᶠ N in atTop, ∀ k ∈ D.K N, |locRowSum (D.S f N) (D.w N) (D.K N) k| ≤
      (2 * C * Z + 2 * C * (D.c * D.L + 1) ^ d) * (fun _ _ => (1 : ℝ)) N k := by
    filter_upwards [M.h_eventually_le hh0] with N hN k hk
    rw [abs_of_nonneg (hnn N k), mul_one]
    have hh1 : D.h N ≤ 1 := hN.trans hh01
    have hsum : locRowSum (D.S f N) (D.w N) (D.K N) k ≤
        ∑ l ∈ D.K N, (C * (1 + ‖freqPt D.L k - freqPt D.L l‖) ^ (-((d : ℝ) + 1)) +
          C * (1 + ‖freqPt D.L k + freqPt D.L l‖) ^ (-((d : ℝ) + 1)) + 2 * C * D.h N ^ ((d : ℝ) + 1)) := by
      refine Finset.sum_le_sum fun l hl => ?_
      obtain ⟨h1, h2⟩ := H N hN k hk l hl
      rw [add_div]; linarith
    refine hsum.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    have hz1 := (hZ k (D.K N)).1
    have hz2 := (hZ k (D.K N)).2
    have hcard := M.card_K_mul_le hh1
    have : ((D.K N).card : ℝ) * (2 * C * D.h N ^ ((d : ℝ) + 1)) ≤ 2 * C * (D.c * D.L + 1) ^ d := by
      nlinarith
    nlinarith
  obtain ⟨C', hC'⟩ := bound_of_eventually (K := D.K) (G := fun _ _ => (1 : ℝ)) (fun _ _ _ => one_pos) hev
  exact ⟨C', fun N k hk => (le_abs_self _).trans (by simpa using hC' N k hk)⟩

/-- (C2) for the model: `|ε_k| ≤ η₁(k) → 0`. -/
lemma eps_decay : ∃ η₁ : (Fin d → ℤ) → ℝ, Tendsto η₁ cofinite (𝓝 0) ∧
    ∀ N, ∀ k ∈ D.K N, |epsC (D.S f N) (D.w N) (D.B0 N) (μ 0) k| ≤ η₁ k := by
  obtain ⟨C, hC⟩ := M.C3
  exact eps_decay_of_C1_C3 M.positivity M.design.L_pos (γ := γ)
    (fun i => lt_of_le_of_lt (M.gamma_nonneg 0) (M.gamma_mono (Fin.succ_pos i))) M.C1
    ⟨C, γR, by linarith [M.gammaR], hC⟩

omit M in
/-- `|r_{kℓ}|² ≤ (C(1+|k-ℓ|)^{-M} + Ch^M)²` from the `lem:loc` bound. -/
lemma sq_le_of_div_sqrt_le {a v w b : ℝ} (hv : 0 < v) (hw : 0 < w) (ha : 0 ≤ a)
    (h : a / Real.sqrt (v * w) ≤ b) : a ^ 2 / (v * w) ≤ b ^ 2 := by
  have hs : 0 < Real.sqrt (v * w) := Real.sqrt_pos.2 (mul_pos hv hw)
  have e : a ^ 2 / (v * w) = (a / Real.sqrt (v * w)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (mul_pos hv hw).le]
  rw [e]
  exact pow_le_pow_left₀ (div_nonneg ha hs.le) h 2

/-- **Weight concentration** (Step 2, item 1 of the proof of `thm:clt` on the grid): the localized average of
`|ε|` decays, `∑_{ℓ ∈ 𝒦_N} (|r_{kℓ}|² + |p_{kℓ}|²)|ε_ℓ| ≤ η₂(k) → 0`, uniformly in `N`. -/
theorem loc_eps_decay : ∃ η₂ : (Fin d → ℤ) → ℝ, Tendsto η₂ cofinite (𝓝 0) ∧ ∀ N, ∀ k ∈ D.K N,
    ∑ l ∈ D.K N, (rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l) *
      |epsC (D.S f N) (D.w N) (D.B0 N) (μ 0) l| ≤ η₂ k := by
  classical
  have hL := M.design.L_pos
  have hc := M.design.c_pos
  set a := 2 * π / D.L with ha_def
  have ha : 0 < a := by positivity
  set Mx : ℝ := (d : ℝ) + 1
  have hMx : 0 ≤ Mx := by positivity
  -- the (C2) envelope
  obtain ⟨η₁, hη₁, hε⟩ := M.eps_decay
  set g : (Fin d → ℤ) → ℝ := fun l => |η₁ l|
  have hg0 : ∀ l, 0 ≤ g l := fun l => abs_nonneg _
  have hg : Tendsto g cofinite (𝓝 0) := by simpa [g] using hη₁.abs
  obtain ⟨B, hB⟩ := hg.bddAbove_range_of_cofinite
  have hB' : ∀ l, g l ≤ B := fun l => hB ⟨l, rfl⟩
  have hB0 : 0 ≤ B := (hg0 0).trans (hB' 0)
  set g' : (Fin d → ℤ) → ℝ := fun l => g (-l)
  have hg'0 : ∀ l, 0 ≤ g' l := fun l => hg0 _
  have hg' : Tendsto g' cofinite (𝓝 0) := hg.comp neg_injective.tendsto_cofinite
  have hB'' : ∀ l, g' l ≤ B := fun l => hB' _
  -- the kernel
  set K : (Fin d → ℤ) → ℝ := fun q => (1 + ‖latticePt d a q‖) ^ (-(2 * Mx))
  have hK0 : ∀ q, 0 ≤ K q := fun q => by positivity
  obtain ⟨Z, hZ⟩ := lattice_bracket_sum_le (M := 2 * Mx) (by simp only [Mx]; linarith
    [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) ha
  have hK : Summable K := summable_of_sum_le hK0 hZ
  -- the `lem:loc` bound
  obtain ⟨C, hC, h0, hh0, hh01, H⟩ := M.loc_bound Mx hMx
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (M.h_eventually_le hh0)
  set Sm : ℕ → (Fin d → ℤ) → ℝ := fun N k => ∑ l ∈ D.K N, (rSq (D.S f N) (D.w N) k l +
    pSq (D.S f N) (D.w N) k l) * |epsC (D.S f N) (D.w N) (D.B0 N) (μ 0) l|
  set E : (Fin d → ℤ) → ℝ := fun k => ∑ N ∈ Finset.range N0, if k ∈ D.K N then |Sm N k| else 0
  set A := 4 * C ^ 2 * B * (D.c * D.L + 1) ^ d * (D.c * π) ^ Mx
  set η₂ : (Fin d → ℤ) → ℝ := fun k => 2 * C ^ 2 * ∑' l, K (k - l) * g l + 2 * C ^ 2 * ∑' l, K (k - l) * g' l +
    A * ‖freqPt D.L k‖ ^ (-Mx) + E k
  refine ⟨η₂, ?_, fun N k hk => ?_⟩
  · have h1 := tendsto_cofinite_conv hK0 hK hg0 hg
    have h2 := tendsto_cofinite_conv hK0 hK hg'0 hg'
    have h3 := tendsto_freq_rpow_neg (d := d) hL (a := Mx) (by positivity)
    have h4 : Tendsto E cofinite (𝓝 0) := by
      have := tendsto_finsetSum (Finset.range N0) fun N _ =>
        (tendsto_const_nhds (x := (0 : ℝ))).congr'
          (show (fun _ => (0 : ℝ)) =ᶠ[cofinite] (fun k => if k ∈ D.K N then |Sm N k| else 0) from
            (Finset.eventually_cofinite_notMem (D.K N)).mono fun k hk => by simp [hk])
      simpa [E] using this
    have := (((h1.const_mul (2 * C ^ 2)).add (h2.const_mul (2 * C ^ 2))).add (h3.const_mul A)).add h4
    simpa [η₂] using this
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun N _ => by split_ifs <;> positivity
  have hc1 : 0 ≤ ∑' l, K (k - l) * g l := tsum_nonneg fun l => mul_nonneg (hK0 _) (hg0 l)
  have hc2 : 0 ≤ ∑' l, K (k - l) * g' l := tsum_nonneg fun l => mul_nonneg (hK0 _) (hg'0 l)
  have hA0 : 0 ≤ A := by positivity
  have hT0 : 0 ≤ A * ‖freqPt D.L k‖ ^ (-Mx) := by positivity
  rcases lt_or_ge N N0 with hN | hN
  · -- finitely many coarse grids
    have : Sm N k ≤ E k := by
      refine (le_abs_self _).trans ?_
      have := Finset.single_le_sum (f := fun N => if k ∈ D.K N then |Sm N k| else 0)
        (fun N _ => by split_ifs <;> positivity) (Finset.mem_range.2 hN)
      simpa [hk] using this
    show Sm N k ≤ η₂ k
    simp only [η₂]
    nlinarith
  -- fine grids
  have hhN : D.h N ≤ h0 := hN0 N hN
  have hh := M.design.h_pos N
  have hh1 : D.h N ≤ 1 := hhN.trans hh01
  have hv : ∀ q ∈ D.K N, 0 < coefVar (D.S f N) (D.w N) q := M.positivity.var_pos N
  have hpt : ∀ l ∈ D.K N, (rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l) *
      |epsC (D.S f N) (D.w N) (D.B0 N) (μ 0) l| ≤
      2 * C ^ 2 * (K (k - l) * g l) + 2 * C ^ 2 * (K (k - -l) * g' (-l)) +
        4 * C ^ 2 * B * D.h N ^ (2 * Mx) := by
    intro l hl
    obtain ⟨h1, h2⟩ := H N hhN k hk l hl
    have r1 := sq_le_of_div_sqrt_le (hv k hk) (hv l hl) (norm_nonneg _) h1
    have r2 := sq_le_of_div_sqrt_le (hv k hk) (hv l hl) (norm_nonneg _) h2
    have eK1 : ((1 + ‖freqPt D.L k - freqPt D.L l‖) ^ (-Mx)) ^ 2 = K (k - l) := by
      have e0 : freqPt D.L k - freqPt D.L l = latticePt d a (k - l) := latticePt_sub' _ _ _
      rw [e0, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      simp only [K]; congr 1; push_cast; ring
    have eK2 : ((1 + ‖freqPt D.L k + freqPt D.L l‖) ^ (-Mx)) ^ 2 = K (k - -l) := by
      have e0 : freqPt D.L k + freqPt D.L l = latticePt d a (k - -l) := by
        rw [sub_neg_eq_add]; exact latticePt_add' _ _ _
      rw [e0, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      simp only [K]; congr 1; push_cast; ring
    have eh : (D.h N ^ Mx) ^ 2 = D.h N ^ (2 * Mx) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; push_cast; ring_nf
    have hr : rSq (D.S f N) (D.w N) k l ≤ 2 * C ^ 2 * K (k - l) + 2 * C ^ 2 * D.h N ^ (2 * Mx) := by
      refine r1.trans ?_
      rw [← eK1, ← eh]
      nlinarith [sq_nonneg (C * (1 + ‖freqPt D.L k - freqPt D.L l‖) ^ (-Mx) - C * D.h N ^ Mx)]
    have hp : pSq (D.S f N) (D.w N) k l ≤ 2 * C ^ 2 * K (k - -l) + 2 * C ^ 2 * D.h N ^ (2 * Mx) := by
      refine r2.trans ?_
      rw [← eK2, ← eh]
      nlinarith [sq_nonneg (C * (1 + ‖freqPt D.L k + freqPt D.L l‖) ^ (-Mx) - C * D.h N ^ Mx)]
    have he : |epsC (D.S f N) (D.w N) (D.B0 N) (μ 0) l| ≤ g l := (hε N l hl).trans (le_abs_self _)
    have hg'l : g' (-l) = g l := by simp [g']
    rw [hg'l]
    have hgl := hB' l
    have hKl := hK0 (k - l)
    have hKl' := hK0 (k - -l)
    have hhp : 0 ≤ D.h N ^ (2 * Mx) := by positivity
    have hrs0 : 0 ≤ rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l := by
      unfold rSq pSq
      have := hv k hk; have := hv l hl
      positivity
    calc (rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l) * |epsC (D.S f N) (D.w N) (D.B0 N) (μ 0) l|
        ≤ (2 * C ^ 2 * K (k - l) + 2 * C ^ 2 * K (k - -l) + 4 * C ^ 2 * D.h N ^ (2 * Mx)) * g l := by
          have hsum' : rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l ≤
              2 * C ^ 2 * K (k - l) + 2 * C ^ 2 * K (k - -l) + 4 * C ^ 2 * D.h N ^ (2 * Mx) := by
            linarith
          exact mul_le_mul hsum' he (abs_nonneg _) (by positivity)
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hgl (mul_nonneg (sq_nonneg C) hhp)
          nlinarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at hsum
  -- the three pieces
  have s1 : ∑ l ∈ D.K N, K (k - l) * g l ≤ ∑' l, K (k - l) * g l :=
    (summable_conv hK0 hK hg0 hB' k).sum_le_tsum _ fun l _ => mul_nonneg (hK0 _) (hg0 l)
  have s2 : ∑ l ∈ D.K N, K (k - -l) * g' (-l) ≤ ∑' l, K (k - l) * g' l := by
    rw [← Finset.sum_image (f := fun q => K (k - q) * g' q) (g := fun l => -l)
      (fun x _ y _ hxy => neg_injective hxy)]
    exact (summable_conv hK0 hK hg'0 hB'' k).sum_le_tsum _ fun l _ => mul_nonneg (hK0 _) (hg'0 l)
  have s3 : ((D.K N).card : ℝ) * (4 * C ^ 2 * B * D.h N ^ (2 * Mx)) ≤ A * ‖freqPt D.L k‖ ^ (-Mx) := by
    have hcard := M.card_K_mul_le hh1
    have hk0 := M.norm_freq_pos hk
    have hkh : D.h N ≤ D.c * π / ‖freqPt D.L k‖ := by
      rw [le_div_iff₀ hk0]
      have := M.norm_freq_le hk
      rw [le_div_iff₀ hh] at this
      linarith
    have hpow : D.h N ^ Mx ≤ (D.c * π) ^ Mx * ‖freqPt D.L k‖ ^ (-Mx) := by
      rw [Real.rpow_neg hk0.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hk0.le]
      exact Real.rpow_le_rpow hh.le hkh hMx
    have e2 : D.h N ^ (2 * Mx) = D.h N ^ Mx * D.h N ^ Mx := by
      rw [← Real.rpow_add hh]; ring_nf
    have hcard' : ((D.K N).card : ℝ) * D.h N ^ Mx ≤ (D.c * D.L + 1) ^ d := hcard
    rw [e2]
    have hhM : 0 ≤ D.h N ^ Mx := by positivity
    calc ((D.K N).card : ℝ) * (4 * C ^ 2 * B * (D.h N ^ Mx * D.h N ^ Mx))
        = (4 * C ^ 2 * B) * (((D.K N).card : ℝ) * D.h N ^ Mx) * D.h N ^ Mx := by ring
      _ ≤ (4 * C ^ 2 * B) * (D.c * D.L + 1) ^ d * ((D.c * π) ^ Mx * ‖freqPt D.L k‖ ^ (-Mx)) := by
          gcongr
      _ = A * ‖freqPt D.L k‖ ^ (-Mx) := by simp only [A]; ring
  show Sm N k ≤ η₂ k
  simp only [η₂]
  have hC2 : 0 ≤ 2 * C ^ 2 := by positivity
  have := hE0 k
  calc Sm N k ≤ _ := hsum
    _ ≤ 2 * C ^ 2 * ∑' l, K (k - l) * g l + 2 * C ^ 2 * ∑' l, K (k - l) * g' l +
        A * ‖freqPt D.L k‖ ^ (-Mx) := by
        gcongr
    _ ≤ _ := by linarith

end Microergodic.GridModelPaper

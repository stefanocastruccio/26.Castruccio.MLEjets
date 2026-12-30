import GaussianLean.Tapers.PVecClose
import GaussianLean.Tapers.GramUniform

/-!
# `lem:tv-close` for the LPR test vectors `p_k = 𝓜(χe^{-i⟨k,·⟩})` in `L²(f)`

For (W1)–(W4) weights and a finite set `S` of lattice frequencies `k = (2π/L)n`, assume the `gd-lem:close`(b)
bound `∫ f |𝓜g − 𝓕g|² ≤ ε² ∑_{n∈S}|c_n|²` for every combination `g = χ∑ c_n e^{-i⟨k_n,·⟩}/‖q_n‖` (this is the
shape `close_b_tv` produces) and the model Gram bound `‖∑ c_k q_k/‖q_k‖‖ ≤ √γ|c|` (`norm_sum_nrmz_qVec_le`).

* `norm_sum_pVec_sub_qVec_le`: `‖∑_{n∈S} c_n (p_n − q_n)/‖q_n‖‖ ≤ ε|c|` (from `norm_sum_pVec_sub_qVec_sq`);
* `sum_dite_smul`: re-indexing a `Finset` sum as a sum over the subtype `↥S`;
* `pVec_epsU`: with `0 ≤ ε ≤ 1/4`, every `p_n ≠ 0`, `‖p_n/‖p_n‖‖ = 1`, and
  `‖∑ c_i (p_i/‖p_i‖ − q_i/‖q_i‖)‖ ≤ 2(1+√γ)ε|c|` (`ModelClose.epsU_le`; `‖p_n − q_n‖ ≤ ε‖q_n‖` is the case
  `c = δ_n`);
* `pVec_close_coords`: the same with `p_i/‖p_i‖ = ∑_j a_i(j) [e^{i⟨t_j,·⟩}]` (`pVec_eq_sum_wave`), i.e. items (1)
  and (2) of `constr2HypC_of_L2`, with `ε_U = 2(1+√γ)ε`.
-/

open MeasureTheory GaussianLean.WeightedL2
open scoped ComplexConjugate InnerProductSpace

namespace GaussianLean.Taper

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A `Finset` sum of `c' n • F n`, with `c'` the extension by zero of `c : ↥S → 𝕜`, is the subtype sum. -/
lemma sum_dite_smul {α M : Type*} [DecidableEq α] [AddCommMonoid M] {R : Type*} [Semiring R] [Module R M] (S : Finset α)
    (c : ↥S → R) (F : α → M) :
    ∑ n ∈ S, (if h : n ∈ S then c ⟨n, h⟩ else 0) • F n = ∑ i : ↥S, c i • F i := by
  rw [← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.2]

lemma sum_dite_norm_sq {α : Type*} [DecidableEq α] (S : Finset α) (c : ↥S → ℂ) :
    ∑ n ∈ S, ‖(if h : n ∈ S then c ⟨n, h⟩ else 0)‖ ^ 2 = ∑ i : ↥S, ‖c i‖ ^ 2 := by
  rw [← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.2]

/-- **`gd-lem:close`(b) as a norm bound in `L²(f)`.** -/
theorem norm_sum_pVec_sub_qVec_le {ι : Type*} [Fintype ι] {t : ι → E} {u : ι → E → ℝ} {K₁ : Set E}
    {h CW κ : ℝ} {m : ℕ} (hW : IsLPRWeights t u K₁ h CW κ m) {f : E → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio f Cf Mf) (hfi : Integrable f) {χ : E → ℝ} (hχ : IsTaper χ)
    (hK₁ : ∀ x, x ∉ K₁ → χ x = 0) (L : ℝ) (S : Finset (Fin d → ℤ)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hb : ∀ c : (Fin d → ℤ) → ℂ, ∫⁻ ω, ENNReal.ofReal (f ω) *
        ‖lprM t u (tvComb χ L S (tvCoef f χ L c)) ω - angFT (tvComb χ L S (tvCoef f χ L c)) ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (ε ^ 2 * ∑ n ∈ S, ‖c n‖ ^ 2))
    (c : (Fin d → ℤ) → ℂ) :
    ‖∑ n ∈ S, c n • (((‖qVec f χ (lat L n)‖ : ℂ))⁻¹ •
        (pVec f χ t u (lat L n) - qVec f χ (lat L n)))‖ ≤ ε * Real.sqrt (∑ n ∈ S, ‖c n‖ ^ 2) := by
  have h1 := (norm_sum_pVec_sub_qVec_sq hW hf hfi hχ hK₁ L S c).trans_le (hb c)
  have hS : 0 ≤ ∑ n ∈ S, ‖c n‖ ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hS)] at h1
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε0, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt h1

/-- **`lem:tv-close` for the LPR vectors**: unit norm and `ε_U ≤ 2(1+√γ)ε`. -/
theorem pVec_epsU {ι : Type*} [Fintype ι] {t : ι → E} {u : ι → E → ℝ} {K₁ : Set E}
    {h CW κ : ℝ} {m : ℕ} (hW : IsLPRWeights t u K₁ h CW κ m) {f : E → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio f Cf Mf) (hfi : Integrable f) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (hK₁ : ∀ x, x ∉ K₁ → χ x = 0) (L : ℝ) (S : Finset (Fin d → ℤ)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    (hb : ∀ c : (Fin d → ℤ) → ℂ, ∫⁻ ω, ENNReal.ofReal (f ω) *
        ‖lprM t u (tvComb χ L S (tvCoef f χ L c)) ω - angFT (tvComb χ L S (tvCoef f χ L c)) ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (ε ^ 2 * ∑ n ∈ S, ‖c n‖ ^ 2))
    {γ : ℝ} (hγ : 0 ≤ γ) (hG : ∀ c : (Fin d → ℤ) → ℂ,
      ‖∑ k ∈ S, c k • GaussianLean.ModelClose.nrmz ℂ (qVec f χ (lat L k))‖ ≤
        Real.sqrt γ * Real.sqrt (∑ n ∈ S, ‖c n‖ ^ 2)) :
    (∀ i : ↥S, pVec f χ t u (lat L i.1) ≠ 0) ∧
    (∀ i : ↥S, ‖GaussianLean.ModelClose.nrmz ℂ (pVec f χ t u (lat L i.1))‖ = 1) ∧
    ∀ c : ↥S → ℂ, ‖∑ i, c i • (GaussianLean.ModelClose.nrmz ℂ (pVec f χ t u (lat L i.1)) -
        GaussianLean.ModelClose.nrmz ℂ (qVec f χ (lat L i.1)))‖ ≤
      2 * (1 + Real.sqrt γ) * ε * GaussianLean.ModelClose.l2 c := by
  set P : ↥S → Lp ℂ 2 (wμ volume f) := fun i => pVec f χ t u (lat L i.1)
  set Q : ↥S → Lp ℂ 2 (wμ volume f) := fun i => qVec f χ (lat L i.1)
  obtain ⟨c₀, hc₀, hlow⟩ := qnorm_ge hf hχ.cplx (by obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩)
  have hQpos : ∀ i, 0 < ‖Q i‖ := fun i => by
    simp only [Q]
    rw [TaperGrid.norm_qVec hf hfi hχ]
    exact Real.sqrt_pos.2 (lt_of_lt_of_le (mul_pos hc₀ (hf.pos _)) (hlow _))
  have hQ : ∀ i, Q i ≠ 0 := fun i => norm_pos_iff.1 (hQpos i)
  have hgram : ∀ c : ↥S → ℂ, ‖∑ i, c i • (((‖Q i‖ : ℂ))⁻¹ • (P i - Q i))‖ ≤
      ε * GaussianLean.ModelClose.l2 c := fun c => by
    have := norm_sum_pVec_sub_qVec_le hW hf hfi hχ hK₁ L S hε0 hb
      (fun n => if h : n ∈ S then c ⟨n, h⟩ else 0)
    rw [sum_dite_smul S c (fun n => ((‖qVec f χ (lat L n)‖ : ℂ))⁻¹ •
      (pVec f χ t u (lat L n) - qVec f χ (lat L n))), sum_dite_norm_sq] at this
    exact this
  have hGt : ∀ c : ↥S → ℂ, ‖∑ i, c i • GaussianLean.ModelClose.nrmz ℂ (Q i)‖ ≤
      Real.sqrt γ * GaussianLean.ModelClose.l2 c := fun c => by
    have := hG (fun n => if h : n ∈ S then c ⟨n, h⟩ else 0)
    rw [sum_dite_smul S c (fun n => GaussianLean.ModelClose.nrmz ℂ (qVec f χ (lat L n))),
      sum_dite_norm_sq] at this
    exact this
  have hPQ : ∀ i, ‖P i - Q i‖ ≤ ε * ‖Q i‖ := fun i => by
    have h1 := hgram (Pi.single i 1)
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)] at h1
    have hl : GaussianLean.ModelClose.l2 (Pi.single i (1 : ℂ)) = 1 := by
      unfold GaussianLean.ModelClose.l2
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
      simp
    rw [hl, mul_one, Pi.single_eq_same, one_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm] at h1
    rwa [inv_mul_le_iff₀ (hQpos i), mul_comm] at h1
  have hP : ∀ i, P i ≠ 0 := fun i hPi => by
    have h1 := hPQ i
    rw [hPi, zero_sub, norm_neg] at h1
    nlinarith [hQpos i]
  exact ⟨hP, fun i => GaussianLean.ModelClose.norm_nrmz (hP i),
    GaussianLean.ModelClose.epsU_le hQ hε0 hε hPQ hgram hγ hGt⟩

/-- The normalized LPR coefficients `a_j(χe^{-i⟨k,·⟩})/‖p_k‖_{L²(f)}`. -/
noncomputable def pCoef {ι : Type*} [Fintype ι] (f χ : E → ℝ) (t : ι → E) (u : ι → E → ℝ) (k : E) (j : ι) : ℂ :=
  ((‖pVec f χ t u k‖ : ℂ))⁻¹ * lprCoef u (modul k (cplx χ)) j

/-- Pointwise: `∑_j pCoef_j e^{i⟨t_j,ω⟩} = 𝓜(χe^{-i⟨k,·⟩})(ω)/‖p_k‖`. -/
lemma sum_pCoef_wave {ι : Type*} [Fintype ι] (f χ : E → ℝ) (t : ι → E) (u : ι → E → ℝ) (k ω : E) :
    ∑ j, pCoef f χ t u k j * Christoffel.wave (t j) ω =
      (‖pVec f χ t u k‖)⁻¹ • lprM t u (modul k (cplx χ)) ω := by
  rw [lprM, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pCoef, Christoffel.wave, Complex.real_smul, Complex.ofReal_inv]
  ring

lemma sum_pCoef_vec {ι : Type*} [Fintype ι] {f : E → ℝ} (hfi : Integrable f) (χ : E → ℝ) (t : ι → E)
    (u : ι → E → ℝ) (k : E) :
    ∑ j, pCoef f χ t u k j • vec volume f (Christoffel.wave (t j)) =
      GaussianLean.ModelClose.nrmz ℂ (pVec f χ t u k) := by
  rw [GaussianLean.ModelClose.nrmz]
  nth_rewrite 2 [pVec_eq_sum_wave hfi χ t u]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [pCoef, smul_smul]; rfl

/-- A unit vector `∑_j a_j[e^{i⟨t_j,·⟩}]` of `L²(f)` has `∫ f |∑_j a_j e^{i⟨t_j,·⟩}|² = 1`. -/
lemma integral_norm_sq_wave_sum {ι : Type*} [Fintype ι] {f : E → ℝ} (hfm : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    (hfi : Integrable f) (t : ι → E) (a : ι → ℂ)
    (h1 : ‖∑ j, a j • vec volume f (Christoffel.wave (t j))‖ = 1) :
    ∫ ω, f ω * ‖∑ j, a j * Christoffel.wave (t j) ω‖ ^ 2 = 1 := by
  have hm : ∀ j, MemLp (Christoffel.wave (t j)) 2 (wμ volume f) := fun j => WaveCoords.memLp_wave hfi (t j)
  have hM : MemLp (fun ω => ∑ j, a j * Christoffel.wave (t j) ω) 2 (wμ volume f) :=
    memLp_finsetSum Finset.univ fun j _ => (hm j).const_mul (a j)
  rw [← vec_sum_const_mul _ a hm] at h1
  have hi := inner_vec hfm hf0 hM hM
  rw [inner_self_eq_norm_sq_to_K, h1] at hi
  have he : (fun ω => ((f ω : ℝ) : ℂ) * (conj (∑ j, a j * Christoffel.wave (t j) ω) *
      ∑ j, a j * Christoffel.wave (t j) ω)) =
      fun ω => ((f ω * ‖∑ j, a j * Christoffel.wave (t j) ω‖ ^ 2 : ℝ) : ℂ) := by
    funext ω
    rw [Complex.conj_mul', Complex.ofReal_mul]; push_cast; ring
  rw [he, integral_complex_ofReal] at hi
  have h2 := congrArg Complex.re hi
  simp only [RCLike.ofReal_one, one_pow, Complex.one_re, Complex.ofReal_re] at h2
  exact h2.symm

/-- **Items (1)–(2) of `constr2HypC_of_L2` for the LPR vectors**: coefficients `pCoef = a_j(g_i)/‖p_i‖`
(`lprCoef`, `g_i = χe^{-i⟨k_i,·⟩}`) with `‖∑_j a_i(j)[e^{i⟨t_j,·⟩}]‖ = 1` and
`‖∑ c_i(∑_j a_i(j)[e^{i⟨t_j,·⟩}] − q_i/‖q_i‖)‖² ≤ (2(1+√γ)ε)²∑|c_i|²`. -/
theorem pVec_close_coords {ι : Type*} [Fintype ι] {t : ι → E} {u : ι → E → ℝ} {K₁ : Set E}
    {h CW κ : ℝ} {m : ℕ} (hW : IsLPRWeights t u K₁ h CW κ m) {f : E → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio f Cf Mf) (hfi : Integrable f) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (hK₁ : ∀ x, x ∉ K₁ → χ x = 0) (L : ℝ) (S : Finset (Fin d → ℤ)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    (hb : ∀ c : (Fin d → ℤ) → ℂ, ∫⁻ ω, ENNReal.ofReal (f ω) *
        ‖lprM t u (tvComb χ L S (tvCoef f χ L c)) ω - angFT (tvComb χ L S (tvCoef f χ L c)) ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (ε ^ 2 * ∑ n ∈ S, ‖c n‖ ^ 2))
    {γ : ℝ} (hγ : 0 ≤ γ) (hG : ∀ c : (Fin d → ℤ) → ℂ,
      ‖∑ k ∈ S, c k • GaussianLean.ModelClose.nrmz ℂ (qVec f χ (lat L k))‖ ≤
        Real.sqrt γ * Real.sqrt (∑ n ∈ S, ‖c n‖ ^ 2)) :
    (∀ i : ↥S, pVec f χ t u (lat L i.1) ≠ 0) ∧
    (∀ i : ↥S, ‖∑ j, pCoef f χ t u (lat L i.1) j • vec volume f (Christoffel.wave (t j))‖ = 1) ∧
      ∀ c : ↥S → ℂ, ‖∑ i, c i • ((∑ j, pCoef f χ t u (lat L i.1) j • vec volume f (Christoffel.wave (t j))) -
          GaussianLean.ModelClose.nrmz ℂ (qVec f χ (lat L i.1)))‖ ^ 2 ≤
        (2 * (1 + Real.sqrt γ) * ε) ^ 2 * ∑ i, ‖c i‖ ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := pVec_epsU hW hf hfi hχ hne hK₁ L S hε0 hε hb hγ hG
  refine ⟨h0, fun i => by rw [sum_pCoef_vec hfi]; exact h1 i, fun c => ?_⟩
  simp_rw [sum_pCoef_vec hfi]
  have h3 := h2 c
  have hn : 0 ≤ ‖∑ i, c i • (GaussianLean.ModelClose.nrmz ℂ (pVec f χ t u (lat L i.1)) -
      GaussianLean.ModelClose.nrmz ℂ (qVec f χ (lat L i.1)))‖ := norm_nonneg _
  have hl : GaussianLean.ModelClose.l2 c ^ 2 = ∑ i, ‖c i‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  calc _ ≤ (2 * (1 + Real.sqrt γ) * ε * GaussianLean.ModelClose.l2 c) ^ 2 := pow_le_pow_left₀ hn h3 2
    _ = _ := by rw [mul_pow, hl]

end GaussianLean.Taper

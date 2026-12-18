import MLEJets.NlSparseNoise
import MLEJets.QuCloseTV
import GaussianLean.Tapers.SparseGram
import GaussianLean.Tapers.CloseCoefficients
import GaussianLean.Tapers.WeightedL2

/-!
# `lem:nlsparse`: `A^ε ≥ 0` and the signal matrices (route 3)

Notation as in `MLEJets/NlSparseNoise.lean` and `GaussianLean/Tapers/SparseGram.lean`: `χ` a nonzero taper,
`G = 𝓕χ`, `N₂ = ∫|G|² = (2π)^d‖χ‖₂² = 2κ`, `q_k = G(· - k)`, `p_k = 𝓜(χe^{-i⟨k,·⟩})` (local polynomial
reproduction), all in `L²(g)`, here an abstract complex Hilbert space `H` with vectors `Q k`, `P k` and the
realisation `⟪Q k, Q l⟫ = ⟨q_k,q_l⟩_g = qinner g G k l`. Frequencies are `k_n = (2π/L)n`, `n ∈ S ⊂ ℤ^d`
(`lat L n`), with `-S` the reflected set. The normalised signal matrices are
`Ĉ_{nm} = ⟪p̃_n, p̃_m⟫`, `P̂_{nm} = ⟪p̃_n, p̃'_m⟫` with `p̃_n = P(k_n)/(N₂g(k_n))^{1/2}`,
`p̃'_n = P(-k_n)/(N₂g(k_n))^{1/2}` (`Ĉ = C/(2κ{g(k)g(l)}^{1/2})` and `P̂` of `eq:far-real`, in the convention
`⟪x,y⟫` conjugate-linear in `x`, i.e. up to transposition).

* `nlsparse_Aeps_nonneg`: **`A^ε ≥ 0`**: the real covariance `realCov(N, N')` of the normalised noise matrices of
  `nlsparse_noise` is positive semidefinite when `a(·)` commutes with conjugation (`u_t` real), by
  `realCov_inner_posSemidef`.
* `nlsparse_signal`: **signal part of `lem:nlsparse`(a),(b)**: if the synthesis distance of the `p` from the `q`
  (normalised by the exact `‖q_k‖`) is `≤ η` at `±k`, the frequencies have modulus `≥ K₀ ≥ 2R'`, and the separated
  lattice sums are `≤ ρ` (covariance, `l ≠ k`) and `≤ ρ'` (pseudo-covariance, `k + l`), then with
  `e = taperErr` (`gd-lem:taperc`(1) with rate: `C(R'/K₀ + τ_{R'})`), `e_C = e + C(1+e)ρ`, `e_P = C(1+e)ρ'`,
  `η̃ = (1+e)^{1/2}η` and `δ = 2(1+e_C)^{1/2}η̃ + η̃²`:
  `‖Ĉ - I‖ ≤ e_C + δ`, `‖P̂‖ ≤ e_P + δ`, `‖N(Ĉ,P̂) - I‖ ≤ e_C + e_P + 2δ` (`far-H2`, signal part). The proof is the
  paper's: `gd-lem:taperc` on the sparse set (`taper_sparse_gram`) and first-order perturbation in
  `‖p_k - q_k‖_g/‖q_k‖_g` (`gram_perturb_signal`).
* `nlsparse_b_eta`: the synthesis distance `η` in (b): under the realisation of the `L²(g)` norm (`hreal`),
  `η² ≤ K ε^{2b}` from `lem:quclose`(b) (`lem_quclose_b_tv`).

The concrete `L²(g)`, the synthesis distance for (a) (`close_b_tv`) and the rates are in `MLEJets/NlSparseRates.lean`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Taper

open MeasureTheory GaussianLean.TaperGrid
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma emi_neg_conj (m x : E) : emi (-m) x = conj (emi m x) := by
  unfold emi
  rw [← Complex.exp_conj]
  congr 1
  simp [inner_neg_right]

/-- **`A^ε ≥ 0`** (`far-H2`), for the normalised noise matrices of `nlsparse_noise`, when the coefficient map commutes
with conjugation (`a_t(\bar g) = \overline{a_t(g)}`, true as the weights `u_t` are real). -/
theorem nlsparse_Aeps_nonneg {T : Type*} [Fintype T] (L : ℝ)
    (A : (E → ℂ) →ₗ[ℂ] EuclideanSpace ℂ T)
    (hA : ∀ (g : E → ℂ) (j : T), A (fun x => conj (g x)) j = conj (A g j))
    (χ : E → ℝ) (S : Finset (Fin d → ℤ)) (f : E → ℝ) :
    let w : S → EuclideanSpace ℂ T := fun k =>
      ((1 / Real.sqrt (f (lat L k)) : ℝ) : ℂ) • A (fun x => (χ x : ℂ) * emi (lat L k) x)
    let w' : S → EuclideanSpace ℂ T := fun k =>
      ((1 / Real.sqrt (f (lat L k)) : ℝ) : ℂ) • A (fun x => (χ x : ℂ) * emi (lat L (-(k : Fin d → ℤ))) x)
    (GaussianLean.realCov (Matrix.of fun k l => ⟪w k, w l⟫_ℂ : Matrix S S ℂ)
      (Matrix.of fun k l => ⟪w k, w' l⟫_ℂ)).PosSemidef := by
  intro w w'
  refine GaussianLean.realCov_inner_posSemidef w w' fun l j => ?_
  have e : (fun x => (χ x : ℂ) * emi (lat L (-(l : Fin d → ℤ))) x) =
      fun x => conj ((χ x : ℂ) * emi (lat L l) x) := by
    funext x
    rw [lat_neg, emi_neg_conj, map_mul, Complex.conj_ofReal]
  simp only [w, w', PiLp.smul_apply, smul_eq_mul]
  rw [e, hA, map_mul, Complex.conj_ofReal]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Coefficient rescaling: `|(c_k r_k)_k| ≤ B|c|` if `|r_k| ≤ B`. -/
lemma norm_toLp_mul_le {K : Type*} [Fintype K] (c : K → ℂ) (r : K → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ k, |r k| ≤ B) :
    ‖(WithLp.toLp 2 (fun k => c k * (r k : ℂ)) : EuclideanSpace ℂ K)‖ ≤
      B * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ K)‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hB, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  rw [mul_comm]
  gcongr
  · exact hr k

set_option maxHeartbeats 1000000 in
/-- **`lem:nlsparse`, signal part** (`far-H2` for `A[g]`), given the synthesis distance `η` of the `p` from the `q`;
`C` is uniform over the class `𝒢` (it depends on `χ, C_f, M_f, M` only and is chosen before `g`). -/
theorem nlsparse_signal_unif {Cf Mf Cg : ℝ} (hCf : 0 < Cf) {χ : E → ℝ} (hχ : IsTaper χ)
    (hne : ∃ x, χ x ≠ 0) {a : ℝ} (ha : Mf ≤ a) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ g : E → ℝ, DensityRatio g Cf Mf → LogGrad g Cg → (∀ ω, g (-ω) = g ω) →
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (L : ℝ) (S : Finset (Fin d → ℤ)) (Q P : E → H),
      (∀ k l, ⟪Q k, Q l⟫_ℂ = qinner g (angFT (cplx χ)) k l) →
      ∀ {R K₀ ρ ρ' η : ℝ}, 0 ≤ R → 2 * R ≤ K₀ → 0 < K₀ → 0 ≤ ρ → 0 ≤ ρ' → 0 ≤ η →
      (∀ n ∈ S, K₀ ≤ ‖lat L n‖) →
      (∀ n : S, ∑ m ∈ Finset.univ.erase n, (1 + ‖lat L (n : Fin d → ℤ) - lat L (m : Fin d → ℤ)‖) ^ (-M) ≤ ρ) →
      (∀ n : S, ∑ m : S, (1 + ‖lat L (n : Fin d → ℤ) + lat L (m : Fin d → ℤ)‖) ^ (-M) ≤ ρ') →
      (∀ c : S → ℂ, ‖∑ n, c n • (((1 / Real.sqrt (qnorm g (angFT (cplx χ)) (lat L n)) : ℝ) : ℂ) •
          (P (lat L n) - Q (lat L n)))‖ ≤ η * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖) →
      (∀ c : S → ℂ, ‖∑ n, c n • (((1 / Real.sqrt (qnorm g (angFT (cplx χ)) (-lat L n)) : ℝ) : ℂ) •
          (P (-lat L n) - Q (-lat L n)))‖ ≤ η * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖) →
      let e := taperErr χ Cf Cg a R K₀
      let eC := e + C * (1 + e) * ρ
      let eP := C * (1 + e) * ρ'
      let η' := Real.sqrt (1 + e) * η
      let δ := 2 * Real.sqrt (1 + eC) * η' + η' ^ 2
      let p : S → H := fun n => ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • P (lat L n)
      let p' : S → H := fun n => ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • P (-lat L n)
      ‖(Matrix.of fun n m => ⟪p n, p m⟫_ℂ : Matrix S S ℂ) - 1‖ ≤ eC + δ ∧
        ‖(Matrix.of fun n m => ⟪p n, p' m⟫_ℂ : Matrix S S ℂ)‖ ≤ eP + δ ∧
        ‖GaussianLean.realCov (Matrix.of fun n m => ⟪p n, p m⟫_ℂ : Matrix S S ℂ)
            (Matrix.of fun n m => ⟪p n, p' m⟫_ℂ) - 1‖ ≤ eC + eP + 2 * δ := by
  obtain ⟨C, hC, hgram'⟩ := taper_sparse_gram_unif (Cg := Cg) hCf hχ hne ha M hM
  refine ⟨C, hC, fun g hf hg hev {H} _ _ L S Q P hQ R K₀ ρ ρ' η hR hRK hK₀ hρ hρ' hη hS hrow hrow' hPQ hPQ' => ?_⟩
  intro e eC eP η' δ p p'
  have hN := tN2_pos hχ hne
  have hrel := qnorm_rel_le hf hg hχ hne ha hR hRK hK₀
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  obtain ⟨c0, hc0, hlow⟩ := qnorm_ge hf hχ.cplx hne'
  set G := angFT (cplx χ)
  set pts : S → E := fun n => lat L (n : Fin d → ℤ)
  have hpts : ∀ n, K₀ ≤ ‖pts n‖ := fun n => hS n n.2
  have hpts' : ∀ n, K₀ ≤ ‖-pts n‖ := fun n => by rw [norm_neg]; exact hpts n
  have he : 0 ≤ e := by
    have := hf.one_le_Cf
    have := hg.Cg_nonneg
    have := tauR_nonneg G a (-1)
    have := tauR_nonneg G a R
    simp only [e, taperErr]
    positivity
  -- the Gram bounds for the ideal vectors
  obtain ⟨h1, h2⟩ := hgram' g hf hg pts (fun n => -pts n) hR hRK hK₀ hρ hρ' hpts hpts' hrow
    (fun n => by simpa only [sub_neg_eq_add] using hrow' n)
    (fun n m => by simp only [sub_neg_eq_add]; rw [add_comm])
  obtain ⟨h3, -⟩ := hgram' g hf hg (fun n => -pts n) pts hR hRK hK₀ hρ hρ' hpts' hpts
    (fun n => by simpa only [neg_sub_neg, norm_sub_rev] using hrow n)
    (fun n => by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_)) (hrow' n)
      rw [← norm_neg]; congr 3; abel)
    (fun n m => by rw [← norm_neg, ← norm_neg (-pts m - pts n)]; congr 1; abel)
  -- the normalised ideal vectors
  set w : S → ℝ := fun n => Real.sqrt (tN2 χ * g (pts n))
  have hw : ∀ n, 0 < w n := fun n => Real.sqrt_pos.mpr (mul_pos hN (hf.pos _))
  set q : S → H := fun n => ((1 / w n : ℝ) : ℂ) • Q (pts n)
  set q' : S → H := fun n => ((1 / w n : ℝ) : ℂ) • Q (-pts n)
  have hgN : ∀ (k l : E) (n m : S), g k = g (pts n) → g l = g (pts m) →
      ⟪((1 / w n : ℝ) : ℂ) • Q k, ((1 / w m : ℝ) : ℂ) • Q l⟫_ℂ = gramN g χ k l := by
    intro k l n m hk hl
    rw [inner_smul_left, inner_smul_right, hQ, gramN, Complex.conj_ofReal, hk, hl,
      Real.sqrt_mul (mul_pos hN (hf.pos _)).le]
    simp only [w]
    push_cast
    field_simp
    rfl
  have eq1 : (Matrix.of fun n m => ⟪q n, q m⟫_ℂ : Matrix S S ℂ) =
      Matrix.of fun n m => gramN g χ (pts n) (pts m) := by
    ext n m; exact hgN _ _ n m rfl rfl
  have eq2 : (Matrix.of fun n m => ⟪q' n, q' m⟫_ℂ : Matrix S S ℂ) =
      Matrix.of fun n m => gramN g χ (-pts n) (-pts m) := by
    ext n m; exact hgN _ _ n m (hev _) (hev _)
  have eq3 : (Matrix.of fun n m => ⟪q n, q' m⟫_ℂ : Matrix S S ℂ) =
      Matrix.of fun n m => gramN g χ (pts n) (-pts m) := by
    ext n m; exact hgN _ _ n m rfl (hev _)
  -- synthesis distance after renormalisation
  have hsynth : ∀ (k : S → E), (∀ n, g (k n) = g (pts n)) → (∀ n, K₀ ≤ ‖k n‖) →
      (∀ c : S → ℂ, ‖∑ n, c n • (((1 / Real.sqrt (qnorm g G (k n)) : ℝ) : ℂ) • (P (k n) - Q (k n)))‖ ≤
        η * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖) →
      ∀ c : S → ℂ, ‖∑ n, c n • (((1 / w n : ℝ) : ℂ) • P (k n) - ((1 / w n : ℝ) : ℂ) • Q (k n))‖ ≤
        η' * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖ := by
    intro k hk hkK hPk c
    set r : S → ℝ := fun n => Real.sqrt (qnorm g G (k n)) / w n
    have hq0 : ∀ n, 0 < Real.sqrt (qnorm g G (k n)) := fun n =>
      Real.sqrt_pos.mpr (lt_of_lt_of_le (mul_pos hc0 (hf.pos _)) (hlow _))
    have hr : ∀ n, |r n| ≤ Real.sqrt (1 + e) := by
      intro n
      rw [abs_of_nonneg (div_nonneg (hq0 n).le (hw n).le), div_le_iff₀ (hw n), ← Real.sqrt_mul
        (by linarith)]
      refine Real.sqrt_le_sqrt ?_
      have := (abs_le.mp (hrel (k n) (hkK n))).2
      rw [hk n] at this
      linarith
    have e1 : ∑ n, c n • (((1 / w n : ℝ) : ℂ) • P (k n) - ((1 / w n : ℝ) : ℂ) • Q (k n)) =
        ∑ n, (c n * (r n : ℂ)) • (((1 / Real.sqrt (qnorm g G (k n)) : ℝ) : ℂ) • (P (k n) - Q (k n))) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← smul_sub, smul_smul, smul_smul, mul_assoc]
      congr 2
      simp only [r]
      have := (hq0 n).ne'
      have := (hw n).ne'
      push_cast
      field_simp
    rw [e1]
    refine (hPk _).trans ?_
    calc η * ‖(WithLp.toLp 2 (fun n => c n * (r n : ℂ)) : EuclideanSpace ℂ S)‖
        ≤ η * (Real.sqrt (1 + e) * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖) :=
          mul_le_mul_of_nonneg_left (norm_toLp_mul_le c r (Real.sqrt_nonneg _) hr) hη
      _ = η' * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖ := by simp only [η']; ring
  have hp : ∀ c : S → ℂ, ‖∑ n, c n • (p n - q n)‖ ≤ η' * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖ :=
    hsynth pts (fun _ => rfl) hpts hPQ
  have hp' : ∀ c : S → ℂ, ‖∑ n, c n • (p' n - q' n)‖ ≤ η' * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖ :=
    hsynth (fun n => -pts n) (fun n => hev _) hpts' hPQ'
  have hη' : 0 ≤ η' := mul_nonneg (Real.sqrt_nonneg _) hη
  rw [← eq1] at h1
  rw [← eq2] at h3
  rw [← eq3] at h2
  exact GaussianLean.gram_perturb_signal p p' q q' hη' h1 h3 h2 hp hp'

universe u in
/-- **`lem:nlsparse`(b), the synthesis distance**: on a quasi-uniform design with `ε = hK`, if the `L²(g)` norm of the
synthesis `∑ c_n(p_n - q_n)/‖q_n‖` is realised by the spectral integral (`hreal`; the identification of `H` with
`L²(g)`), then `lem:quclose`(b) (`lem_quclose_b_tv`) gives the hypothesis of `nlsparse_signal` with
`η = (K' ε^{2b})^{1/2}`, uniformly over the densities with the same constants (`K'` from `lem_quclose_b_tv`). -/
theorem nlsparse_b_eta (CW : ℝ) (m : ℕ) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (a0 : Fin d → ℝ)
    {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {Cr Mr b cf Cf M : ℝ} (hCr : 0 < Cr) (hb : (d : ℝ) < 2 * b) (hbm : 2 * b < 2 * m + 2) (hcf : 0 < cf)
    (hCf : 0 ≤ Cf) (hMs : 2 * b + d ≤ M) (hMd : (d : ℝ) < M) :
    ∃ K' : ℝ, 0 ≤ K' ∧
    ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → (∀ x, x ∉ K₁ → χ x = 0) → 0 < h →
      ∀ {ε : ℝ}, h ≤ ε → ε ≤ 1 / 2 → ∀ (S : Finset (Fin d → ℤ)), (∀ n ∈ S, ‖lat L n‖ ≤ ε / h) →
      ∀ {g : E → ℝ}, DensityRatio g Cr Mr →
      (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * b)) ≤ g ω) → (∀ ω, g ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * b))) →
      ∀ (D : S → H),
      (∀ c : S → ℂ, ENNReal.ofReal (‖∑ n, c n • D n‖ ^ 2) ≤
        ∫⁻ ω, ENNReal.ofReal (g ω) * ‖∑ n ∈ S, tvCoef g χ L (extS S c) n *
            (lprM t u (modul (lat L n) (cplx χ)) ω - angFT (modul (lat L n) (cplx χ)) ω)‖ₑ ^ 2) →
      ∀ c : S → ℂ, ‖∑ n, c n • D n‖ ≤
        Real.sqrt (K' * ε ^ (2 * b)) * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖ := by
  obtain ⟨K', hK', hq⟩ := MLEJets.QuClose.lem_quclose_b_tv.{u} CW m hχ hne a0 hL h1 hsupp hCr hb hbm hcf hCf hMs hMd
  refine ⟨K', hK', fun t u K₁ h κ hW hK₁ hχK hh ε hhε hε S hS g hg hgl hgu D hreal c => ?_⟩
  have hb0 : 0 ≤ ε := by linarith
  have h2 := (hreal c).trans (hq t u K₁ h κ hW hK₁ hχK hh hhε hε S hS (extS S c) hg hgl hgu)
  rw [sum_extS_sq] at h2
  have h3 : ‖∑ n, c n • D n‖ ^ 2 ≤ K' * ε ^ (2 * b) * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖ ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  calc ‖∑ n, c n • D n‖ = Real.sqrt (‖∑ n, c n • D n‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (K' * ε ^ (2 * b) * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖ ^ 2) := Real.sqrt_le_sqrt h3
    _ = _ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

set_option maxHeartbeats 1000000 in
/-- **`lem:nlsparse`, `far-H2` assembled** (route 3), for one density `g` of the class (the constants, hence `C`, being
those of the class, so the bound is uniform over `𝒢`) and the noise normalised by `f₀`:
(i) the signal part `‖Ĉ - I‖ ≤ e_C + δ`, `‖P̂‖ ≤ e_P + δ`, `‖N(Ĉ,P̂) - I‖ ≤ e_C + e_P + 2δ` (`nlsparse_signal`);
(ii) `A^ε ≥ 0` (`nlsparse_Aeps_nonneg`); (iii) `‖N(N,N')‖ ≤ 2L^dB²κ/f_min` (`nlsparse_noise`), i.e. `ε'_n` up to
the factor `s²`. The rates of (a),(b) follow by inserting `η` (`nlsparse_b_eta`, `close_b_tv`) and the taper and
lattice errors. -/
theorem nlsparse_far_H2 {g : E → ℝ} {Cf Mf Cg : ℝ} (hf : DensityRatio g Cf Mf) (hg : LogGrad g Cg)
    (hev : ∀ ω, g (-ω) = g ω) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {a : ℝ} (ha : Mf ≤ a)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ (L : ℝ) (S : Finset (Fin d → ℤ)) (Q P : E → H),
      (∀ k l, ⟪Q k, Q l⟫_ℂ = qinner g (angFT (cplx χ)) k l) →
      ∀ {R K₀ ρ ρ' η : ℝ}, 0 ≤ R → 2 * R ≤ K₀ → 0 < K₀ → 0 ≤ ρ → 0 ≤ ρ' → 0 ≤ η →
      (∀ n ∈ S, K₀ ≤ ‖lat L n‖) →
      (∀ n : S, ∑ m ∈ Finset.univ.erase n, (1 + ‖lat L (n : Fin d → ℤ) - lat L (m : Fin d → ℤ)‖) ^ (-M) ≤ ρ) →
      (∀ n : S, ∑ m : S, (1 + ‖lat L (n : Fin d → ℤ) + lat L (m : Fin d → ℤ)‖) ^ (-M) ≤ ρ') →
      (∀ c : S → ℂ, ‖∑ n, c n • (((1 / Real.sqrt (qnorm g (angFT (cplx χ)) (lat L n)) : ℝ) : ℂ) •
          (P (lat L n) - Q (lat L n)))‖ ≤ η * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖) →
      (∀ c : S → ℂ, ‖∑ n, c n • (((1 / Real.sqrt (qnorm g (angFT (cplx χ)) (-lat L n)) : ℝ) : ℂ) •
          (P (-lat L n) - Q (-lat L n)))‖ ≤ η * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖) →
      ∀ (a0 : Fin d → ℝ) {K1 : Set E} {T : Type*} [Fintype T] (A : (E → ℂ) →ₗ[ℂ] EuclideanSpace ℂ T)
        {κ : ℝ}, 0 < L → 0 ≤ κ →
      (∀ g' : E → ℂ, MemLp g' 2 → Function.support g' ⊆ K1 → ‖A g'‖ ^ 2 ≤ κ * ∫ x, ‖g' x‖ ^ 2) →
      (∀ (g' : E → ℂ) (j : T), A (fun x => conj (g' x)) j = conj (A g' j)) →
      ∀ {B : ℝ}, (∀ x, |χ x| ≤ B) → Function.support χ ⊆ cube a0 L → Function.support χ ⊆ K1 →
      ∀ (f₀ : E → ℝ) {fmin : ℝ}, 0 < fmin → (∀ k ∈ S, fmin ≤ f₀ (lat L k)) →
      let e := taperErr χ Cf Cg a R K₀
      let eC := e + C * (1 + e) * ρ
      let eP := C * (1 + e) * ρ'
      let η' := Real.sqrt (1 + e) * η
      let δ := 2 * Real.sqrt (1 + eC) * η' + η' ^ 2
      let p : S → H := fun n => ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • P (lat L n)
      let p' : S → H := fun n => ((1 / Real.sqrt (tN2 χ * g (lat L n)) : ℝ) : ℂ) • P (-lat L n)
      let w : S → EuclideanSpace ℂ T := fun k =>
        ((1 / Real.sqrt (f₀ (lat L k)) : ℝ) : ℂ) • A (fun x => (χ x : ℂ) * emi (lat L k) x)
      let w' : S → EuclideanSpace ℂ T := fun k =>
        ((1 / Real.sqrt (f₀ (lat L k)) : ℝ) : ℂ) • A (fun x => (χ x : ℂ) * emi (lat L (-(k : Fin d → ℤ))) x)
      ‖GaussianLean.realCov (Matrix.of fun n m => ⟪p n, p m⟫_ℂ : Matrix S S ℂ)
            (Matrix.of fun n m => ⟪p n, p' m⟫_ℂ) - 1‖ ≤ eC + eP + 2 * δ ∧
        (GaussianLean.realCov (Matrix.of fun k l => ⟪w k, w l⟫_ℂ : Matrix S S ℂ)
          (Matrix.of fun k l => ⟪w k, w' l⟫_ℂ)).PosSemidef ∧
        ‖GaussianLean.realCov (Matrix.of fun k l => ⟪w k, w l⟫_ℂ : Matrix S S ℂ)
          (Matrix.of fun k l => ⟪w k, w' l⟫_ℂ)‖ ≤ 2 * (L ^ d * B ^ 2 * κ / fmin) := by
  obtain ⟨C, hC, hsig'⟩ := nlsparse_signal_unif (Cg := Cg) (lt_of_lt_of_le one_pos hf.one_le_Cf) hχ hne
    ha M hM
  have hsig := hsig' g hf hg hev (H := H)
  refine ⟨C, hC, fun L S Q P hQ R K₀ ρ ρ' η hR hRK hK₀ hρ hρ' hη hS hrow hrow' hPQ hPQ' a0 K1 T _ A κ
    hL hκ hW4 hA B hB hQc hK f₀ fmin hfmin hfm => ?_⟩
  exact ⟨(hsig L S Q P hQ hR hRK hK₀ hρ hρ' hη hS hrow hrow' hPQ hPQ').2.2,
    nlsparse_Aeps_nonneg L A hA χ S f₀,
    (nlsparse_noise a0 hL A hκ hW4 hχ.smooth.continuous hB hQc hK S f₀ hfmin hfm).2.2⟩

end GaussianLean.Taper

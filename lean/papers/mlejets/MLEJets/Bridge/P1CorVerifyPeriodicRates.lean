import MLEJets.Bridge.P1CorVerifyPeriodicAssemble

/-!
# `cor:verify`(b), periodic designs, part 39: Plancherel normalisation and the rate reduction

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.465-478).

* **`integral_norm_sq_angFT_cplx`**: `∫‖angFT(χ)‖² = (2π)^d ∫χ²` (Plancherel for the unnormalised transform
  `angFT g ξ = ∫ e^{i⟨x,ξ⟩} g x dx`; confirms `a = A^{-2}(2π)^d Iχ` in `taperCols_info_ge_rel`).
* **`rel_of_T_ge`**: if `T ≥ τ|K|` (`τ > 0`) and `coef·√p ≤ ε·a·√τ`, then `coef·√(p|K|T) ≤ ε·(a·T)`
  (the hypothesis `hrel` of `taperCols_info_ge_rel` from a lower bound on `tr𝔅_m²` over the cell).
* **`taperCols_info_ge_rate`**: `taperCols_info_ge_rel` with `hrel` replaced by these two hypotheses, and the
  numerator normalised by Plancherel: `(1−ε)²(A^{-2}(2π)^d Iχ)²T/sharpG² ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`.
* `trace_re_sq_le`, `trace_whiten`, **`wBlk_trace_sq_le`**: `(Re tr(G'_h[g]G_h[f]⁻¹)(k_m))² ≤ p·Re tr𝔅_m²`
  (lower bound on `tr𝔅_m²` from the score trace).
* `T_ge_card`: `tr𝔅_m² ≥ τ` on `K` ⇒ `T ≥ τ|K|`; **`T_ge_card_of_score`**: same from `pτ ≤ (Re tr G'G⁻¹)²`.
* **`cell_sum_sub_integral_le`**: `|νΣ_k val_k − ∫_{⋃Q_k}F| ≤ δν|K|` when `|val_k − F| ≤ δ` on `Q_k`
  (lattice sum `T_h` vs the cell integral).
* `rel_eps_eventually`: the relative error `coef_n·√p/(a_n√τ_n) → 0` gives eventually `ε_n ≤ ε` for any `ε > 0`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson Matrix Filter Topology
open scoped Real RealInnerProductSpace

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Plancherel for `angFT` of a real taper on `ℝ^d`: `∫‖angFT χ‖² = (2π)^d ∫χ²`. -/
theorem integral_norm_sq_angFT_cplx {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) :
    ∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2 = (2 * Real.pi) ^ d * ∫ x, χ x ^ 2 := by
  rw [integral_norm_sq_angFT hχ.cplx, finrank_euclideanSpace, Fintype.card_fin]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [cplx, Complex.norm_real, sq_abs]

/-- The relative-error hypothesis from a lower bound `T ≥ τ|K|`. -/
lemma rel_of_T_ge {coef a ε τ T k pp : ℝ} (hcoef : 0 ≤ coef) (hp : 0 ≤ pp) (hτ : 0 < τ) (hk : 0 ≤ k)
    (hT : τ * k ≤ T) (hrel : coef * √pp ≤ ε * a * √τ) :
    coef * √(pp * k * T) ≤ ε * (a * T) := by
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  have hsτ : 0 < √τ := Real.sqrt_pos.2 hτ
  have hεa : 0 ≤ ε * a := by
    have : 0 ≤ ε * a * √τ := le_trans (by positivity) hrel
    exact nonneg_of_mul_nonneg_left this hsτ
  have hkT : √τ * √(k * T) ≤ T := by
    rw [← Real.sqrt_mul hτ.le]
    calc √(τ * (k * T)) ≤ √(T * T) := Real.sqrt_le_sqrt (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hT hT0)
      _ = T := Real.sqrt_mul_self hT0
  rw [mul_assoc, Real.sqrt_mul hp, ← mul_assoc]
  calc coef * √pp * √(k * T) ≤ ε * a * √τ * √(k * T) := mul_le_mul_of_nonneg_right hrel (Real.sqrt_nonneg _)
    _ = ε * a * (√τ * √(k * T)) := by ring
    _ ≤ ε * a * T := mul_le_mul_of_nonneg_left hkT hεa
    _ = ε * (a * T) := by ring

omit P in
/-- `(Re tr N)² ≤ p·Re tr(N²)` for Hermitian `N`. -/
lemma trace_re_sq_le {N : Matrix (Fin p) (Fin p) ℂ} (hN : N.IsHermitian) :
    N.trace.re ^ 2 ≤ p * (N * N).trace.re := by
  have h := sum_abs_eig_sq_le hN
  have e : N.trace.re = ∑ i, hN.eigenvalues i := by
    rw [hN.trace_eq_sum_eigenvalues, Complex.re_sum]; simp
  have ha : |N.trace.re| ≤ ∑ i, |hN.eigenvalues i| := by rw [e]; exact Finset.abs_sum_le_sum_abs _ _
  calc N.trace.re ^ 2 = |N.trace.re| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ i, |hN.eigenvalues i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
    _ ≤ _ := h

omit P in
/-- If `S^*GS = 1` then `tr(S^*G'S) = tr(G'G⁻¹)`. -/
lemma trace_whiten {G G' S : Matrix (Fin p) (Fin p) ℂ} (hS : Sᴴ * G * S = 1) :
    (Sᴴ * G' * S).trace = (G' * G⁻¹).trace := by
  have h1 : S * (Sᴴ * G) = 1 := mul_eq_one_comm.1 hS
  have h2 : S * Sᴴ = G⁻¹ :=
    (Matrix.inv_eq_left_inv (by rw [Matrix.mul_assoc]; exact h1)).symm
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, h2]

/-- **Lower bound on `tr𝔅_m²`**: with `S_m^*G_h[f](k_m)S_m = 1`,
`(Re tr(G'_h[g]G_h[f]⁻¹)(k_m))² ≤ p·Re tr(𝔅_m²)`; so `T ≥ τ|K|` with `τ = inf_K (Re tr(G'G⁻¹))²/p`. -/
lemma wBlk_trace_sq_le (h : ℝ) (f g : (Fin d → ℝ) → ℝ) (L : ℝ) (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ)
    (m : Fin d → ℤ) (hS : (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1) :
    ((P.Gp h g (WithLp.ofLp (lat L m)) * (P.Gp h f (WithLp.ofLp (lat L m)))⁻¹).trace.re) ^ 2 ≤
      p * (P.wBlk h g L S m * P.wBlk h g L S m).trace.re := by
  have := trace_re_sq_le (P.wBlk_isHermitian h g L S m)
  rwa [wBlk, trace_whiten hS] at this

/-- A uniform lower bound `tr𝔅_m² ≥ τ` on `K` gives `T = Σ_{m∈K} tr𝔅_m² ≥ τ|K|` (input of `taperCols_info_ge_rate`). -/
lemma T_ge_card (K : Finset (Fin d → ℤ)) (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) {τ : ℝ}
    (hτ : ∀ m ∈ K, τ ≤ (Bm m * Bm m).trace.re) : τ * K.card ≤ ∑ m ∈ K, (Bm m * Bm m).trace.re := by
  have := Finset.card_nsmul_le_sum K (fun m => (Bm m * Bm m).trace.re) τ hτ
  rw [nsmul_eq_mul] at this
  linarith

/-- **`T ≥ τ|K|` from the score trace**: if `p·τ ≤ (Re tr(G'_h[g]G_h[f]⁻¹)(k_m))²` for all `m ∈ K` (and
`S_m^*G_h[f](k_m)S_m = 1`), then `τ|K| ≤ Σ_{m∈K} Re tr(𝔅_m²)` for `𝔅 = wBlk`. -/
lemma T_ge_card_of_score (hp : 0 < p) (h : ℝ) (f g : (Fin d → ℝ) → ℝ) (L : ℝ)
    (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (K : Finset (Fin d → ℤ)) {τ : ℝ}
    (hS : ∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1)
    (hτ : ∀ m ∈ K, p * τ ≤
      ((P.Gp h g (WithLp.ofLp (lat L m)) * (P.Gp h f (WithLp.ofLp (lat L m)))⁻¹).trace.re) ^ 2) :
    τ * K.card ≤ ∑ m ∈ K, (P.wBlk h g L S m * P.wBlk h g L S m).trace.re := by
  refine T_ge_card K _ fun m hm => ?_
  have h1 := (hτ m hm).trans (P.wBlk_trace_sq_le h f g L S m (hS m hm))
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  exact le_of_mul_le_mul_left h1 hp'

/-- **Lattice sum vs cell integral** (Riemann sum, abstract cells): for disjoint measurable cells `Q_k` (`k ∈ K`)
of measure `ν < ∞` with `|val_k − F ω| ≤ δ` on `Q_k`, `|ν Σ_k val_k − ∫_{⋃Q_k} F| ≤ δ·ν|K|`. With
`val_m = Re tr𝔅_m²`, `Q_m` the dual-lattice cells (`ν = (2π/L)^d`) this compares `T_h` with `∫_{cell} tr𝔅²`. -/
theorem cell_sum_sub_integral_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (K : Finset ι)
    (Q : ι → Set α) (hm : ∀ k ∈ K, MeasurableSet (Q k)) (hdisj : Set.PairwiseDisjoint (↑K) Q) {ν : ℝ}
    (hν : ∀ k ∈ K, μ.real (Q k) = ν) (hfin : ∀ k ∈ K, μ (Q k) < ⊤) {F : α → ℝ}
    (hFi : ∀ k ∈ K, IntegrableOn F (Q k) μ) (val : ι → ℝ) {δ : ℝ}
    (hcell : ∀ k ∈ K, ∀ ω ∈ Q k, |val k - F ω| ≤ δ) :
    |ν * ∑ k ∈ K, val k - ∫ ω in ⋃ k ∈ K, Q k, F ω ∂μ| ≤ δ * (ν * K.card) := by
  rw [integral_biUnion_finset K hm hdisj hFi, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hk : ∀ k ∈ K, |ν * val k - ∫ ω in Q k, F ω ∂μ| ≤ δ * ν := by
    intro k hk
    have e : ν * val k - ∫ ω in Q k, F ω ∂μ = ∫ ω in Q k, (val k - F ω) ∂μ := by
      rw [integral_sub (integrableOn_const (hfin k hk).ne) (hFi k hk), setIntegral_const, smul_eq_mul, hν k hk]
    rw [e, ← Real.norm_eq_abs, ← hν k hk]
    have := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := Q k) (f := fun ω => val k - F ω) (C := δ)
      (hfin k hk) (fun ω hω => by rw [Real.norm_eq_abs]; exact hcell k hk ω hω)
    linarith [mul_comm δ (μ.real (Q k))]
  calc |∑ k ∈ K, (ν * val k - ∫ ω in Q k, F ω ∂μ)| ≤ ∑ k ∈ K, |ν * val k - ∫ ω in Q k, F ω ∂μ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ K, δ * ν := Finset.sum_le_sum hk
    _ = δ * (ν * K.card) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- If `coef_n·√p/(a_n·√τ_n) → 0` (`a_n, τ_n > 0`), then for any `ε > 0` eventually `coef_n√p ≤ ε·a_n·√τ_n`. -/
lemma rel_eps_eventually {coef a τ : ℕ → ℝ} {pp : ℝ} (ha : ∀ n, 0 < a n) (hτ : ∀ n, 0 < τ n)
    (hlim : Tendsto (fun n => coef n * √pp / (a n * √(τ n))) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, coef n * √pp ≤ ε * a n * √(τ n) := by
  filter_upwards [hlim.eventually (Iic_mem_nhds hε)] with n hn
  have hpos : 0 < a n * √(τ n) := mul_pos (ha n) (Real.sqrt_pos.2 (hτ n))
  rw [div_le_iff₀ hpos] at hn
  linarith

/-- **`taperCols_info_ge_rel` with the rate hypothesis**: if `T = Σ_{m∈K} tr𝔅_m² ≥ τ|K|` (`τ > 0`) and
`coef·√p ≤ ε·a·√τ` with `a = A^{-2}(2π)^d Iχ` (Plancherel), then `(1−ε)²a²T/sharpG² ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`. -/
theorem taperCols_info_ge_rate {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg) (hgf : ∀ ω, |g ω| ≤ Sg * f ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * f (WithLp.ofLp k))
    (hgi : Integrable g) (hge : ∀ v, g (-v) = g v)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ K : Finset (Fin d → ℤ), (∀ m ∈ K, ‖lat L m‖ ≤ Real.pi / (2 * √(frob P.Bᵀ)) / h) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * Real.pi / h) • P.dual q)‖) →
      ∀ {c : ℝ}, 0 < c → ∀ S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ,
      (∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1) →
      (∀ m ∈ K, ∀ v : Fin p → ℂ,
        c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ v)).re) →
      ∀ {M : ℕ} (e : Fin M ≃ K × Fin p),
      (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
        (fun ω => f (WithLp.ofLp ω))).PosDef →
      ∀ (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (hBm : ∀ m, (Bm m).IsHermitian),
      (∀ m ∈ K, Bm m = (S m)ᴴ * P.Gp h g (WithLp.ofLp (lat L m)) * S m) →
      0 < ∑ m ∈ K, (Bm m * Bm m).trace.re →
      0 < P.sharpG h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c →
      ∀ {ε τ : ℝ}, ε ≤ 1 → 0 < τ → τ * K.card ≤ ∑ m ∈ K, (Bm m * Bm m).trace.re →
      (p / c * P.qKap h r N Cχ * (∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-M') + η)) * √(p : ℝ) ≤
        ε * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * ∫ x, χ x ^ 2)) * √τ →
      (1 - ε) ^ 2 * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * ∫ x, χ x ^ 2)) ^ 2 *
          (∑ m ∈ K, (Bm m * Bm m).trace.re) /
        P.sharpG h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c ^ 2 ≤
      ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω)) *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω))).trace := by
  obtain ⟨C, hC0, H⟩ := P.taperCols_info_ge_rel hf hii hfm hfi hfe hgm hSg hgf hslow hgi hge hχ hne a hL hsupp hB hr
    hrN hc hN hg hCχ hF hFc hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := H η hη
  refine ⟨ρ, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K hK hKρ {c} hc0 S hS hSc {M} e hPD Bm hBm hBmK
    hT hG0 {ε τ} hε hτ hTτ hrel => ?_⟩
  have hPl := integral_norm_sq_angFT_cplx hχ
  rw [← hPl] at hrel ⊢
  have hcoef : 0 ≤ p / c * P.qKap h r N Cχ * (∫ ω, |g ω|) +
      (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-M') + η) := by
    have h1 : 0 ≤ P.qKap h r N Cχ := P.qKap_nonneg hh hCχ
    have h2 : 0 ≤ ∫ ω, |g ω| := integral_nonneg fun _ => abs_nonneg _
    have h3 : 0 ≤ (1 + Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-M') :=
      Real.rpow_nonneg (by positivity) _
    have h4 : 0 ≤ (h ^ d * |P.B.det|)⁻¹ ^ 2 := by positivity
    have h5 : 0 ≤ (p : ℝ) / c := by positivity
    have := mul_nonneg (mul_nonneg h5 h1) h2
    have := mul_nonneg h4 (add_nonneg (mul_nonneg hC0 h3) hη.le)
    linarith
  exact hρ hh hh1 hs hsa rr lam hcov hinj K hK hKρ hc0 S hS hSc e hPD Bm hBm hBmK hT hG0 hε
    (rel_of_T_ge hcoef (Nat.cast_nonneg p) hτ (Nat.cast_nonneg _) hTτ hrel)

end MLEJets.Periodic.PerPattern

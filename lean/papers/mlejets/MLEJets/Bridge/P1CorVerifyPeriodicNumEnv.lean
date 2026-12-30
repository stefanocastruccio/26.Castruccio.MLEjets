import MLEJets.Bridge.P1CorVerifyPeriodicEnvDensity

/-!
# `cor:verify`(b), periodic designs, part 65: the per-block numerator with an error relative to the envelope

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.474-476: "`⟨Sũ_{k,j}, ũ_{k,j'}⟩ = 𝓑'(k)_{jj'} +
O(osc_R) + O(τ'_R)`"). In `trace_blockX_main_sep` the density `f` enters only as the *dominating density* of `g`
(`DensityRatio f`, `|g| ≤ S_gf`, `g` slowly varying relative to `f`, summable aliases), never as the covariance; the
block whitening `S` is arbitrary. Taking for `g = ∂_af₀` the envelope-weighted density `f̃_a = m_af₀`
(`densityRatio_env`, `g0R_slow_env`) and then whitening with `G'_h[f₀](k)` (`G'_h[f̃_a](k) ≤ m_a(k)G'_h[f₀](k)` on the
cell, the aliases being longer) gives the per-block error `A^{-2}(C(1+t)^{-M'} + η)m_a(k)Σ_i|λ_i|`: relative to the
envelope `m_a(k)` (the scale of the signal `𝔅_k ≍ s_a(k)`), where `trace_blockX_main_whiten_sep` (with `f = f₀`) has
`A^{-2}(C(1+t)^{-M'} + η)Σ_i|λ_i|`. This is the first link of the envelope-relative taper bound needed for `γ_a > 0`.

Paper-specific (`P1ScoreFamily`):
* `envD` (`m_af₀` on `Fin d → ℝ`), `envD_le_f0R`, `densityRatio_envD`, `g0R_abs_le_envD`, `g0R_slow_envD`;
* **`quad_Gp_envD_le`**: `G'_h[m_af₀](k) ≤ m_a(k)G'_h[f₀](k)` for `k ∈ C_{h,Λ}`;
* **`trace_blockX_main_env`**: the per-block numerator of the test for `g = ∂_af₀` with the error `∝ m_a(k)`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Matrix GaussianLean GaussianLean.Taper GaussianLean.Poisson MLEJets.Periodic

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The envelope-weighted density `m_af₀` on `Fin d → ℝ`. -/
def envD (a : Fin q) (v : Fin d → ℝ) : ℝ := wN (P.γ a) ‖(WithLp.toLp 2 v : E)‖ * P.f0R v

lemma envD_nonneg (a : Fin q) (v : Fin d → ℝ) : 0 ≤ P.envD a v :=
  mul_nonneg (wN_nonneg _ _) (P.f0R_pos v).le

lemma envD_le_f0R (a : Fin q) (v : Fin d → ℝ) : P.envD a v ≤ P.f0R v :=
  mul_le_of_le_one_left (P.f0R_pos v).le (wN_le_one (P.γ_nonneg a) _)

lemma densityRatio_envD (a : Fin q) :
    DensityRatio (fun x : E => P.envD a (WithLp.ofLp x)) (1 * (P.C0 / P.c0)) (P.γ a + P.s) := by
  have e : (fun x : E => P.envD a (WithLp.ofLp x)) = fun x : E => wN (P.γ a) ‖x‖ * P.f0R (WithLp.ofLp x) := by
    funext x; simp [envD]
  rw [e]; exact P.densityRatio_env a

lemma g0R_abs_le_envD (a : Fin q) (ω : Fin d → ℝ) : |P.g0R a ω| ≤ P.Cℓ * P.envD a ω := by
  have := P.g0R_abs_le_env a (WithLp.toLp 2 ω)
  simpa [envD] using this

lemma g0R_slow_envD
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (hsoscR : ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε * wN (P.γ a) ‖ξ‖) (a : Fin q) :
    ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |P.g0R a (WithLp.ofLp (ζ + k)) - P.g0R a (WithLp.ofLp k)| ≤ ε * P.envD a (WithLp.ofLp k) := by
  intro R ε hε
  obtain ⟨ρ, hρ⟩ := P.g0R_slow_env hslow hsoscR a R ε hε
  exact ⟨ρ, fun k ζ hk hζ => by simpa [envD] using hρ k ζ hk hζ⟩

/-- **`G'_h[m_af₀](k) ≤ m_a(k)G'_h[f₀](k)`** on the Voronoi cell (every alias is at least as long as `k`). -/
theorem quad_Gp_envD_le (Pat : PerPattern d p) {h : ℝ} (hh : 0 < h) (a : Fin q) {k : Fin d → ℝ}
    (hk : k ∈ Pat.cell h) (y : Fin p → ℂ) :
    (star y ⬝ᵥ (Pat.Gp h (P.envD a) k *ᵥ y)).re ≤
      wN (P.γ a) ‖(WithLp.toLp 2 k : E)‖ * (star y ⬝ᵥ (Pat.Gp h P.f0R k *ᵥ y)).re := by
  have hsE : Summable fun l => P.envD a (Pat.als h k l) :=
    Pat.summable_als hh P.s_gt (g := P.envD a) (fun ξ => by
      rw [abs_of_nonneg (P.envD_nonneg a ξ)]
      exact (P.envD_le_f0R a ξ).trans ((le_abs_self _).trans (P.f0R_le ξ))) k
  have hsF := Pat.summable_als hh P.s_gt P.f0R_le k
  rw [Pat.quad_Gp hh.ne' hsE, Pat.quad_Gp hh.ne' hsF, Complex.ofReal_re, Complex.ofReal_re, ← tsum_mul_left]
  have hs1 : Summable fun l => P.envD a (Pat.als h k l) * Complex.normSq (Pat.uq l y) := by
    simpa only [Pat.zq_Dph hh.ne'] using Pat.summable_quad hsE (Pat.Dph h k *ᵥ y)
  have hs2 : Summable fun l => P.f0R (Pat.als h k l) * Complex.normSq (Pat.uq l y) := by
    simpa only [Pat.zq_Dph hh.ne'] using Pat.summable_quad hsF (Pat.Dph h k *ᵥ y)
  refine Summable.tsum_le_tsum (fun l => ?_) hs1 (hs2.mul_left _)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
  unfold envD
  exact mul_le_mul_of_nonneg_right (wN_anti (P.γ_nonneg a) (norm_nonneg _) (Pat.norm_als_ge hk l))
    (P.f0R_pos _).le

/-- **The per-block numerator for `g = ∂_af₀` with an envelope-relative error**: for `k` in the Voronoi cell, `KIn`
blocks with long aliases, a whitening `S^*G'_h[f₀](k)S = 1` and a Hermitian block symbol `𝔅_k = Σ_iλ_iu_iu_i^*`,
`|Re tr(𝔅_kX_k) − A^{-2}(∫|𝓕χ|²)Re tr(𝔅_kS^*G'_h[∂_af₀](k)S)| ≤ Σ_i|λ_i|qErr(y_i)∫|∂_af₀|
  + A^{-2}(C(1+t)^{-M'} + η)m_a(k)Σ_i|λ_i|`. -/
theorem trace_blockX_main_env (Pat : PerPattern d p)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (hsoscR : ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε * wN (P.γ a) ‖ξ‖) (a : Fin q)
    {r Nd Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ Nd) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < Nd)
    (hg : GaussianLean.Poisson.Decay χ Nd) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-Nd))
    (hFr : Taper.RapidDecay (angFT χ)) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ k : Fin d → ℝ, k ∈ Pat.cell h →
      ∀ {t : ℝ}, 0 < t → Pat.KIn h t k →
      (∀ q, ρ ≤ ‖(WithLp.toLp 2 (Pat.als h k q) : E)‖) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, χ (WithLp.toLp 2 (Pat.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ (S : Matrix (Fin p) (Fin p) ℂ), Sᴴ * Pat.Gp h P.f0R k * S = 1 →
      ∀ {Bk : Matrix (Fin p) (Fin p) ℂ} (hB : Bk.IsHermitian),
      |(Bk * Pat.blockX h (P.g0R a) χ k rr lam S).trace.re -
          (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT χ ζ‖ ^ 2) *
            (Bk * (Sᴴ * Pat.Gp h (P.g0R a) k * S)).trace.re| ≤
        ∑ i, |hB.eigenvalues i| * (Pat.qErrS h r Nd Cχ t
          (Pat.Dph h k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i)) * ∫ ω, |P.g0R a ω|) +
        (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) * wN (P.γ a) ‖(WithLp.toLp 2 k : E)‖ *
          ∑ i, |hB.eigenvalues i| := by
  have hgi : Integrable (P.g0R a) := P.integrable_R (P.measurable_g0R a) (P.g0R_le a)
  obtain ⟨C, hC0, hA⟩ := Pat.trace_blockX_main_sep (P.densityRatio_envD a) (P.measurable_g0R a) P.Cℓ_nonneg
    (P.g0R_abs_le_envD a) (P.g0R_slow_envD hslow hsoscR a) hgi (P.g0R_even a) hr hrN hc hN hg hFc hCχ hF hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := hA η hη
  refine ⟨ρ, fun {h} hh hh1 k hk {t} ht hK hkq {n} rr lam hcov hinj S hS Bk hB => ?_⟩
  have hsE : ∀ ω, Summable fun l => P.envD a (Pat.als h ω l) := fun ω =>
    Pat.summable_als hh P.s_gt (g := P.envD a) (fun ξ => by
      rw [abs_of_nonneg (P.envD_nonneg a ξ)]
      exact (P.envD_le_f0R a ξ).trans ((le_abs_self _).trans (P.f0R_le ξ))) ω
  refine (hρ hh hh1 k ht hK hkq hsE rr lam hcov hinj S hB).trans (add_le_add le_rfl ?_)
  set A2 := (h ^ d * |Pat.B.det|)⁻¹ ^ 2
  have hA2 : 0 ≤ A2 := by positivity
  have hct : 0 ≤ C * (1 + t) ^ (-M') + η := by
    have : 0 ≤ (1 + t) ^ (-M') := Real.rpow_nonneg (by linarith) _
    positivity
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := P.quad_Gp_envD_le Pat hh a hk (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i)
  rw [PerPattern.re_whiten_eigvec hS hB i, mul_one] at h1
  calc |hB.eigenvalues i| * (A2 * ((C * (1 + t) ^ (-M') + η) *
        (star (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i) ⬝ᵥ
          (Pat.Gp h (P.envD a) k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i))).re)) ≤
      |hB.eigenvalues i| * (A2 * ((C * (1 + t) ^ (-M') + η) * wN (P.γ a) ‖(WithLp.toLp 2 k : E)‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hct) hA2)
          (abs_nonneg _)
    _ = _ := by ring

end MLEJets.Bridge.P1ScoreFamily

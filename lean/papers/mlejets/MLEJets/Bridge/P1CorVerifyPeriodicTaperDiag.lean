import MLEJets.Bridge.P1CorVerifyPeriodicRatesSep

/-!
# `cor:verify`(b), periodic designs, part 48: the diagonal blocks of the taper Gram matrix

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.474-478): `‖B‖²_HS ≤ ‖𝒢‖_op tr(𝔅²𝒢)` with the
diagonal blocks of `𝒢` asymptotically `A^{-2}(2π)^d∫χ²·I` (whitened), which keeps the factor `∫χ²/sup χ²`
(`→ |D|` as `χ ↑ 1_D`) instead of `(∫χ²)²/(L^d sup χ²)²·L^d` (`→ |D|²/L^d`) from `‖B‖²_HS ≤ ‖𝒢‖²_op tr𝔅²`.

General (namespace `MLEJets.Periodic`):
* **`alias_integral_le_le1`**, `alias_shift_integral_le_le1`: the one-block form of `alias_integral_le`, with the
  constant `(1+η)(2π)^d∫χ²` (no Schur factor `L^dB²/∫χ²`; no support hypothesis).

Pattern-level:
* **`main_cell_le_le1`**: `main_cell_le` for at most one block, constant `(1+η)(2π)^d∫χ²`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Finset Real GaussianLean GaussianLean.Taper MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **One block**: for `|S| ≤ 1`, `∫ f|Σ_lc_l𝓕χ(·-(λ_l+v))|² ≤ (1+η)(2π)^d∫χ²·Σ_n|c_n|²f(λ_n+v)` once
`|λ_n + v| ≥ ρ` (`qnorm_asymp`). -/
theorem alias_integral_le_le1 {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    (hii : SlowVar f) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (L : ℝ) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ v : E, ∀ S : Finset (Fin d → ℤ), (∀ n ∈ S, ρ ≤ ‖lat L n + v‖) → S.card ≤ 1 →
      ∀ c : (Fin d → ℤ) → ℂ,
      ∫ ω, f ω * ‖∑ l ∈ S, c l * angFT (cplx χ) (ω - (lat L l + v))‖ ^ 2 ≤
        (1 + η) * ((2 * π) ^ d * ∫ x, χ x ^ 2) * ∑ n ∈ S, ‖c n‖ ^ 2 * f (lat L n + v) := by
  intro η hη
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  obtain ⟨ρ, hρ⟩ := qnorm_asymp hf hii hχ.cplx hne' η hη
  refine ⟨ρ, fun v S hS hS1 c => ?_⟩
  rcases Finset.eq_empty_or_nonempty S with rfl | ⟨m, hm⟩
  · simp
  have hSm : S = {m} := Finset.eq_singleton_iff_unique_mem.2 ⟨hm, fun x hx => Finset.card_le_one.1 hS1 x hx m hm⟩
  subst hSm
  have hn2 : (∫ x, ‖cplx χ x‖ ^ 2) = ∫ x, χ x ^ 2 := by
    congr 1; funext x; simp [cplx, Complex.norm_real, sq_abs]
  have h2 := hρ (lat L m + v) (hS m (Finset.mem_singleton_self m))
  rw [finrank_euclideanSpace_fin, hn2] at h2
  set K : ℝ := (2 * π) ^ d * ∫ x, χ x ^ 2
  have h3 : qnorm f (angFT (cplx χ)) (lat L m + v) ≤ (1 + η) * (K * f (lat L m + v)) := by
    have := (abs_le.1 h2).2
    nlinarith
  simp only [Finset.sum_singleton]
  have e : (∫ ω, f ω * ‖c m * angFT (cplx χ) (ω - (lat L m + v))‖ ^ 2) =
      ‖c m‖ ^ 2 * qnorm f (angFT (cplx χ)) (lat L m + v) := by
    unfold qnorm
    rw [← integral_const_mul]
    congr 1; funext ω
    rw [norm_mul, mul_pow]; ring
  rw [e]
  calc ‖c m‖ ^ 2 * qnorm f (angFT (cplx χ)) (lat L m + v)
      ≤ ‖c m‖ ^ 2 * ((1 + η) * (K * f (lat L m + v))) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- `alias_integral_le_le1` in the form of the main term (`ω ↦ f(ω+v)`, `𝓕χ(-(ω-λ_l))`). -/
theorem alias_shift_integral_le_le1 {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    (hii : SlowVar f) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (L : ℝ) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ v : E, ∀ S : Finset (Fin d → ℤ), (∀ n ∈ S, ρ ≤ ‖lat L n + v‖) → S.card ≤ 1 →
      ∀ c : (Fin d → ℤ) → ℂ,
      ∫ ω, f (ω + v) * ‖∑ l ∈ S, c l * angFT (cplx χ) (-(ω - lat L l))‖ ^ 2 ≤
        (1 + η) * ((2 * π) ^ d * ∫ x, χ x ^ 2) * ∑ n ∈ S, ‖c n‖ ^ 2 * f (lat L n + v) := by
  intro η hη
  obtain ⟨ρ, hρ⟩ := alias_integral_le_le1 hf hii hχ hne L η hη
  refine ⟨ρ, fun v S hS hS1 c => ?_⟩
  have e : ∀ ω, ‖∑ l ∈ S, c l * angFT (cplx χ) (-(ω - lat L l))‖ =
      ‖∑ l ∈ S, (starRingEnd ℂ) (c l) * angFT (cplx χ) (ω - lat L l)‖ := fun ω => by
    refine (Complex.norm_conj _).symm.trans (congrArg _ ?_)
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, angFT_cplx_neg, Complex.conj_conj]
  have e2 : (fun ω => f (ω + v) * ‖∑ l ∈ S, c l * angFT (cplx χ) (-(ω - lat L l))‖ ^ 2) =
      fun ω => f (ω + v) * ‖∑ l ∈ S, (starRingEnd ℂ) (c l) * angFT (cplx χ) (ω - lat L l)‖ ^ 2 :=
    funext fun ω => by rw [e ω]
  rw [e2, integral_shift_sum f (angFT (cplx χ)) S (lat L) (fun l => (starRingEnd ℂ) (c l)) v]
  refine le_of_le_of_eq (hρ v S hS hS1 (fun l => (starRingEnd ℂ) (c l))) ?_
  simp only [Complex.norm_conj]

end MLEJets.Periodic

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Complex Set GaussianLean GaussianLean.Taper GaussianLean.Poisson Matrix
open scoped Real RealInnerProductSpace

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The main term of the test-matrix Gram form, alias by alias** (`thm:gdperiodic`, lower bound, l.466-476): for a
taper `χ` (`|χ| ≤ B`, support in a cube of side `L`) and a density `f` with `ass:tr-density`(i)-(ii), for every
`η > 0` there is `ρ` such that, whenever all shifted frequencies `λ_n + (2π/h)B^{-⊤}q` (`n ∈ S`, all `q`) have norm
`≥ ρ`, for all coefficients `a_n` and vectors `y_n ∈ ℂ^p`,
`∫_{C_h} Re Σ_{k,l∈S}\bar w_k w_l·y_k^*G'_h(ω)y_l ≤ (L^dB²/∫χ² + η)(1+η)(2π)^d∫χ²·Σ_n|a_n|²·Re(y_n^*G'_h(λ_n)y_n)`,
`w_l(ω) = a_l𝓕χ(-(ω-λ_l))`. The cell integral is bounded by the full-space integral of each alias (no `O(h^{N-r})`
cell error is needed for this upper bound), then `alias_shift_integral_le` applies alias by alias and the sum over
the aliases recombines into `Re(y_n^*G'_h(λ_n)y_n) = Σ_qf((λ_n)_q)|u_q(y_n)|²`. -/
theorem main_cell_le_le1 {f : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (L : ℝ) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, h ≠ 0 → ∀ S : Finset (Fin d → ℤ),
      (∀ q : Fin d → ℤ, ∀ n ∈ S, ρ ≤ ‖lat L n + WithLp.toLp 2 ((2 * π / h) • P.dual q)‖) → S.card ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) →
      ∀ (aa : (Fin d → ℤ) → ℂ) (y : (Fin d → ℤ) → Fin p → ℂ),
      ∫ ω in P.cell h, (∑ k ∈ S, ∑ l ∈ S,
          (starRingEnd ℂ) (aa k * angFT (cplx χ) (-WithLp.toLp 2 (ω - WithLp.ofLp (lat L k)))) *
            (aa l * angFT (cplx χ) (-WithLp.toLp 2 (ω - WithLp.ofLp (lat L l)))) *
            (star (y k) ⬝ᵥ (P.Gp h f ω *ᵥ y l))).re ≤
        (1 + η) * ((2 * π) ^ d * ∫ x, χ x ^ 2) *
          ∑ n ∈ S, ‖aa n‖ ^ 2 * (star (y n) ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L n)) *ᵥ y n)).re := by
  intro η hη
  obtain ⟨ρ, hρ⟩ := alias_shift_integral_le_le1 hf hii hχ hne L η hη
  refine ⟨ρ, fun {h} hh S hS hS1 hs aa y => ?_⟩
  set Fw : (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun l ω =>
    angFT (cplx χ) (-WithLp.toLp 2 (ω - WithLp.ofLp (lat L l))) with hFw
  set v : (Fin d → ℤ) → (Fin d → ℝ) := fun q => (2 * π / h) • P.dual q with hv
  set c : (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun q l => aa l * P.uq q (y l) with hc
  set g : (Fin d → ℤ) → (Fin d → ℝ) → ℝ := fun q ω =>
    f (ω + v q) * ‖∑ l ∈ S, c q l * Fw l ω‖ ^ 2 with hg
  set K : ℝ := (1 + η) * ((2 * π) ^ d * ∫ x, χ x ^ 2)
  set Y : (Fin d → ℤ) → ℝ := fun q =>
    ∑ n ∈ S, ‖aa n‖ ^ 2 * (f (P.als h (WithLp.ofLp (lat L n)) q) * Complex.normSq (P.uq q (y n))) with hY
  have hpt : ∀ ω, (∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (aa k * Fw k ω) * (aa l * Fw l ω) *
      (star (y k) ⬝ᵥ (P.Gp h f ω *ᵥ y l))).re = ∑' q, g q ω := by
    intro ω
    rw [P.cross_Gp_eq_tsum hh (hs ω) S (fun l => aa l * Fw l ω) y, Complex.ofReal_re]
    refine tsum_congr fun q => ?_
    have e : ∑ l ∈ S, aa l * Fw l ω * P.uq q (y l) = ∑ l ∈ S, c q l * Fw l ω :=
      Finset.sum_congr rfl fun l _ => by simp only [c]; ring
    rw [e]; rfl
  have hgE : ∀ q, (fun ω => g q ω) = fun ω => f (ω + v q) *
      ‖∑ l ∈ S, c q l * angFT (cplx χ) (-WithLp.toLp 2 (ω - WithLp.ofLp (lat L l)))‖ ^ 2 := fun q => rfl
  have hgi : ∀ q, Integrable (g q) := fun q => by
    rw [show g q = fun ω => g q ω from rfl, hgE q, integrable_pi_iff]
    exact integrable_shift_neg hf hχ S (lat L) (c q) (WithLp.toLp 2 (v q))
  have hb : ∀ q, ∫ ω, g q ω ≤ K * Y q := fun q => by
    rw [hgE q, integral_pi_eq]
    refine (hρ (WithLp.toLp 2 (v q)) S (hS q) hS1 (c q)).trans (le_of_eq ?_)
    simp only [K, Y]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [c, norm_mul, mul_pow, Complex.normSq_eq_norm_sq, WithLp.ofLp_add]
    rw [show P.als h (WithLp.ofLp (lat L n)) q = WithLp.ofLp (lat L n) + v q from rfl]
    ring
  have hsY : Summable Y := summable_sum fun n _ =>
    (P.summable_quad_uq hh (hs (WithLp.ofLp (lat L n))) (y n)).mul_left _
  have hg0 : ∀ q ω, 0 ≤ g q ω := fun q ω => mul_nonneg ((hf.pos (WithLp.toLp 2 (ω + v q))).le) (sq_nonneg _)
  refine (setIntegral_congr_fun (P.cell_measurable h) fun ω _ => hpt ω).trans_le
    ((setIntegral_tsum_le (P.cell h) hg0 hgi hsY hb).trans (le_of_eq ?_))
  congr 1
  rw [Summable.tsum_finsetSum fun n _ => (P.summable_quad_uq hh (hs (WithLp.ofLp (lat L n))) (y n)).mul_left _]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [tsum_mul_left, P.re_quad_Gp hh (hs _)]

/-- **The sharp upper bound for the taper Gram form over many blocks** (`thm:gdperiodic`, lower bound,
l.466-476, `gd-lem:taperc`(3) with the sharp constant): for a real taper `χ` (`|χ| ≤ B`, support in a cube of side
`L`), a density `f` with `ass:tr-density`(i)-(ii), and every `η > 0`, there is `ρ` such that for all `h ∈ (0,1]`,
lattice blocks `k_m = (2π/L)m` (`m ∈ K`, `|k_m| ≤ c₀/h`, all aliases `k_m + (2π/h)B^{-⊤}q` of norm `≥ ρ`) and
`y_m ∈ ℂ^p`, with `V = Σ_mv_{y_m}^{k_m}`, `y'_m = D(k_m)^*y_m`:
`Re(V^*Σ[f]V) ≤ (L^dB²/∫χ² + η)(1+η)(2π)^d∫χ²·A^{-2}Σ_mRe(y'_m^*G'_h(k_m)y'_m) + ε_h`,
`ε_h = (Ye(2Ym + Ye) + YmYe)∫|f|`, `Y = Σ_m‖y_m‖₁`, `e = O(h^{N-r})`. -/
theorem taperGram_sharp_le_le1 {f : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (L : ℝ) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N)) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ K : Finset (Fin d → ℤ), K.card ≤ 1 → ∀ {c₀ : ℝ}, 0 < c₀ →
      (∀ m ∈ K, ∀ ω ∈ P.cell h, ∀ q, q ≠ 0 →
        c₀ ≤ ‖(WithLp.toLp 2 (P.als h (ω - WithLp.ofLp (lat L m)) q) : E)‖) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * π / h) • P.dual q)‖) →
      ∀ y : (Fin d → ℤ) → Fin p → ℂ,
      (∑ j, ∑ j', (starRingEnd ℂ) (∑ m ∈ K, P.taperVecY h (cplx χ) (WithLp.ofLp (lat L m)) rr lam (y m) j) *
        (∑ m ∈ K, P.taperVecY h (cplx χ) (WithLp.ofLp (lat L m)) rr lam (y m) j') *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)) j j' : ℂ)).re ≤
      (1 + η) * ((2 * π) ^ d * ∫ x, χ x ^ 2) *
          ((h ^ d * |P.B.det|)⁻¹ ^ 2 * ∑ m ∈ K, (star ((P.Dph h (WithLp.ofLp (lat L m)))ᴴ *ᵥ y m) ⬝ᵥ
            (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ ((P.Dph h (WithLp.ofLp (lat L m)))ᴴ *ᵥ y m))).re) +
      ((∑ m ∈ K, nrm1 (y m)) * ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
          (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
        ((∑ m ∈ K, nrm1 (y m)) * ((h ^ d * |P.B.det|)⁻¹ * Cχ) + (∑ m ∈ K, nrm1 (y m)) *
          ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
            (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) +
        (∑ m ∈ K, nrm1 (y m)) * ((h ^ d * |P.B.det|)⁻¹ * Cχ) * ((∑ m ∈ K, nrm1 (y m)) *
          ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
            (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))))) *
        ∫ ω, |f ω| := by
  intro η hη
  obtain ⟨ρ, hρ⟩ := P.main_cell_le_le1 hf hii hχ hne L η hη
  refine ⟨ρ, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K hK1 {c₀} hc₀ hK hKρ y => ?_⟩
  have H1 := P.taperGram_cross_approx_sep hh hh1 hr hrN rr lam hfm hfi hfe hsa hc hN hg
    hχ.cplx.continuous_angFT hCχ hF hcov hinj K (fun m => WithLp.ofLp (lat L m)) hc₀ hK y
  set A := (h ^ d * |P.B.det|)⁻¹
  have H2 := hρ hh.ne' K hKρ hK1 hs (fun _ => ((A : ℝ) : ℂ))
    (fun m => (P.Dph h (WithLp.ofLp (lat L m)))ᴴ *ᵥ y m)
  have e : ∀ ω, (∑ m ∈ K, ∑ l ∈ K, (((A ^ 2 : ℝ)) : ℂ) *
        ((starRingEnd ℂ) (angFT (cplx χ) (-WithLp.toLp 2 (ω - WithLp.ofLp (lat L m)))) *
          angFT (cplx χ) (-WithLp.toLp 2 (ω - WithLp.ofLp (lat L l)))) *
          (star ((P.Dph h (WithLp.ofLp (lat L m)))ᴴ *ᵥ y m) ⬝ᵥ
            (P.Gp h f ω *ᵥ ((P.Dph h (WithLp.ofLp (lat L l)))ᴴ *ᵥ y l)))).re =
      (∑ m ∈ K, ∑ l ∈ K,
        (starRingEnd ℂ) ((A : ℂ) * angFT (cplx χ) (-WithLp.toLp 2 (ω - WithLp.ofLp (lat L m)))) *
          ((A : ℂ) * angFT (cplx χ) (-WithLp.toLp 2 (ω - WithLp.ofLp (lat L l)))) *
          (star ((P.Dph h (WithLp.ofLp (lat L m)))ᴴ *ᵥ y m) ⬝ᵥ
            (P.Gp h f ω *ᵥ ((P.Dph h (WithLp.ofLp (lat L l)))ᴴ *ᵥ y l)))).re := fun ω => by
    congr 1
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, Complex.conj_ofReal]; push_cast; ring
  simp only [e] at H1
  have hA2 : ‖((A : ℝ) : ℂ)‖ ^ 2 = A ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [hA2, ← Finset.mul_sum] at H2
  have := (abs_le.1 H1).2
  linarith

/-- **The sharp upper bound, whitened**: with `S_m^*G'_h(k_m)S_m = 1` and `y_m = D(k_m)S_mz_m`,
`Re(V^*Σ[f]V) ≤ (L^dB²/∫χ² + η)(1+η)(2π)^d∫χ²·A^{-2}Σ_m|z_m|² + ε_h`: the Gram matrix of the whitened test vectors is
`⪯ (A^{-2}(2π)^dL^dB²(1+O(η)) + ε_h)·I`. -/
theorem taperGram_sharp_whiten_le1 {f : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (L : ℝ) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N)) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ K : Finset (Fin d → ℤ), K.card ≤ 1 → ∀ {c₀ : ℝ}, 0 < c₀ →
      (∀ m ∈ K, ∀ ω ∈ P.cell h, ∀ q, q ≠ 0 →
        c₀ ≤ ‖(WithLp.toLp 2 (P.als h (ω - WithLp.ofLp (lat L m)) q) : E)‖) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * π / h) • P.dual q)‖) →
      ∀ S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ,
      (∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1) →
      ∀ z : (Fin d → ℤ) → Fin p → ℂ,
      (∑ j, ∑ j', (starRingEnd ℂ) (∑ m ∈ K, P.taperVecY h (cplx χ) (WithLp.ofLp (lat L m)) rr lam
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m)) j) *
        (∑ m ∈ K, P.taperVecY h (cplx χ) (WithLp.ofLp (lat L m)) rr lam
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m)) j') *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)) j j' : ℂ)).re ≤
      (1 + η) * ((2 * π) ^ d * ∫ x, χ x ^ 2) *
          ((h ^ d * |P.B.det|)⁻¹ ^ 2 * ∑ m ∈ K, (star (z m) ⬝ᵥ z m).re) +
      ((∑ m ∈ K, nrm1 (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m))) *
          ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
          (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
        ((∑ m ∈ K, nrm1 (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m))) * ((h ^ d * |P.B.det|)⁻¹ * Cχ) +
          (∑ m ∈ K, nrm1 (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m))) *
          ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
            (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) +
        (∑ m ∈ K, nrm1 (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m))) * ((h ^ d * |P.B.det|)⁻¹ * Cχ) *
          ((∑ m ∈ K, nrm1 (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m))) *
          ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
            (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))))) *
        ∫ ω, |f ω| := by
  intro η hη
  obtain ⟨ρ, hρ⟩ := P.taperGram_sharp_le_le1 hf hii hfm hfi hfe hχ hne L hr hrN hc hN hg hCχ hF η hη
  refine ⟨ρ, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K hK1 {c₀} hc₀ hK hKρ S hS z => ?_⟩
  have H := hρ hh hh1 hs hsa rr lam hcov hinj K hK1 hc₀ hK hKρ
    (fun m => P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m))
  have e : ∑ m ∈ K, (star ((P.Dph h (WithLp.ofLp (lat L m)))ᴴ *ᵥ
      (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m))) ⬝ᵥ
      (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ ((P.Dph h (WithLp.ofLp (lat L m)))ᴴ *ᵥ
        (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m))))).re = ∑ m ∈ K, (star (z m) ⬝ᵥ z m).re :=
    Finset.sum_congr rfl fun m hm => P.quad_whiten (hS m hm) (z m)
  rwa [e] at H

/-- **The operator form of the sharp upper bound**: if moreover `G'_h(k_m) ⪰ cI` (`c > 0`), the Gram form of the
whitened test vectors satisfies `Re(V^*Σ[f]V) ≤ (C_ηA^{-2} + E_h|K|p/c)Σ_m|z_m|²`, with
`C_η = (L^dB²/∫χ² + η)(1+η)(2π)^d∫χ²` and `E_h = (e(m+e) + me)∫|f|`, `e = O(A^{-1}h^{N-r})`, `m = A^{-1}C_χ`:
the input `h1` of `trace_info_ge_test_complex_op`. -/
theorem taperGram_sharp_op_le1 {f : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (L : ℝ) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N)) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ K : Finset (Fin d → ℤ), K.card ≤ 1 → ∀ {c₀ : ℝ}, 0 < c₀ →
      (∀ m ∈ K, ∀ ω ∈ P.cell h, ∀ q, q ≠ 0 →
        c₀ ≤ ‖(WithLp.toLp 2 (P.als h (ω - WithLp.ofLp (lat L m)) q) : E)‖) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * π / h) • P.dual q)‖) →
      ∀ {c : ℝ}, 0 < c → ∀ S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ,
      (∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1) →
      (∀ m ∈ K, ∀ v : Fin p → ℂ,
        c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ v)).re) →
      ∀ z : (Fin d → ℤ) → Fin p → ℂ,
      (∑ j, ∑ j', (starRingEnd ℂ) (∑ m ∈ K, P.taperVecY h (cplx χ) (WithLp.ofLp (lat L m)) rr lam
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m)) j) *
        (∑ m ∈ K, P.taperVecY h (cplx χ) (WithLp.ofLp (lat L m)) rr lam
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m)) j') *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)) j j' : ℂ)).re ≤
      ((1 + η) * ((2 * π) ^ d * ∫ x, χ x ^ 2) *
          (h ^ d * |P.B.det|)⁻¹ ^ 2 +
        (((h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
          (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
          ((h ^ d * |P.B.det|)⁻¹ * Cχ + (h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
            (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) +
          (h ^ d * |P.B.det|)⁻¹ * Cχ * ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
            (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) * (∫ ω, |f ω|) * (K.card * (p / c))) *
        ∑ m ∈ K, (star (z m) ⬝ᵥ z m).re := by
  intro η hη
  obtain ⟨ρ, hρ⟩ := P.taperGram_sharp_whiten_le1 hf hii hfm hfi hfe hχ hne L hr hrN hc hN hg hCχ hF η hη
  refine ⟨ρ, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K hK1 {c₀} hc₀ hK hKρ {c} hc0 S hS hA z => ?_⟩
  have H := hρ hh hh1 hs hsa rr lam hcov hinj K hK1 hc₀ hK hKρ S hS z
  have hY := P.sum_nrm1_sq_le hc0 K (fun m => WithLp.ofLp (lat L m)) S hS hA z
  set e := (h ^ d * |P.B.det|)⁻¹ * (Cχ * (c₀) ^ (-(N - r)) *
    (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))
  set mm := (h ^ d * |P.B.det|)⁻¹ * Cχ
  set Y := ∑ m ∈ K, nrm1 (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m))
  set Z := ∑ m ∈ K, (star (z m) ⬝ᵥ z m).re
  set I := ∫ ω, |f ω|
  have hA0 : 0 < h ^ d * |P.B.det| := mul_pos (pow_pos hh d) (abs_pos.2 P.B_det)
  have hm : 0 ≤ mm := by positivity
  have he : 0 ≤ e := by
    have := GaussianLean.foldOneConst_nonneg (d := d) (s := r) zero_le_one
    have hF0 := Real.sqrt_pos.2 (frob_pos P.Bᵀ)
    positivity
  have hI : 0 ≤ I := integral_nonneg fun ω => abs_nonneg _
  have hE : 0 ≤ (e * (mm + e) + mm * e) * I := by positivity
  have e1 : (Y * e * (Y * mm + Y * e) + Y * mm * (Y * e)) * I = Y ^ 2 * ((e * (mm + e) + mm * e) * I) := by ring
  rw [e1] at H
  have h2 := mul_le_mul_of_nonneg_right hY hE
  nlinarith [h2]

end MLEJets.Periodic.PerPattern

import MLEJets.Constr2Lpr
import GaussianLean.Approximation.LPRSeparated
import GaussianLean.Tapers.CloseRates
import MLEJets.Bridge.P1L2Hyp

/-!
# Construction 2 on the concrete Part 1 model (`gd-lem:lpr`, `gd-lem:close` with its rates)

`constr2HypC_concrete`: for `f₀` with two-sided power bounds `c(1+|ω|)^{-2β} ≤ f₀ ≤ C(1+|ω|)^{-2β}`, `2β > d`, even,
a taper `χ ≢ 0` with `|χ| ≤ 1` supported in a cube and with `supp χ ⊆ K₂°`, an LPR degree `m ≥ d` with
`2β < 2m + 2 + d`, score symbols `s_b` (measurable, even, `|s_b| ≤ C_e w_{γ_b}`, `0 ≤ 2γ_b ≤ d`), `C₀ > 0`, and
scales `h_n > 0`, `h_n → 0`, such that eventually every point of `K₂` is within `h_n` of the design, there are
sub-designs `T'_n` (maximal `h_n`-separated subsets, `exists_isLPRWeights_sub`) with `Constr2HypC` at
`K_n = h_n^{-(1-a)}`, `a = 2d/(m+1+d)` (`closeExp`), for any `ρ`, with `ε'_n → 0` and `ε_{U,n} → 0`.
The closeness bounds are `gd_lem_close` at `λ_n = log(1/h_n)`; `ε_n² = C'(1 + 1/c_q){(h_nK_n)^{2m+2}λ_n^{2m+2+d}
K_n^{2d} + λ_n^{-2β}} → 0` by `close_eps_tendsto`, where `c_q f₀(k) ≤ ‖q_k‖²` (`qnorm_ge`) converts
`gd-lem:close`(a) with `γ = 0` into the form `‖p_k − q_k‖ ≤ ε‖q_k‖`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper
  GaussianLean.WeightedL2 MLEJets.TvClose
open scoped InnerProductSpace

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1000000 in
/-- **`Constr2HypC` on the concrete model** from the power bounds on `f₀`, a fill condition at scale `h_n → 0`,
and the score envelope. -/
theorem constr2HypC_concrete (C : Bridge.P1CovData q N d) (hd : 1 ≤ d) {cf Cf β : ℝ} (hcf : 0 < cf)
    (hCf : 0 < Cf) (hβ : (d : ℝ) < 2 * β)
    (hflo : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ C.f0 ω) (hfup : ∀ ω, C.f0 ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)))
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (h1 : ∀ x, |χ x| ≤ 1) (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a0 L)
    {K₂ : Set E} (hK₂ : tsupport χ ⊆ interior K₂) (m : ℕ) (hmd : d ≤ m)
    (hβm : 2 * β < 2 * (m : ℝ) + 2 + d)
    (s : Fin q → E → ℝ) (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b) (hγd : ∀ b, 2 * γ b ≤ d) {Ce : ℝ} (hCe : 0 ≤ Ce)
    (hsenv : ∀ b ω, |s b ω| ≤ Ce * wP (γ b) ω) (hsm : ∀ b, Measurable (s b))
    (hseven : ∀ b ω, s b (-ω) = s b ω) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hx : ∀ n, Function.Injective (C.x n)) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (C.x n i) y ≤ h n)
    (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (J : Fin q) (ρ : ℕ → ℝ)
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω) :
    ∃ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n)) (_ : ∀ n, Function.Injective (e n))
      (Wh' : (C.sub k e).Whitening) (ε' εU : ℕ → ℝ),
      Tendsto ε' atTop (𝓝 0) ∧ (∀ n, 0 ≤ εU n) ∧ Tendsto εU atTop (𝓝 0) ∧
      Constr2HypC C k e Wh' DrE J s γ C₀ χ L (fun n => h n ^ (-(1 - closeExp d m))) ρ ε' εU := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < β := by linarith
  have hf : DensityRatio C.f0 (Cf / cf) (2 * β) :=
    densityRatio_of_power hcf hβ0.le C.f0_meas hflo hfup
  set CW := lprCW d m
  obtain ⟨C', hC', HC⟩ := gd_lem_close.{0} hχ hne h1 a0 hL hsupp (CW := CW) (m := m) hcf hCf hd hβ hβm
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  obtain ⟨cq, hcq, Hq⟩ := qnorm_ge hf hχ.cplx hne'
  set Cε := C' * (1 + 1 / cq) with hCε
  set a := closeExp d m with ha
  set K : ℕ → ℝ := fun n => h n ^ (-(1 - a)) with hK
  set lam : ℕ → ℝ := fun n => Real.log (1 / h n) with hlam
  set ε : ℕ → ℝ := fun n => Real.sqrt (closeEpsSq d Cε β (h n) (K n) (lam n) m) with hε
  have hhW : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hh⟩
  obtain ⟨hev1, hlim⟩ := close_eps_tendsto (C := Cε) hd hmd hβ0
  have hKe : ∀ n, K n = h n ^ (-1 + a) := fun n => by simp only [K]; congr 1; ring
  have hlimε : Tendsto ε atTop (𝓝 0) := by
    have := (hlim.comp hhW).sqrt
    rw [Real.sqrt_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, ε, hKe, lam, a]
  -- the sub-designs
  obtain ⟨δ, hδ, hball⟩ := exists_closedBall_subset_of_compact hχ.compact.isCompact hK₂
  have hsel : ∀ n, ∃ (k : ℕ) (e : Fin k → Fin (C.K n)) (u : Fin k → E → ℝ), Function.Injective e ∧
      (((∀ y ∈ K₂, ∃ j, dist (C.x n j) y ≤ h n) ∧
        ∀ x ∈ tsupport χ, Metric.closedBall x (4 * markovConst d m * h n) ⊆ K₂) →
        IsLPRWeights (fun i => C.x n (e i)) u (tsupport χ) (h n) CW (lprKappa d m * h n ^ d) m) := by
    intro n
    by_cases hP : ((∀ y ∈ K₂, ∃ j, dist (C.x n j) y ≤ h n) ∧
        ∀ x ∈ tsupport χ, Metric.closedBall x (4 * markovConst d m * h n) ⊆ K₂)
    · obtain ⟨k, e, u, he, -, hW⟩ := exists_isLPRWeights_sub m (C.x n) (hh n) (tsupport χ) K₂
        (isClosed_tsupport χ).measurableSet hP.1 hP.2
      exact ⟨k, e, u, he, fun _ => hW⟩
    · exact ⟨0, Fin.elim0, fun _ _ => 0, fun i => Fin.elim0 i, fun h' => absurd h' hP⟩
  choose k e u he hW using hsel
  obtain ⟨Cq, γG, hCq, hγG, H⟩ := constr2HypC_of_lpr C hf heven hχ hne hL s γ hγ hCe hsenv hsm hseven hC₀
  have hε0 : ∀ n, 0 ≤ ε n := fun n => Real.sqrt_nonneg _
  refine ⟨k, e, he, (C.sub k e).sqrtWhitening (C.sub_inj hx he), _, _, ?_,
    fun n => mul_nonneg (by positivity) (hε0 n), ?_, H k e _ DrE J K ρ ε hdri hDs ?_⟩
  · simpa using hlimε.const_mul (Cq * (Ce / C₀))
  · simpa using hlimε.const_mul (2 * (1 + Real.sqrt γG))
  have hP : ∀ᶠ n in atTop, ((∀ y ∈ K₂, ∃ j, dist (C.x n j) y ≤ h n) ∧
      ∀ x ∈ tsupport χ, Metric.closedBall x (4 * markovConst d m * h n) ⊆ K₂) := by
    have h4 : Tendsto (fun n => 4 * markovConst d m * h n) atTop (𝓝 0) := by
      simpa using hh0.const_mul (4 * markovConst d m)
    filter_upwards [hfill, h4.eventually (ge_mem_nhds hδ)] with n hn1 hn2
    exact ⟨hn1, fun x hx => (Metric.closedBall_subset_closedBall hn2).trans (hball x hx)⟩
  filter_upwards [hP, hhW.eventually hev1, hlimε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
    with n hPn hn hε4
  obtain ⟨hK1, hlam2, hlamKh⟩ := hn
  rw [← hKe n] at hK1 hlamKh
  have hK₁ : ∀ x, x ∉ tsupport χ → χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  obtain ⟨Ha, -, Hb⟩ := HC (fun i => C.x n (e n i)) (u n) (tsupport χ) (h n) (lprKappa d m * h n ^ d)
    (hW n hPn) hK₁ hK1 hlam2 hlamKh C.f0_meas hflo hfup
  -- comparison of the two `ε²`
  have hhn := hh n
  have hKn : 0 < K n := by simp only [K]; exact Real.rpow_pos_of_pos hhn _
  set X := (h n * K n) ^ (2 * m + 2) * lam n ^ (2 * (m : ℝ) + 2 + d) * K n ^ (2 * (d : ℝ)) +
    lam n ^ (-(2 * β)) with hX
  have hlam0 : 0 < lam n := by linarith
  have hX0 : 0 ≤ X := by positivity
  have hE1 : closeEpsSq d C' β (h n) (K n) (lam n) m = C' * X := rfl
  have hE2 : ε n ^ 2 = Cε * X := by
    simp only [ε]
    rw [Real.sq_sqrt (by unfold closeEpsSq; positivity)]
    rfl
  have hC'ε : C' * X ≤ ε n ^ 2 := by
    rw [hE2]
    refine mul_le_mul_of_nonneg_right ?_ hX0
    have : 0 ≤ C' * (1 / cq) := by positivity
    simp only [Cε]; nlinarith
  have hS : ∀ i ∈ annIdx d (2 * Real.pi / L) (ρ n) (K n), ‖lat L i‖ ≤ K n := fun i hi =>
    ((mem_annIdx (by positivity) i).1 hi).2
  refine ⟨hε0 n, hε4, u n, tsupport χ, h n, CW, _, m, hW n hPn, hK₁, fun c => ?_, fun i => ⟨?_, fun b => ?_⟩⟩
  · refine (Hb _ hS c).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hE1]
    exact mul_le_mul_of_nonneg_right hC'ε (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hk := hS i.1 i.2
    have H0 := Ha 0 le_rfl (by rw [mul_zero]; positivity) (lat L i.1) hk
    simp only [mul_zero, neg_zero, Real.rpow_zero, one_mul, angFT_modul] at H0
    refine H0.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow, taper_qnorm_eq hf C.f0_int hχ, hE1]
    have hq := Hq (lat L i.1)
    have hfk : 0 ≤ C.f0 (lat L i.1) := (hf.pos _).le
    have hq0 : 0 ≤ qnorm C.f0 (angFT (cplx χ)) (lat L i.1) := le_trans (by positivity) hq
    rw [hE2]
    have h2 : C' * X * C.f0 (lat L i.1) ≤ Cε * X * (cq * C.f0 (lat L i.1)) := by
      have e : Cε * X * (cq * C.f0 (lat L i.1)) = C' * X * C.f0 (lat L i.1) * (cq + 1) := by
        simp only [Cε]; field_simp
      rw [e]
      have : 0 ≤ C' * X * C.f0 (lat L i.1) := by positivity
      nlinarith
    refine h2.trans (mul_le_mul_of_nonneg_left hq ?_)
    simp only [Cε]; positivity
  · have hk := hS i.1 i.2
    have Hγ := Ha (γ b) (hγ b) (hγd b) (lat L i.1) hk
    simp only [angFT_modul] at Hγ
    refine Hγ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hE1, mul_assoc (ε n ^ 2)]
    exact mul_le_mul_of_nonneg_right hC'ε (by have := (hf.pos (lat L i.1)).le; positivity)

end MLEJets.Part1Lower

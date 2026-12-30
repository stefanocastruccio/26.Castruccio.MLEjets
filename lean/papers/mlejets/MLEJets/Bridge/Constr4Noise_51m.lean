import MLEJets.Constr2Noise
import MLEJets.Bridge.Constr4Weights_51m

/-!
# Construction 4 with its noise components

Paper: `supp/part2.tex` l.204–223 (`ass:nlregular`, `prop:nlregular` and its proof: "Construction 4: the whole design
with the weights of Lemma `lem:nllpr` (`h = r_n`, `κ = C/n`) … Lemma `gd-lem:close` applies up to `K'` with `h = r_n`,
`λ = log(1/r_n)`; Lemma `lem:tv-noise` with `κ = C/n`").

* **`constr4HypCN_concrete`**: as `constr2HypCN_concrete`, but with the whole design (`k = K`, `e = id`) and the
  weights `isLPRWeights_nllpr` of `lem:nllpr` on the compact set `K₁` of `ass:nlregular` (which must contain the
  support of the taper), at bandwidth `h = r_n`, `κ = κ'/n`; the annulus radius is any `K'_n ≤ r_n^{-(1-a)}` and the
  noise bound is `ε_N² = C n^{-1}(1+K')^{2β}`. Extra (non-paper) input: the locations are distinct (`hx`), which the
  noiseless whitening of the construction needs (`ass:nlregular` counts locations with multiplicity).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin
  GaussianLean.WeightedL2 GaussianLean.WaveCoords GaussianLean.ModelCoords GaussianLean.L2Compression MLEJets.TvClose

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `ass:nlregular` (i)–(ii) at stage `n` for the design `t` with `n'` locations, on `K₁`, radius `r`. -/
def NlRegularAt (m : ℕ) {J : Type*} [Fintype J] (t : J → E) (n' r c₁ C₁ : ℝ) (K₁ : Set E) : Prop :=
  0 < n' ∧ 0 < r ∧
  (∀ x ∈ K₁, c₁ * n' * r ^ d ≤ (ballIdx t r x).card) ∧
  (∀ x ∈ K₁, ∀ w : MultiIdx d m → ℝ, c₁ * (w ⬝ᵥ w) ≤
      ((ballIdx t r x).card : ℝ)⁻¹ * (w ⬝ᵥ (Matrix.mulVec (gramMat (scaledFeat d m t r x) (ballIdx t r x)) w))) ∧
  (∀ y : E, (∃ x ∈ K₁, dist y x ≤ r) → ∀ ϱ, r ≤ ϱ → ((ballIdx t ϱ y).card : ℝ) ≤ C₁ * n' * ϱ ^ d)

set_option maxHeartbeats 1000000 in
/-- **`Constr2HypCN` from Construction 4** (whole design, weights of `lem:nllpr`), on any annulus radius
`K'_n ≤ r_n^{-(1-a)}`, with `ε_N² = C n^{-1}(1+K')^{2β}`. -/
theorem constr4HypCN_concrete (C : Bridge.P1CovData q N d) (hd : 1 ≤ d) {cf Cf β : ℝ} (hcf : 0 < cf)
    (hCf : 0 < Cf) (hβ : (d : ℝ) < 2 * β)
    (hflo : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ C.f0 ω) (hfup : ∀ ω, C.f0 ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)))
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (h1 : ∀ x, |χ x| ≤ 1) (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a0 L)
    {K₁ : Set E} (hK₁c : IsCompact K₁) (hχK : tsupport χ ⊆ K₁) (m : ℕ) (hmd : d ≤ m)
    (hβm : 2 * β < 2 * (m : ℝ) + 2 + d)
    (s : Fin q → E → ℝ) (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b) (hγd : ∀ b, 2 * γ b ≤ d) {Ce : ℝ} (hCe : 0 ≤ Ce)
    (hsenv : ∀ b ω, |s b ω| ≤ Ce * wP (γ b) ω) (hsm : ∀ b, Measurable (s b))
    (hseven : ∀ b ω, s b (-ω) = s b ω) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hx : ∀ n, Function.Injective (C.x n)) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hreg : ∀ᶠ n in atTop, NlRegularAt m (C.x n) ((C.K n : ℕ) : ℝ) (r n) c₁ C₁ K₁)
    (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (ρ : ℕ → ℝ)
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = s b ω) (Kp : ℕ → ℝ)
    (hKp : ∀ᶠ n in atTop, Kp n ≤ r n ^ (-(1 - closeExp d m))) (hKp0 : ∀ᶠ n in atTop, 0 ≤ Kp n) :
    ∃ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → Fin (C.K n)) (_ : ∀ n, Function.Injective (e n))
      (Wh' : (C.sub k e).Whitening) (ε' εU : ℕ → ℝ) (CN : ℝ),
      Tendsto ε' atTop (𝓝 0) ∧ (∀ n, 0 ≤ εU n) ∧ Tendsto εU atTop (𝓝 0) ∧ 0 ≤ CN ∧
      Constr2HypCN C k e Wh' DrE s γ C₀ χ L Kp ρ ε' εU
        (fun n => Real.sqrt (CN / ((C.K n : ℕ) : ℝ) * (1 + Kp n) ^ (2 * β))) := by
  classical
  have hβ0 : 0 < β := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hf : DensityRatio C.f0 (Cf / cf) (2 * β) :=
    densityRatio_of_power hcf hβ0.le C.f0_meas hflo hfup
  set CW := nllprCW d m c₁ C₁
  obtain ⟨C', hC', HC⟩ := gd_lem_close.{0} hχ hne h1 a0 hL hsupp (CW := CW) (m := m) hcf hCf hd hβ hβm
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  obtain ⟨cq, hcq, Hq⟩ := qnorm_ge hf hχ.cplx hne'
  set Cε := C' * (1 + 1 / cq) with hCε
  set a := closeExp d m with ha
  set K : ℕ → ℝ := fun n => r n ^ (-(1 - a)) with hK
  set lam : ℕ → ℝ := fun n => Real.log (1 / r n) with hlam
  set ε : ℕ → ℝ := fun n => Real.sqrt (closeEpsSq d Cε β (r n) (K n) (lam n) m) with hε
  have hhW : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hr0, Eventually.of_forall hr⟩
  obtain ⟨hev1, hlim⟩ := close_eps_tendsto (C := Cε) hd hmd hβ0
  have hKe : ∀ n, K n = r n ^ (-1 + a) := fun n => by simp only [K]; congr 1; ring
  have hlimε : Tendsto ε atTop (𝓝 0) := by
    have := (hlim.comp hhW).sqrt
    rw [Real.sqrt_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, ε, hKe, lam, a]
  -- the whole design with the weights of `lem:nllpr`
  set k : ℕ → ℕ := fun n => C.K n
  set e : ∀ n, Fin (k n) → Fin (C.K n) := fun n => id
  have he : ∀ n, Function.Injective (e n) := fun n => Function.injective_id
  set u : ∀ n, Fin (k n) → E → ℝ := fun n j => K₁.indicator fun x => nllprWeight d m (C.x n) (r n) x j
  set κ : ℕ → ℝ := fun n => nllprKappa d m c₁ / ((C.K n : ℕ) : ℝ)
  have hW : ∀ n, NlRegularAt m (C.x n) ((C.K n : ℕ) : ℝ) (r n) c₁ C₁ K₁ →
      IsLPRWeights (fun i => C.x n (e n i)) (u n) K₁ (r n) CW (κ n) m := fun n hn =>
    isLPRWeights_nllpr m (C.x n) hn.1 hn.2.1 hc₁ K₁ hK₁c.isClosed.measurableSet hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2
  obtain ⟨Cq, γG, CNq, hCq, hγG, hCNq, H⟩ :=
    constr2HypCN_of_lpr C hf heven hχ hne hL a0 hsupp h1 s γ hγ hCe hsenv hsm hseven hC₀
  have hε0 : ∀ n, 0 ≤ ε n := fun n => Real.sqrt_nonneg _
  have hκ'0 : 0 ≤ nllprKappa d m c₁ := by
    unfold nllprKappa; have := measureReal_nonneg (μ := (volume : Measure E)) (s := Metric.closedBall 0 1)
    positivity
  have hCN : 0 ≤ nllprKappa d m c₁ * CNq / cf := div_nonneg (mul_nonneg hκ'0 hCNq) hcf.le
  refine ⟨k, e, he, (C.sub k e).sqrtWhitening (C.sub_inj hx he), _, _, nllprKappa d m c₁ * CNq / cf, ?_,
    fun n => mul_nonneg (by positivity) (hε0 n), ?_, hCN, H k e _ DrE Kp ρ ε _ hdri hDs ?_⟩
  · simpa using hlimε.const_mul (Cq * (Ce / C₀))
  · simpa using hlimε.const_mul (2 * (1 + Real.sqrt γG))
  filter_upwards [hreg, hhW.eventually hev1, hlimε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hKp, hKp0] with n hPn hn hε4 hKpn hKp0n
  obtain ⟨hK1, hlam2, hlamKh⟩ := hn
  rw [← hKe n] at hK1 hlamKh
  have hK₁ : ∀ x, x ∉ K₁ → χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h' => hx (hχK h')
  obtain ⟨Ha, -, Hb⟩ := HC (fun i => C.x n (e n i)) (u n) K₁ (r n) (κ n)
    (hW n hPn) hK₁ hK1 hlam2 hlamKh C.f0_meas hflo hfup
  -- comparison of the two `ε²`
  have hhn := hr n
  have hKn : 0 < K n := by simp only [K]; exact Real.rpow_pos_of_pos hhn _
  set X := (r n * K n) ^ (2 * m + 2) * lam n ^ (2 * (m : ℝ) + 2 + d) * K n ^ (2 * (d : ℝ)) +
    lam n ^ (-(2 * β)) with hX
  have hlam0 : 0 < lam n := by linarith
  have hX0 : 0 ≤ X := by positivity
  have hE1 : closeEpsSq d C' β (r n) (K n) (lam n) m = C' * X := rfl
  have hE2 : ε n ^ 2 = Cε * X := by
    simp only [ε]
    rw [Real.sq_sqrt (by unfold closeEpsSq; positivity)]
    rfl
  have hC'ε : C' * X ≤ ε n ^ 2 := by
    rw [hE2]
    refine mul_le_mul_of_nonneg_right ?_ hX0
    have : 0 ≤ C' * (1 / cq) := by positivity
    simp only [Cε]; nlinarith
  have hSp : ∀ i ∈ annIdx d (2 * Real.pi / L) (ρ n) (Kp n), ‖lat L i‖ ≤ Kp n := fun i hi =>
    ((mem_annIdx (by positivity) i).1 hi).2
  have hS : ∀ i ∈ annIdx d (2 * Real.pi / L) (ρ n) (Kp n), ‖lat L i‖ ≤ K n := fun i hi =>
    (hSp i hi).trans (by rw [hKe n]; convert hKpn using 2; ring)
  have hKp1 : 0 < 1 + Kp n := by linarith
  have hn0 : (0 : ℝ) < ((C.K n : ℕ) : ℝ) := hPn.1
  refine ⟨hε0 n, hε4, u n, K₁, r n, CW, _, m, hW n hPn, hK₁, fun c => ?_, fun i => ⟨?_, fun b => ?_⟩,
    cf * (1 + Kp n) ^ (-(2 * β)), by positivity, fun i hi => ?_, ?_⟩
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
  · refine le_trans ?_ (hflo _)
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)) hcf.le
    linarith [hSp i hi]
  · have hX : 0 ≤ nllprKappa d m c₁ * CNq / cf / ((C.K n : ℕ) : ℝ) * (1 + Kp n) ^ (2 * β) := by positivity
    rw [Real.sq_sqrt hX, Real.rpow_neg hKp1.le]
    have h2 : (1 + Kp n) ^ (2 * β) * ((1 + Kp n) ^ (2 * β))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hKp1 _).ne'
    have e : nllprKappa d m c₁ * CNq / cf / ((C.K n : ℕ) : ℝ) * (1 + Kp n) ^ (2 * β) *
        (cf * ((1 + Kp n) ^ (2 * β))⁻¹) =
        κ n * CNq * ((1 + Kp n) ^ (2 * β) * ((1 + Kp n) ^ (2 * β))⁻¹) := by
      simp only [κ]; field_simp
    rw [e, h2, mul_one]

end MLEJets.Part1Lower

import MLEJets.GridTaper.Companion5bG1Sum
/-!
# Companion Theorem 5(b), HS (Gram part), G2: the weighted pilot errors in `μ`

(supplement `app:unknownbeta`, Proposition `onestep`, step (b).)

G2 is `(μ̃_j - μ_j)²·D^e_{ββ}{}^{-1}∑_k(∂_βB^h_j/B^h_0)²(β̃) →P 0`. The weight is controlled deterministically, uniformly
near `β`, by the G1 tools: `|∂_βB^h_j/B^h_0|(k;x) ≤ C(1+|k|)^{-γ_j+4ρ+η}` (`dBh_ratio_le`), hence
`∑_k(∂_βB^h_j/B^h_0)² ≤ C(1+cπ/h)^{2(4ρ+η)} D_{jj}` (`g2_weight_le`), while `D^e_{ββ} ≥ κN^d` (`diag_last_lower`).
So G2 needs only a crude normalized rate for `μ̃`:

* **`g2_of_muRate`**: if `D_{jj}^{1/2}(μ̃_j - μ_j) = O_P(N^a)` for some `a < d/2`, then G2 holds for `j`
  (the paper's (b) gives `a = d/4` up to logs: `O_P(1) + O_P(δβ N^{d/2} log N)`);
* **`hcT0_tendsto_of_muRate`**: the Gram half of HS0 from the pilot rate and this crude `μ̃` rate.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **Uniform bound for `∂_βB^h_j/B^h_0`** near `β`: `≤ C(1+|k|)^{-γ_j + 4ρ + η}`. -/
theorem dBh_ratio_le (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) {ρ η : ℝ} (hρ : 0 ≤ ρ) (hlo : lo < β - ρ) (hhi : β + ρ < hi)
    (hη : 0 < η) (hd : (d : ℝ) < 2 * (β - ρ) - η) (j : Fin (J + 1)) :
    ∃ C, 0 ≤ C ∧ ∃ h₁ > 0, ∀ N, D.h N ≤ h₁ → ∀ k ∈ D.K N, ∀ x ∈ Icc (β - ρ) (β + ρ),
      |dBh D bβ N x j k / Bh D bβ N x 0 k| ≤ C * (1 + ‖freqPt D.L k‖) ^ (-(γ j) + (4 * ρ + η)) := by
  have hγ : ∀ j, 0 ≤ γ j := Mo.gamma_nonneg
  have hdρ : (d : ℝ) < 2 * (β - ρ) := by linarith
  obtain ⟨Cj, hCj0, hCj⟩ := gridB_iter_upper Mo A hlo hhi hη hd j
  obtain ⟨c, hc, h₀, hh₀, hlow⟩ := Bh0_lower_unif Mo A hρ hlo hhi hdρ
  refine ⟨Cj / c, by positivity, min h₀ (min 1 ((2 - D.c) * π)), ?_, ?_⟩
  · have hc1 : D.c < 1 := Mo.design.c_lt_one
    have : 0 < (2 - D.c) * π := mul_pos (by linarith) Real.pi_pos
    exact lt_min hh₀ (lt_min one_pos this)
  intro N hN k hk x hx
  have hNa : D.h N ≤ h₀ := hN.trans (min_le_left _ _)
  have hNb : D.h N ≤ min 1 ((2 - D.c) * π) := hN.trans (min_le_right _ _)
  have hxI : x ∈ Ioo lo hi := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd2x : (d : ℝ) < 2 * x := by linarith [hx.1]
  set X := 1 + ‖freqPt D.L k‖
  have hX0 : 0 < X := by simp only [X]; linarith [norm_nonneg (freqPt D.L k)]
  set Lw := c * X ^ (-(2 * (β + ρ)))
  have hLw : 0 < Lw := by positivity
  have hB0 : Lw ≤ Bh D bβ N x 0 k := hlow N hNa x hx k
  have hint : Integrable (bβ x j) := by
    obtain ⟨ε, hε, -, bound, hbi, hb⟩ := A.iterDeriv_dom hγ hxI hd2x 0 (by norm_num) j
    exact hbi.mono' ((A.assC x hxI).meas j).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; simpa [iteratedDeriv_zero] using hb ω x (mem_ball_self hε))
  have hdB : |dBh D bβ N x j k| ≤ Cj * X ^ (-(2 * (β - ρ) + γ j - η)) := by
    rw [A.dBh_eq hγ hxI hd2x j hint D N k]
    have := hCj N hNb x hx 1 (by norm_num) k hk
    simpa [iteratedDeriv_one] using this
  have hpos : 0 < Bh D bβ N x 0 k := lt_of_lt_of_le hLw hB0
  rw [abs_div, abs_of_pos hpos]
  calc |dBh D bβ N x j k| / Bh D bβ N x 0 k ≤ Cj * X ^ (-(2 * (β - ρ) + γ j - η)) / Lw :=
        div_le_div₀ (by positivity) hdB hLw hB0
    _ = Cj / c * X ^ (2 * (β + ρ) - (2 * (β - ρ) + γ j - η)) := rpow_div_lower hX0 hc
    _ = _ := by congr 2; ring

/-- **The G2 weight, uniformly near `β`**: `∑_k (∂_βB^h_j/B^h_0)²(x) ≤ C(1+cπ/h)^{2(4ρ+η)} D_{jj}`. -/
theorem g2_weight_le (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {ρ η : ℝ} (hρ : 0 ≤ ρ) (hlo : lo < β - ρ) (hhi : β + ρ < hi)
    (hη : 0 < η) (hd : (d : ℝ) < 2 * (β - ρ) - η) (j : Fin (J + 1)) :
    ∃ C, ∀ᶠ N in atTop, ∀ x ∈ Icc (β - ρ) (β + ρ),
      ∑ k ∈ D.K N, (dBh D bβ N x j k / Bh D bβ N x 0 k) ^ 2 ≤
        C * (1 + D.c * π / D.h N) ^ (2 * (4 * ρ + η)) * gramDiag (D.K N) (aE D bβ N μ β) j.castSucc := by
  have hL := Mo.design.L_pos
  have hK0 := Mo.design.K0_pos
  have hr := Mo.diagRate_of_pos (Mo.gridRegJ.toRestJ2 Mo).diag_rate_pos
  have hγj : 0 ≤ γ j := Mo.gamma_nonneg j
  have hγd : 2 * γ j ≤ d := by have := Mo.gamma_le j; linarith
  obtain ⟨B, hB⟩ := env_mass_freqSet Mo.d_pos hL hK0 hγj hγd (Nh_tendsto Mo) (Mo.envRate_le hr j)
  obtain ⟨C, -, h₁, hh₁, hC⟩ := dBh_ratio_le Mo A hρ hlo hhi hη hd j
  have hθ : 0 ≤ 4 * ρ + η := by linarith
  refine ⟨C ^ 2 * B, ?_⟩
  have hh : ∀ᶠ N in atTop, D.h N ≤ h₁ :=
    (Mo.design.h_tendsto.eventually (gt_mem_nhds hh₁)).mono fun _ h => h.le
  filter_upwards [hB, hh] with N hN hhN x hx
  set Rn := D.c * π / D.h N
  have hR0 : 0 ≤ Rn := div_nonneg (mul_nonneg Mo.design.c_pos.le Real.pi_pos.le) (Mo.design.h_pos N).le
  have hk : ∀ k ∈ D.K N, (dBh D bβ N x j k / Bh D bβ N x 0 k) ^ 2 ≤
      C ^ 2 * (1 + Rn) ^ (2 * (4 * ρ + η)) * (‖freqPt D.L k‖ ^ (-(2 * γ j)) / 1) := by
    intro k hk
    have hn : 0 < ‖freqPt D.L k‖ := by
      have hk' : k ∈ (withBasis D (bβ β)).K N := hk
      rw [Mo.K_eq, GaussianLean.mem_freqSet hL] at hk'; exact lt_of_lt_of_le hK0 hk'.2.1
    have hkR : ‖freqPt D.L k‖ ≤ Rn := Mo.norm_freq_le hk
    have h1 := g1_term_le (Cg := C) (D0 := 1) one_pos hγj hθ hn hkR
    rw [Real.sqrt_one, inv_one, one_mul] at h1
    refine le_trans ?_ h1
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC N hhN k hk x hx) 2
  refine (Finset.sum_le_sum hk).trans ?_
  simp only [div_one]
  rw [← Finset.mul_sum]
  have e : gramDiag (D.K N) (aE D bβ N μ β) j.castSucc =
      gramDiag ((withBasis D (bβ β)).K N) ((withBasis D (bβ β)).a N) j :=
    gramDiag_aE_castSucc D bβ μ β N j
  rw [e]
  have hK := Mo.K_eq N
  simp only [Nh] at hN
  have hs : ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(2 * γ j)) ≤
      B * gramDiag ((withBasis D (bβ β)).K N) ((withBasis D (bβ β)).a N) j := hN
  calc C ^ 2 * (1 + Rn) ^ (2 * (4 * ρ + η)) * ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(2 * γ j))
      ≤ C ^ 2 * (1 + Rn) ^ (2 * (4 * ρ + η)) *
          (B * gramDiag ((withBasis D (bβ β)).K N) ((withBasis D (bβ β)).a N) j) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-- `D^e_{ββ} ≥ κ N^d` eventually (`thm5b'_diag`). -/
theorem diag_last_lower (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    ∃ κ > 0, ∀ᶠ N in atTop, κ * Nh D N ^ d ≤ gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) := by
  set I : ℝ := ∫ u in closedBall (0 : Freq d) (D.c * π),
    (2 * Real.log (‖u‖ / (D.c * π)) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2
  have hI : 0 < I := by
    have h : 0 < ∫ u in closedBall (0 : Freq d) (D.c * π), PhiB (eβ β 0) (ℓ β 0) β D.c u ^ 2 :=
      integral_PhiB_sq_pos (Mo.gcHyp) (A.ell_continuousOn 0) Mo.gamma_zero
    have e : (fun u => PhiB (eβ β 0) (ℓ β 0) β D.c u ^ 2) =
        fun u => (2 * Real.log (‖u‖ / (D.c * π)) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2 := by
      funext u; unfold PhiB; ring
    rw [e] at h; exact h
  have hμ : μ 0 ≠ 0 := Mo.positivity.mu0_ne
  have hL : 0 < D.L := Mo.design.L_pos
  have hc : 0 < D.c := Mo.design.c_pos
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  set κ : ℝ := μ 0 ^ 2 * (1 / 4) * (D.L / (2 * π) / (D.c * π)) ^ d * I
  have hκ : 0 < κ := by positivity
  refine ⟨κ, hκ, ?_⟩
  have hratio := (thm5b'_diag (μ := μ) R Mo A).eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  filter_upwards [hratio] with N hN
  have hhN := hh N
  set den := μ 0 ^ 2 * (1 / 2) * (D.L / (2 * π * D.h N)) ^ d * I
  have hden : 0 < den := by positivity
  have hG : den / 2 ≤ gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) := by
    have := (lt_div_iff₀ hden).1 hN
    linarith
  refine le_trans (le_of_eq ?_) hG
  simp only [κ, den, Nh, div_pow, mul_pow]
  field_simp
  ring

/-- `N^{2a}(1+N)^{2θ}/(κN^d) → 0` for `2a + 2θ < d`. -/
lemma rate_ratio_tendsto {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {a θ κ C : ℝ} {d : ℕ} (hκ : 0 < κ)
    (hθ : 0 ≤ θ) (had : 2 * a + 2 * θ < d) :
    Tendsto (fun N => C * (1 + R N) ^ (2 * θ) / (κ * R N ^ d) * R N ^ (2 * a)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N => C * 2 ^ (2 * θ) / κ * R N ^ (-((d : ℝ) - 2 * a - 2 * θ))) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show 0 < (d : ℝ) - 2 * a - 2 * θ by linarith)).comp hR
    simpa using this.const_mul (C * 2 ^ (2 * θ) / κ)
  have hb : Tendsto (fun N => |C| * 2 ^ (2 * θ) / κ * R N ^ (-((d : ℝ) - 2 * a - 2 * θ))) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show 0 < (d : ℝ) - 2 * a - 2 * θ by linarith)).comp hR
    simpa using this.const_mul (|C| * 2 ^ (2 * θ) / κ)
  clear hlim
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hb
  filter_upwards [hR.eventually_ge_atTop 1] with N hN
  have hR0 : 0 < R N := by linarith
  have h1 : (1 + R N) ^ (2 * θ) ≤ (2 * R N) ^ (2 * θ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have e : (2 * R N) ^ (2 * θ) / (κ * R N ^ d) * R N ^ (2 * a) =
      2 ^ (2 * θ) / κ * R N ^ (-((d : ℝ) - 2 * a - 2 * θ)) := by
    rw [Real.mul_rpow (by norm_num) hR0.le, ← Real.rpow_natCast]
    have : R N ^ (-((d : ℝ) - 2 * a - 2 * θ)) = R N ^ (2 * θ) * R N ^ (2 * a) / R N ^ (d : ℝ) := by
      rw [← Real.rpow_add hR0, ← Real.rpow_sub hR0]; congr 1; ring
    rw [this]; field_simp
  have hpos : 0 ≤ (1 + R N) ^ (2 * θ) / (κ * R N ^ d) * R N ^ (2 * a) := by positivity
  simp only [Function.comp]
  rw [show C * (1 + R N) ^ (2 * θ) / (κ * R N ^ d) * R N ^ (2 * a) =
    C * ((1 + R N) ^ (2 * θ) / (κ * R N ^ d) * R N ^ (2 * a)) by ring, abs_mul, abs_of_nonneg hpos]
  calc |C| * ((1 + R N) ^ (2 * θ) / (κ * R N ^ d) * R N ^ (2 * a))
      ≤ |C| * ((2 * R N) ^ (2 * θ) / (κ * R N ^ d) * R N ^ (2 * a)) := by gcongr
    _ = _ := by rw [e]; ring

/-- The pilot stays in `[β - ρ, β + ρ]` with probability `→ 1`. -/
lemma pilot_mem_prob (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (X : ∀ N, Ω N → ℝ) (hβ : IsLittleOP P atTop (fun N ω => X N ω - β) (pilotRateH D)) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun N => P N {ω | |X N ω - β| < ρ}ᶜ) atTop (𝓝 0) := by
  have h1 : IsLittleOP P atTop (fun N ω => X N ω - β) 1 :=
    hβ.trans_isBigO ((pilotRateH_tendsto Mo).isBigO_one ℝ)
  have h2 := (tendstoInProb_zero_iff.2 h1) ρ hρ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun N =>
    measure_mono fun ω hω => ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω ⊢
  simpa [Real.norm_eq_abs] using hω

/-- **G2 from a crude normalized rate for `μ̃`**: if `D_{jj}^{1/2}(μ̃_j - μ_j) = O_P(N^a)` with `a < d/2`, then
`(μ̃_j - μ_j)²·D^e_{ββ}{}^{-1}∑_k(∂_βB^h_j/B^h_0)²(β̃) →P 0`. -/
theorem g2_of_muRate (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D)) (j : Fin (J + 1))
    {a : ℝ} (ha : a < (d : ℝ) / 2)
    (hrate : IsBigOP P atTop (fun N ω => Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) j.castSucc) *
      (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - μ j)) (fun N => Nh D N ^ a)) :
    TendstoInProb P atTop (fun N ω =>
      (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - μ j) ^ 2 *
        ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
          ∑ k ∈ D.K N, (dBh D bβ N (βt N (ξ N ω).ofLp) j k / Bh D bβ N (βt N (ξ N ω).ofLp) 0 k) ^ 2)) 0 := by
  obtain ⟨hlo, hhi⟩ := A.mem
  have h2β := Mo.two_beta
  set m := min (min (β - lo) (hi - β)) (min ((2 * β - d) / 2) (((d : ℝ) - 2 * a) / 2))
  have hm : 0 < m := lt_min (lt_min (sub_pos.2 hlo) (sub_pos.2 hhi))
    (lt_min (by linarith) (by linarith))
  have hm1 : m ≤ β - lo := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ hi - β := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ (2 * β - d) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm4 : m ≤ ((d : ℝ) - 2 * a) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set ρ := m / 32
  have hρ : 0 < ρ := by positivity
  have hlo' : lo < β - ρ := by simp only [ρ]; linarith
  have hhi' : β + ρ < hi := by simp only [ρ]; linarith
  have hd : (d : ℝ) < 2 * (β - ρ) - ρ := by simp only [ρ]; linarith
  have had : 2 * a + 2 * (4 * ρ + ρ) < d := by simp only [ρ]; linarith
  obtain ⟨C, hC⟩ := g2_weight_le (μ := μ) R Mo A hρ.le hlo' hhi' hρ hd j
  obtain ⟨κ, hκ, hκev⟩ := diag_last_lower (μ := μ) R Mo A
  have hNpos : ∀ N, 0 < Nh D N := fun N =>
    div_pos (mul_pos Mo.design.c_pos Real.pi_pos) (Mo.design.h_pos N)
  set dN : ℕ → ℝ := fun N => C * (1 + Nh D N) ^ (2 * (4 * ρ + ρ)) / (κ * Nh D N ^ d)
  set Z : ∀ N, Ω N → ℝ := fun N ω => Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) j.castSucc) *
      (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - μ j)
  have hZ2 : IsBigOP P atTop (fun N ω => Z N ω * Z N ω) (fun N => Nh D N ^ a * Nh D N ^ a) :=
    hrate.of_norm_le_mul hrate 1 (Eventually.of_forall fun N ω => by
      rw [one_mul, norm_mul])
  have hlim : Tendsto (fun N => dN N * (Nh D N ^ a * Nh D N ^ a)) atTop (𝓝 0) := by
    refine (rate_ratio_tendsto (C := C) (Nh_tendsto Mo) hκ (by positivity) had).congr fun N => ?_
    simp only [dN]
    rw [← Real.rpow_add (hNpos N), two_mul a]
  have hL := hZ2.scale_tendsto hlim
  rw [tendstoInProb_zero_iff]
  refine isLittleOP_of_le_on (fun N => {ω | |βt N (ξ N ω).ofLp - β| < ρ})
    (pilot_mem_prob Mo (fun N ω => βt N (ξ N ω).ofLp) hβ hρ) ?_ hL
  filter_upwards [hC, hκev] with N hCN hκN ω hω
  have hx : βt N (ξ N ω).ofLp ∈ Icc (β - ρ) (β + ρ) := by
    rw [abs_lt] at hω; exact ⟨by linarith, by linarith⟩
  set S := ∑ k ∈ D.K N, (dBh D bβ N (βt N (ξ N ω).ofLp) j k / Bh D bβ N (βt N (ξ N ω).ofLp) 0 k) ^ 2
  set Dl := gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))
  set Dj := gramDiag (D.K N) (aE D bβ N μ β) j.castSucc
  set e := muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - μ j
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSle : S ≤ C * (1 + Nh D N) ^ (2 * (4 * ρ + ρ)) * Dj := hCN _ hx
  have hκ0 : 0 < κ * Nh D N ^ d := mul_pos hκ (pow_pos (hNpos N) d)
  have hDl : 0 < Dl := lt_of_lt_of_le hκ0 hκN
  have hDj : 0 ≤ Dj := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlhs : 0 ≤ e ^ 2 * ((Real.sqrt Dl)⁻¹ ^ 2 * S) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hlhs, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  have hZ : Z N ω * Z N ω = Dj * e ^ 2 := by
    simp only [Z]
    rw [show Real.sqrt Dj * e * (Real.sqrt Dj * e) = Real.sqrt Dj ^ 2 * e ^ 2 by ring, Real.sq_sqrt hDj]
  rw [hZ, inv_pow, Real.sq_sqrt hDl.le]
  have h1 : Dl⁻¹ * S ≤ (κ * Nh D N ^ d)⁻¹ * (C * (1 + Nh D N) ^ (2 * (4 * ρ + ρ)) * Dj) :=
    mul_le_mul (inv_anti₀ hκ0 hκN) hSle hS0 (inv_nonneg.2 hκ0.le)
  calc e ^ 2 * (Dl⁻¹ * S) ≤ e ^ 2 * ((κ * Nh D N ^ d)⁻¹ * (C * (1 + Nh D N) ^ (2 * (4 * ρ + ρ)) * Dj)) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = dN N * (Dj * e ^ 2) := by simp only [dN]; ring

/-- **The Gram half of HS0 from the pilot rate and a crude `μ̃` rate** (G1 and the G2 weight proved). -/
theorem hcT0_tendsto_of_muRate (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D))
    (hrate : ∃ a < (d : ℝ) / 2, ∀ j, IsBigOP P atTop (fun N ω =>
      Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) j.castSucc) *
        (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - μ j)) (fun N => Nh D N ^ a)) :
    TendstoInProb P atTop (fun N ω => toPi (HcT0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
      (toPi (gridGec (eβ β) (ℓ β 0) β γ D.c)) := by
  obtain ⟨a, ha, h⟩ := hrate
  exact hcT0_tendsto_of_G2 R Mo A ξ βt hβ fun j => g2_of_muRate R Mo A ξ βt hβ j ha (h j)

end Microergodic.C5b

import MLEJets.GridTaper.Companion5bG1
/-!
# Companion Theorem 5(b), HS (Gram part), G1: the sum over `𝒦_N`

(supplement `app:unknownbeta`, Proposition `onestep`, steps (a), (c).)

* `g1_sum_tendsto`: with `M_{N,k,l} = C_g(1+|k|)^{-γ'_l+θ}`, `0 ≤ 2θ < d/2`,
  `r_N² ∑_k ∑_l (D^e_{ll})^{-1}M_{N,k,l}² → 0` (envelope mass `∑_{𝒦_N}|k|^{-2γ_j} = O(D_{jj})`, `#𝒦_N = O(D^e_{ββ})`,
  and `r_N²(1+cπ/h)^{2θ} → 0`);
* **`hcT0_tendsto_of_G2`**: the Gram half of HS0 from the pilot rate and G2 only (G1 is now proved).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- Pointwise step: `((√D)⁻¹ C X^{-g+θ})² ≤ C²(1+R)^{2θ}·‖k‖^{-2g}/D` for `0 < ‖k‖ ≤ R`, `X = 1+‖k‖`. -/
lemma g1_term_le {D0 Cg g θ n R : ℝ} (hD : 0 < D0) (hg : 0 ≤ g) (hθ : 0 ≤ θ) (hn : 0 < n) (hnR : n ≤ R) :
    ((Real.sqrt D0)⁻¹ * (Cg * (1 + n) ^ (-g + θ))) ^ 2 ≤
      Cg ^ 2 * (1 + R) ^ (2 * θ) * (n ^ (-(2 * g)) / D0) := by
  have hX : 0 < 1 + n := by linarith
  have e : ((Real.sqrt D0)⁻¹ * (Cg * (1 + n) ^ (-g + θ))) ^ 2 =
      Cg ^ 2 * ((1 + n) ^ (-(2 * g)) * (1 + n) ^ (2 * θ)) / D0 := by
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hD.le, ← Real.rpow_natCast ((1 + n) ^ (-g + θ)),
      ← Real.rpow_mul hX.le, ← Real.rpow_add hX]
    push_cast
    rw [show (-g + θ) * 2 = -(2 * g) + 2 * θ by ring]
    field_simp
  rw [e]
  have h1 : (1 + n) ^ (-(2 * g)) ≤ n ^ (-(2 * g)) :=
    Real.rpow_le_rpow_of_nonpos hn (by linarith) (by linarith)
  have h2 : (1 + n) ^ (2 * θ) ≤ (1 + R) ^ (2 * θ) :=
    Real.rpow_le_rpow hX.le (by linarith) (by linarith)
  have : (1 + n) ^ (-(2 * g)) * (1 + n) ^ (2 * θ) ≤ n ^ (-(2 * g)) * (1 + R) ^ (2 * θ) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  calc Cg ^ 2 * ((1 + n) ^ (-(2 * g)) * (1 + n) ^ (2 * θ)) / D0
      ≤ Cg ^ 2 * (n ^ (-(2 * g)) * (1 + R) ^ (2 * θ)) / D0 := by gcongr
    _ = _ := by ring

/-- **G1, the sum**: `r_N² ∑_k ∑_l (D^e_{ll})^{-1}(C_g(1+|k|)^{-γ'_l+θ})² → 0` for `0 ≤ 2θ < d/2`. -/
theorem g1_sum_tendsto (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθd : 2 * θ < (d : ℝ) / 2) (Cg : ℝ) :
    Tendsto (fun N => pilotRateH D N ^ 2 * ∑ k ∈ D.K N, ∑ l,
      ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ *
        (Cg * (1 + ‖freqPt D.L k‖) ^ (-(snoc γ 0 l) + θ))) ^ 2) atTop (𝓝 0) := by
  have hL := Mo.design.L_pos
  have hK0 := Mo.design.K0_pos
  have hdiag := aE_diag_tendsto R Mo A
  have hRN : Tendsto (Nh D) atTop atTop := Nh_tendsto Mo
  have hr := Mo.diagRate_of_pos (Mo.gridRegJ.toRestJ2 Mo).diag_rate_pos
  set Rn : ℕ → ℝ := fun N => D.c * π / D.h N
  set T : (Fin d → ℤ) → Fin (J + 2) → ℕ → ℝ := fun k l N =>
    ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ *
        (Cg * (1 + ‖freqPt D.L k‖) ^ (-(snoc γ 0 l) + θ))) ^ 2
  -- per-coordinate bounds
  have hl : ∀ l : Fin (J + 2), ∃ E, ∀ᶠ N in atTop,
      ∑ k ∈ D.K N, T k l N ≤ Cg ^ 2 * (1 + Rn N) ^ (2 * θ) * E := by
    intro l
    induction l using Fin.lastCases with
    | last =>
      obtain ⟨C, hC⟩ := card_K_le_gramDiag_last (μ := μ) R Mo A
      refine ⟨C, ?_⟩
      filter_upwards [hC, (hdiag (Fin.last _)).eventually_gt_atTop 0] with N hN hD
      set Dl := gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _)
      have hk : ∀ k ∈ D.K N, T k (Fin.last _) N ≤ Cg ^ 2 * (1 + Rn N) ^ (2 * θ) * (1 / Dl) := by
        intro k hk
        have hn : 0 < ‖freqPt D.L k‖ := by
          have hk' : k ∈ (withBasis D (bβ β)).K N := hk
          rw [Mo.K_eq, GaussianLean.mem_freqSet hL] at hk'; exact lt_of_lt_of_le hK0 hk'.2.1
        have hkR : ‖freqPt D.L k‖ ≤ Rn N := Mo.norm_freq_le hk
        have := g1_term_le (Cg := Cg) (D0 := Dl) hD (le_refl 0) hθ hn hkR
        simp only [T, snoc_last]
        simpa [Real.rpow_zero] using this
      refine (Finset.sum_le_sum hk).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have h0 : 0 ≤ Cg ^ 2 * (1 + Rn N) ^ (2 * θ) := by
        have : 0 ≤ Rn N := div_nonneg (mul_nonneg Mo.design.c_pos.le Real.pi_pos.le) (Mo.design.h_pos N).le
        positivity
      calc ((D.K N).card : ℝ) * (Cg ^ 2 * (1 + Rn N) ^ (2 * θ) * (1 / Dl))
          = Cg ^ 2 * (1 + Rn N) ^ (2 * θ) * ((D.K N).card / Dl) := by ring
        _ ≤ Cg ^ 2 * (1 + Rn N) ^ (2 * θ) * C := by
          gcongr
          rw [div_le_iff₀ hD]; exact hN
    | cast j =>
      have hγj : 0 ≤ γ j := Mo.gamma_nonneg j
      have hγd : 2 * γ j ≤ d := by have := Mo.gamma_le j; linarith
      obtain ⟨B, hB⟩ := env_mass_freqSet Mo.d_pos hL hK0 hγj hγd hRN (Mo.envRate_le hr j)
      refine ⟨B, ?_⟩
      filter_upwards [hB, (hdiag j.castSucc).eventually_gt_atTop 0] with N hN hD
      set Dl := gramDiag (D.K N) (aE D bβ N μ β) j.castSucc
      have hk : ∀ k ∈ D.K N, T k j.castSucc N ≤
          Cg ^ 2 * (1 + Rn N) ^ (2 * θ) * (‖freqPt D.L k‖ ^ (-(2 * γ j)) / Dl) := by
        intro k hk
        have hn : 0 < ‖freqPt D.L k‖ := by
          have hk' : k ∈ (withBasis D (bβ β)).K N := hk
          rw [Mo.K_eq, GaussianLean.mem_freqSet hL] at hk'; exact lt_of_lt_of_le hK0 hk'.2.1
        have hkR : ‖freqPt D.L k‖ ≤ Rn N := Mo.norm_freq_le hk
        have := g1_term_le (Cg := Cg) (D0 := Dl) hD hγj hθ hn hkR
        simp only [T, snoc_castSucc]
        exact this
      refine (Finset.sum_le_sum hk).trans ?_
      rw [← Finset.mul_sum, ← Finset.sum_div]
      have h0 : 0 ≤ Cg ^ 2 * (1 + Rn N) ^ (2 * θ) := by
        have : 0 ≤ Rn N := div_nonneg (mul_nonneg Mo.design.c_pos.le Real.pi_pos.le) (Mo.design.h_pos N).le
        positivity
      refine mul_le_mul_of_nonneg_left ?_ h0
      rw [div_le_iff₀ hD]
      have e : Dl = gramDiag ((withBasis D (bβ β)).K N) ((withBasis D (bβ β)).a N) j :=
        gramDiag_aE_castSucc D bβ μ β N j
      rw [e]
      have hK := Mo.K_eq N
      simp only [Nh] at hN
      rw [hK]
      exact hN
  choose E hE using hl
  have hlim : Tendsto (fun N => pilotRateH D N ^ 2 * (1 + D.c * π / D.h N) ^ (2 * θ) *
      (Cg ^ 2 * ∑ l, E l)) atTop (𝓝 0) := by
    have := (pilotRateH_sq_mul_tendsto Mo (by linarith) hθd).mul_const (Cg ^ 2 * ∑ l, E l)
    rwa [zero_mul] at this
  refine squeeze_zero' (Eventually.of_forall fun N => mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _)) ?_ hlim
  filter_upwards [eventually_all.2 hE] with N hN
  rw [Finset.sum_comm]
  calc pilotRateH D N ^ 2 * ∑ l, ∑ k ∈ D.K N, T k l N
      ≤ pilotRateH D N ^ 2 * ∑ l, Cg ^ 2 * (1 + Rn N) ^ (2 * θ) * E l :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hN l) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- **The Gram half of HS0 from the pilot rate and G2 only** (G1 proved: `gradmDeriv_le`, `g1_sum_tendsto`, with
`ρ = η = m/32`, `m = min(β-lo, hi-β, (2β-d)/2, d/2)`). -/
theorem hcT0_tendsto_of_G2 (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D))
    (hμ : ∀ j, TendstoInProb P atTop (fun N ω =>
      (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - μ j) ^ 2 *
        ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
          ∑ k ∈ D.K N, (dBh D bβ N (βt N (ξ N ω).ofLp) j k / Bh D bβ N (βt N (ξ N ω).ofLp) 0 k) ^ 2)) 0) :
    TendstoInProb P atTop (fun N ω => toPi (HcT0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
      (toPi (gridGec (eβ β) (ℓ β 0) β γ D.c)) := by
  obtain ⟨hlo, hhi⟩ := A.mem
  have h2β := Mo.two_beta
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Mo.d_pos
  set m := min (min (β - lo) (hi - β)) (min ((2 * β - d) / 2) ((d : ℝ) / 2))
  have hm : 0 < m := lt_min (lt_min (sub_pos.2 hlo) (sub_pos.2 hhi))
    (lt_min (by linarith) (by linarith))
  have hm1 : m ≤ β - lo := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ hi - β := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ (2 * β - d) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm4 : m ≤ (d : ℝ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set ρ := m / 32
  have hρ : 0 < ρ := by positivity
  have hlo' : lo < β - ρ := by simp only [ρ]; linarith
  have hhi' : β + ρ < hi := by simp only [ρ]; linarith
  have hd : (d : ℝ) < 2 * (β - ρ) - ρ := by simp only [ρ]; linarith
  obtain ⟨Cg, -, h₁, hh₁, hG⟩ := gradmDeriv_le Mo A hρ.le hlo' hhi' hρ hd
  have hθ : 0 ≤ 8 * ρ + 2 * ρ := by positivity
  have hθd : 2 * (8 * ρ + 2 * ρ) < (d : ℝ) / 2 := by simp only [ρ]; linarith
  refine hcT0_tendsto_of_bound R Mo A ξ βt hβ
    (fun N k l => Cg * (1 + ‖freqPt D.L k‖) ^ (-(snoc γ 0 l) + (8 * ρ + 2 * ρ))) ?_
    (g1_sum_tendsto R Mo A hθ hθd Cg) hμ
  have hsmall : ∀ᶠ N in atTop, |pilotRateH D N| < ρ := by
    have := (pilotRateH_tendsto Mo).abs
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds hρ)
  have hh : ∀ᶠ N in atTop, D.h N ≤ h₁ :=
    (Mo.design.h_tendsto.eventually (gt_mem_nhds hh₁)).mono fun _ h => h.le
  filter_upwards [hsmall, hh] with N hN hhN k hk l x hx
  exact hG N hhN k hk x ⟨by linarith [hx.1], by linarith [hx.2]⟩ l

end Microergodic.C5b

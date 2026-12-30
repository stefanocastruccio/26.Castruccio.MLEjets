import MLEJets.NlBetaLower
import MLEJets.Constr2NoiseLog
import GaussianLean.Fourier.TaperInterior

/-!
# `prop:nlbeta`(a), lower bound: the Construction 2 data at `K'_n` with the logarithmic Rayleigh error

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a), *Lower bound*:

> "Use the construction of the proof of Proposition `prop:nlorders` […] with `K' = N_n/M` […] In Lemma
> `gd-lem:close` take `λ = n^c` […] So `ϵ ≤ n^{-c'}`, `ε_U ≤ Cϵ` […] and `d_k(s_β^{(K')}) ≤ Cϵ log(2+Ω)` by Lemma
> `lem:tv-close`(b) with the logarithmic weight […] since `|s_β^{(K')}(ω) − s_β^{(K')}(k)| ≤ C(1+|log{(1+|ω|)/(1+|k|)}|)`
> […] so for the logarithmic envelope system of `v_β s_β^{(K')}`, whose `m ≥ C|v_β|`, `d_k ≤ ε'm(k)` with
> `ε' = Cϵ log Ω → 0`."

Here the scale is `ε_n = h_n^a` (a power of the fill distance, the role of `n^{-c}`), and the logarithmic Rayleigh
error is `ϵ^L_n B(v, k)` with `B(v,k) = C_l(1 + log(1+|k|))∑_{b≠τ}|v_b|`, which holds for every score with the
logarithmic bound of `locDom` (`symb_logOsc`).

* `p1Cov`: the truth `f₀` on the design `xd` as `P1CovData` (to use `constr2_mixed_concrete`).
* `Dℓ0_even`, `symb_even`: the scores are even.
* `logW_le`, `integrable_logW_f0`: `W_k f₀ ∈ L¹`.
* **`symb_logOsc`**: `|s_v(ω) − s_v(k)| ≤ 2C_l(1 + log(1+|k|))∑_{b≠τ}|v_b| W_k(ω)^{1/2}`.
* **`nlbeta_pb_lower_asymp`**: for any family of envelope systems `(g'_{n,v}, m_{n,v}, o_{n,v})` of
  `s_v − c_{n,v}` with `m_{n,v}(k) ≥ c_m∑_{b≠τ}|v_b|` on `|k| ≤ K'_n`, there are a taper `χ`, `κ > 0`, `C_b, C_c` and
  `ε'_n → 0` such that for every `R ≥ 0`, `0 < η ≤ 1`, eventually for every jet direction `v`:
  `κ{(1−η)(∫_{ρ_n≤|ω|≤K'_n}s_v² − E_lat) − η⁻¹E_diag(ε'_n)} ≤ 2vᵀIₙv`.

What remains for `hlow` of `nlbeta_infoConcl`: the bookkeeping `E_lat, E_diag = o(B(v))` for the logarithmic envelope,
`∫_{1≤|ω|≤K'} s_v² ≥ cB(v)` (`ass:nlbeta`(ii)), and the band `|ω| ≤ ρ_n`. Coordinates with power envelopes
(`γ_a > 0`, e.g. the Matérn range in `d ≥ 4`) need `m(k) ≍ w_{γ_a}(k)`, for which the mixed clause of
`constr2_mixed_concrete` (power part `ε'_n∑B_aw_{γ_a}(k)`) is the input; here every non-`τ` coordinate is treated with
the logarithmic oscillation.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton MLEJets.QuClose

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `logW_k(ω) ≤ (1 + log(1+|k|))²(1 + log(1+|ω|))²`. -/
lemma logW_le (k ω : E) :
    logW k ω ≤ (1 + Real.log (1 + ‖k‖)) ^ 2 * (1 + Real.log (1 + ‖ω‖)) ^ 2 := by
  unfold logW
  have hω : 0 < 1 + ‖ω‖ := by positivity
  have hk : 0 < 1 + ‖k‖ := by positivity
  have lω : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  have lk : 0 ≤ Real.log (1 + ‖k‖) := Real.log_nonneg (by linarith [norm_nonneg k])
  have habs : |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| ≤ Real.log (1 + ‖ω‖) + Real.log (1 + ‖k‖) := by
    rw [Real.log_div hω.ne' hk.ne', abs_le]; constructor <;> linarith
  have h1 : 1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| ≤ (1 + Real.log (1 + ‖k‖)) * (1 + Real.log (1 + ‖ω‖)) := by
    nlinarith [mul_nonneg lk lω]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h1 2

lemma sqrt_logW_eq (k ω : E) : Real.sqrt (logW k ω) = 1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| := by
  unfold logW; rw [Real.sqrt_sq (by positivity)]

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

lemma f0_integrable : Integrable P.f0 := P.integrable_exp _ _

/-- `W_k f₀ ∈ L¹`. -/
lemma integrable_logW_f0 (k : E) : Integrable fun ω => logW k ω * P.f0 ω := by
  have hint := (integrable_logPow_mul (d := d) 2 P.dim_lt).const_mul ((1 + Real.log (1 + ‖k‖)) ^ 2 * P.C0)
  refine hint.mono' (((MLEJets.TvClose.measurable_logW k).mul P.f0_meas).aestronglyMeasurable)
    (Eventually.of_forall fun ω => ?_)
  have hW0 : 0 ≤ logW k ω := zero_le_one.trans (MLEJets.TvClose.one_le_logW k ω)
  have hf0 : 0 ≤ P.f0 ω := (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hW0 hf0)]
  have h1 := logW_le k ω
  have h2 : P.f0 ω ≤ P.C0 * (1 + ‖ω‖) ^ (-(2 * P.β0)) := P.hi ω
  have hp : 0 ≤ (1 + ‖ω‖) ^ (-(2 * P.β0)) := by positivity
  calc logW k ω * P.f0 ω ≤ ((1 + Real.log (1 + ‖k‖)) ^ 2 * (1 + Real.log (1 + ‖ω‖)) ^ 2) *
        (P.C0 * (1 + ‖ω‖) ^ (-(2 * P.β0))) := mul_le_mul h1 h2 hf0 (by positivity)
    _ = _ := by ring

/-- The scores at the truth are even. -/
lemma Dℓ0_even (ω : E) : P.Dℓ P.ϑ0 P.η0 (-ω) = P.Dℓ P.ϑ0 P.η0 ω := by
  have h : (fun t => P.ℓ t P.η0 (-ω)) = fun t => P.ℓ t P.η0 ω := funext fun t => P.even t P.η0 ω
  have h2 := P.d1 P.ϑ0 P.η0 ω
  rw [← h] at h2
  exact (P.d1 P.ϑ0 P.η0 (-ω)).unique h2

lemma f0_even (ω : E) : P.f0 (-ω) = P.f0 ω := by simp only [f0, P.even]

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

lemma symb_even (n : ℕ) (vj : Fin q → ℝ) (ω : E) : P.symb L n vj (-ω) = P.symb L n vj ω := by
  simp only [symb, P.Dℓ0_even]

/-- **The logarithmic oscillation of the centred symbol**: there is `C_l ≥ 0` with
`|s_v(ω) − s_v(k)| ≤ 2C_l(1 + log(1+|k|))∑_{b≠τ}|v_b| W_k(ω)^{1/2}`. -/
theorem symb_logOsc : ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ (n : ℕ) (vj : Fin q → ℝ) (k ω : E),
    |P.symb L n vj ω - P.symb L n vj k| ≤
      2 * (Cl * (1 + Real.log (1 + ‖k‖)) * ∑ b ∈ Finset.univ.erase P.iτ, |vj b|) * Real.sqrt (logW k ω) := by
  obtain ⟨ε, hε, Kl, s', hs', hK⟩ := P.locDom P.ϑ0 P.η0
  have hK0 : 0 ≤ Kl := by
    have := (Real.exp_pos (P.ℓ P.ϑ0 P.η0 0)).le.trans (hK P.ϑ0 (mem_ball_self hε) 0).1
    have h1 : 0 < (1 + ‖(0 : E)‖) ^ (-s') := by positivity
    exact nonneg_of_mul_nonneg_left this h1
  refine ⟨Kl, hK0, fun n vj k ω => ?_⟩
  have hω : 0 < 1 + ‖ω‖ := by positivity
  have hk : 0 < 1 + ‖k‖ := by positivity
  set lr := |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|
  have lk : 0 ≤ Real.log (1 + ‖k‖) := Real.log_nonneg (by linarith [norm_nonneg k])
  have hlω : Real.log (1 + ‖ω‖) ≤ Real.log (1 + ‖k‖) + lr := by
    have : Real.log ((1 + ‖ω‖) / (1 + ‖k‖)) ≤ lr := le_abs_self _
    rw [Real.log_div hω.ne' hk.ne'] at this; linarith
  have hb : ∀ b, |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) - P.Dℓ P.ϑ0 P.η0 k (Pi.single b 1)| ≤
      2 * (Kl * (1 + Real.log (1 + ‖k‖))) * (1 + lr) := fun b => by
    have h1 := (hK P.ϑ0 (mem_ball_self hε) ω).2 b
    have h2 := (hK P.ϑ0 (mem_ball_self hε) k).2 b
    have := abs_sub (P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)) (P.Dℓ P.ϑ0 P.η0 k (Pi.single b 1))
    have hlr : 0 ≤ lr := abs_nonneg _
    nlinarith [mul_nonneg hK0 hlr, mul_nonneg hK0 lk, mul_nonneg (mul_nonneg hK0 lk) hlr]
  rw [P.symb_eq_split, P.symb_eq_split, sqrt_logW_eq]
  have e : (vj P.iτ + 2 * vj P.iβ * L n + ∑ b ∈ Finset.univ.erase P.iτ, vj b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)) -
      (vj P.iτ + 2 * vj P.iβ * L n + ∑ b ∈ Finset.univ.erase P.iτ, vj b * P.Dℓ P.ϑ0 P.η0 k (Pi.single b 1)) =
      ∑ b ∈ Finset.univ.erase P.iτ, vj b * (P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) - P.Dℓ P.ϑ0 P.η0 k (Pi.single b 1)) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [abs_mul]
  calc |vj b| * |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) - P.Dℓ P.ϑ0 P.η0 k (Pi.single b 1)|
      ≤ |vj b| * (2 * (Kl * (1 + Real.log (1 + ‖k‖))) * (1 + lr)) :=
        mul_le_mul_of_nonneg_left (hb b) (abs_nonneg _)
    _ = _ := by ring

/-- The truth `f₀` on the design `xd` as `P1CovData` (no jet coordinates; only `f₀` and `xd` are used). -/
def p1Cov : Bridge.P1CovData 0 ℝ d where
  K := K
  x := xd
  η0 := 0
  F _ _ _ := P.f0
  f0 := P.f0
  F_zero _ := rfl
  f0_pos _ := Real.exp_pos _
  f0_meas := P.f0_meas
  F_int _ _ _ := P.f0_integrable
  F_meas _ _ _ := P.f0_meas

open MLEJets.Part1Lower GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin GaussianLean.L2Compression in
set_option maxHeartbeats 2000000 in
/-- **`prop:nlbeta`(a), lower bound, asymptotic form** on the noisy model with the smoothness as a coordinate: the
Construction 2 data at `K'_n` (`constr2_mixed_concrete`, logarithmic Rayleigh error `ϵ^L_nB(v,k)`, `symb_logOsc`)
fed into `nlbeta_pb_lower_fixed`. For any family of envelope systems of `s_v − c_{n,v}` whose `m` dominates
`c_m∑_{b≠τ}|v_b|` on `|k| ≤ K'_n`, eventually for every jet direction:
`κ{(1−η)(∫_{ρ_n≤|ω|≤K'_n}s_v² − E_lat) − η⁻¹E_diag(ε'_n)} ≤ 2vᵀIₙv`, `ε'_n → 0`. The design hypotheses are fill
distance `h_n → 0` on a set with nonempty interior, `K'_n ≤ h_n^{-(1-a)}` (`a = closeExp d m`), and
`h_n^d(1+K'_n)^{2β₀}` bounded (`lem:tv-noise`, `K' = N_n/M`). -/
theorem nlbeta_pb_lower_asymp_K2r (hd : 1 ≤ d) (A : P2Atoms (q + 1) r K) (hii : SlowVar P.f0)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : True)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKp0 : ∀ᶠ n in atTop, 0 ≤ Kp n)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop)
    (Cs : ℝ) (c : ℕ → (Fin (q + 1) → ℝ) → ℝ) (g' mm o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S : Set E), EnvSys S (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, c n v + g' n v ω = P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm : ℝ} (hcm : 0 < cm)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n → cm * ∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)| ≤ mm n v ω) :
    ∃ (χ : E → ℝ) (Lc κ Cb Cc : ℝ) (ε' : ℕ → ℝ), IsTaper χ ∧ 0 < Lc ∧ 0 < κ ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧
      Tendsto ε' atTop (𝓝 0) ∧ ∀ R : ℝ, 0 ≤ R → ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ n in atTop,
      ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      κ * ((1 - η) * ((∫ ω in closedAnnulus (ρ n) (Kp n), P.symb L n (fun b => v (Fin.castSucc b)) ω ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / Lc)) (ρ n) (Kp n) (c n v) (mm n v) (o n v)) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) (2 * P.β0 + (d : ℝ) / 2) R) (ε' n) (ρ n) (Kp n)
              (mm n v) (o n v)) ≤
        2 * (v ⬝ᵥ (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 *ᵥ v)) := by
  classical
  -- the taper
  obtain ⟨c0, hc0⟩ := hDi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c0 hc0
  obtain ⟨χ, hχ, hχs, hχ01, hχc, -⟩ := exists_taper c0 (r := ε / 4) (by positivity)
  set K₂ : Set E := closedBall c0 (ε / 2)
  have hK₂D : K₂ ⊆ D := (closedBall_subset_ball (by linarith)).trans (hball.trans interior_subset)
  have hK₂ : tsupport χ ⊆ interior K₂ :=
    hχs.trans ((ball_subset_ball (by linarith)).trans (interior_maximal ball_subset_closedBall isOpen_ball))
  obtain ⟨a0, Lc, hLc, hcube⟩ :=
    GaussianLean.TaperChristoffel.exists_cube_of_isBounded hχ.compact.isCompact.isBounded
  have hsupp : Function.support χ ⊆ cube a0 Lc := (subset_tsupport _).trans hcube
  have h1 : ∀ y, |χ y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(hχ01 y).1], (hχ01 y).2⟩
  have hne : ∃ y, χ y ≠ 0 := ⟨c0, by rw [hχc]; exact one_ne_zero⟩
  have hfill' : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist ((P.p1Cov K xd).x n i) y ≤ h n := by
    filter_upwards [hfill] with n hn y hy
    exact hn y (hK₂D hy)
  have hC0 : 0 < P.C0 := by
    have h := (P.lo 0).trans (P.hi 0)
    have : (0 : ℝ) < (1 + ‖(0 : E)‖) ^ (-(2 * P.β0)) := by positivity
    nlinarith [P.c0_pos]
  -- Construction 2 with the logarithmic Rayleigh clause
  obtain ⟨k, e, he, Wh', ε'p, εU, ϵL, CN, -, hεU0, hεU, hϵL0, hϵL, hϵLh, hCN, hC2⟩ :=
    constr2_mixed_concrete_K2r (P.p1Cov K xd) hd P.c0_pos hC0 P.dim_lt P.lo P.hi P.f0_even P.integrable_logW_f0
      hχ hne h1 a0 hLc hsupp hK₂ m hmd hβm (ι := Fin 0) (fun b => b.elim0) (fun b => b.elim0)
      (fun b => b.elim0) hx h hh hh0 hfill' ρ Kp hKp hKp0
  obtain ⟨Cl, hCl, hosc⟩ := P.symb_logOsc L
  -- `eq:pb-lower` at fixed `R`, `η`
  set CN' : ℝ := Real.sqrt (CN * CK)
  obtain ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, hfix⟩ := P.nlbeta_pb_lower_fixed L K xd Δ hΔ σ0sq hσ A hii hχ hne a0 hLc
    hsupp h1 (aτ := 2 * P.β0 + (d : ℝ) / 2) le_rfl Cs CN'
  -- `ε'_n = ϵ^L_n C_l(1 + log 2 + log(1/h_n))/c_m`
  set ε' : ℕ → ℝ := fun n => Cl / cm * ((1 + Real.log 2) * ϵL n + ϵL n * Real.log (1 / h n))
  have hε' : Tendsto ε' atTop (𝓝 0) := by
    have := ((hϵL.const_mul (1 + Real.log 2)).add hϵLh).const_mul (Cl / cm)
    simp only [mul_zero, add_zero] at this
    exact this
  refine ⟨χ, Lc, κ, Cb, Cc, ε', hχ, hLc, hκ, hCb, hCc, hε', fun R hR η hη0 hη1 => ?_⟩
  filter_upwards [hC2, hεU.eventually (ge_mem_nhds one_pos), hKpN,
    hρT.eventually_ge_atTop (max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / Lc))) 1)),
    hh0.eventually (ge_mem_nhds one_pos), hKp, hKp0] with n ⟨M', u, ut, hu1, hgram, hclose, hray, hnoise⟩ hεUn
    hKpNn hρn hh1 hKpn hKp0n v hv
  set vj : Fin q → ℝ := fun b => v (Fin.castSucc b)
  set Sv := ∑ b ∈ Finset.univ.erase P.iτ, |vj b|
  have hSv : 0 ≤ Sv := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hhn := hh n
  have hl0 : 0 ≤ Real.log (1 / h n) := Real.log_nonneg (by rw [le_div_iff₀ hhn]; linarith)
  set dk : E → ℝ := fun ω => ϵL n * (Cl * (1 + Real.log (1 + ‖ω‖)) * Sv)
  -- the whitening
  have hWu := Wh'.unit n
  have hWW : Wh'.W n * (Wh'.W n)ᵀ = specCov volume (xd n ∘ e n) P.f0 := Wh'.eq_f0 n
  -- the noise level
  have hεN : Real.sqrt (CN * h n ^ d * (1 + Kp n) ^ (2 * P.β0)) ≤ CN' := by
    refine Real.sqrt_le_sqrt ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hKpNn hCN
  refine hfix n v hv (k n) (e n) (he n) (Wh'.W n) (Wh'.W n)⁻¹ (Matrix.nonsing_inv_mul _ hWu)
    (Matrix.mul_nonsing_inv _ hWu) hWW M' (ρ n) (Kp n) R hR hρn u ut _ (εU n) hu1 hgram hclose hnoise
    (Real.sqrt_nonneg _) hεN (hεU0 n) hεUn (c n v) (ε' n) (g' n v) (mm n v) (o n v) dk (hgm n v) (hmm n v)
    (hom n v) (henv n v _) ?_ (hcg n v) ?_ η hη0 hη1
  · -- `d_k ≤ ε'_n m(k)` on the lattice
    rintro _ ⟨i, hi, rfl⟩
    have hik : ‖lcPt d (2 * Real.pi / Lc) i‖ ≤ Kp n := ((mem_annIdx (by positivity) i).1 hi).2
    have hm := hmlow n v _ hik
    have hKh : Kp n ≤ (h n)⁻¹ := by
      refine hKpn.trans ?_
      have := Real.rpow_le_rpow_of_exponent_ge hhn hh1 (show (-1 : ℝ) ≤ -(1 - closeExp d m) by
        have : 0 ≤ closeExp d m := by unfold closeExp; positivity
        linarith)
      rwa [Real.rpow_neg_one] at this
    have hlog : Real.log (1 + ‖lcPt d (2 * Real.pi / Lc) i‖) ≤ Real.log 2 + Real.log (1 / h n) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      have : 1 ≤ (h n)⁻¹ := one_le_inv_iff₀.2 ⟨hhn, hh1⟩
      rw [one_div]; linarith
    have hϵ := hϵL0 n
    calc dk (lcPt d (2 * Real.pi / Lc) i) = ϵL n * (Cl * (1 + Real.log (1 + ‖lcPt d (2 * Real.pi / Lc) i‖)) * Sv) :=
          rfl
      _ ≤ ϵL n * (Cl * (1 + Real.log 2 + Real.log (1 / h n)) * Sv) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCl) hSv) hϵ
      _ = ε' n * (cm * Sv) := by simp only [ε']; field_simp
      _ ≤ ε' n * mm n v (lcPt d (2 * Real.pi / Lc) i) := by
          refine mul_le_mul_of_nonneg_left hm ?_
          simp only [ε']; positivity
  · -- the Rayleigh clause
    intro i
    have hk := hosc n vj (lat Lc i.1)
    have hlk : 0 ≤ Real.log (1 + ‖lat Lc i.1‖) := Real.log_nonneg (by linarith [norm_nonneg (lat Lc i.1)])
    have hBpos : 0 ≤ Cl * (1 + Real.log (1 + ‖lat Lc i.1‖)) * Sv :=
      mul_nonneg (mul_nonneg hCl (by linarith)) hSv
    have H := hray i (fun _ => 0) (P.symb L n vj) (fun b => b.elim0)
      (Cl * (1 + Real.log (1 + ‖lat Lc i.1‖)) * Sv) measurable_const (P.symb_meas L n vj) (fun _ => rfl)
      (P.symb_even L n vj) (fun b => b.elim0) (fun ω => by simp) hBpos (hk · )
    simp only [zero_add, Finset.univ_eq_empty, Finset.sum_empty, mul_zero] at H
    refine H.trans (le_of_eq ?_)
    simp only [dk]
    rfl

open MLEJets.Part1Lower GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin GaussianLean.L2Compression in
set_option linter.unusedVariables false in
/-- **`prop:nlbeta`(a), lower bound, asymptotic form** on the noisy model with the smoothness as a coordinate: the
Construction 2 data at `K'_n` (`constr2_mixed_concrete`, logarithmic Rayleigh error `ϵ^L_nB(v,k)`, `symb_logOsc`)
fed into `nlbeta_pb_lower_fixed`. For any family of envelope systems of `s_v − c_{n,v}` whose `m` dominates
`c_m∑_{b≠τ}|v_b|` on `|k| ≤ K'_n`, eventually for every jet direction:
`κ{(1−η)(∫_{ρ_n≤|ω|≤K'_n}s_v² − E_lat) − η⁻¹E_diag(ε'_n)} ≤ 2vᵀIₙv`, `ε'_n → 0`. The design hypotheses are fill
distance `h_n → 0` on a set with nonempty interior, `K'_n ≤ h_n^{-(1-a)}` (`a = closeExp d m`), and
`h_n^d(1+K'_n)^{2β₀}` bounded (`lem:tv-noise`, `K' = N_n/M`). -/
theorem nlbeta_pb_lower_asymp (hd : 1 ≤ d) (A : P2Atoms (q + 1) r K) (hii : SlowVar P.f0)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (xd n))
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKp0 : ∀ᶠ n in atTop, 0 ≤ Kp n)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop)
    (Cs : ℝ) (c : ℕ → (Fin (q + 1) → ℝ) → ℝ) (g' mm o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S : Set E), EnvSys S (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, c n v + g' n v ω = P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm : ℝ} (hcm : 0 < cm)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n → cm * ∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)| ≤ mm n v ω) :
    ∃ (χ : E → ℝ) (Lc κ Cb Cc : ℝ) (ε' : ℕ → ℝ), IsTaper χ ∧ 0 < Lc ∧ 0 < κ ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧
      Tendsto ε' atTop (𝓝 0) ∧ ∀ R : ℝ, 0 ≤ R → ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ n in atTop,
      ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      κ * ((1 - η) * ((∫ ω in closedAnnulus (ρ n) (Kp n), P.symb L n (fun b => v (Fin.castSucc b)) ω ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / Lc)) (ρ n) (Kp n) (c n v) (mm n v) (o n v)) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) (2 * P.β0 + (d : ℝ) / 2) R) (ε' n) (ρ n) (Kp n)
              (mm n v) (o n v)) ≤
        2 * (v ⬝ᵥ (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 *ᵥ v)) :=
  nlbeta_pb_lower_asymp_K2r P L K xd Δ hΔ σ0sq hσ hd A hii hDi trivial m hmd hβm h hh hh0 hfill Kp hKp hKp0 hKpN ρ hρT Cs c g' mm o hgm hmm hom henv hcg hcm hmlow

end NlBetaFamily

end MLEJets.NlBeta

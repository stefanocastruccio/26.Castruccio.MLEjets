import MLEJets.NlBetaLowerAsymp
import MLEJets.Bridge.NlBetaMixedBook_53d

/-!
# `prop:nlbeta`(a), lower bound: Construction 2 at `K'_n` with the mixed Rayleigh error

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a), *Lower bound*: "`d_k ≤ Cϵm(k)` for power envelopes, and
`d_k(s_β^{(K')}) ≤ Cϵ log(2+Ω)` [...] so for the logarithmic envelope system of `v_βs_β^{(K')}`, whose `m ≥ C|v_β|`,
`d_k ≤ ε'm(k)`".

`nlbeta_pb_lower_asymp` (`NlBetaLowerAsymp`) treats every non-`τ` coordinate with the logarithmic oscillation, so its
envelope must dominate `c_m Σ_{b≠τ}|v_b|`. Here the non-`τ` coordinates are split into a set `S` of power
coordinates (`|s_b| ≤ C_pw_{γ_b}`, `0 ≤ 2γ_b ≤ d`; the Matérn range in `d ≥ 4`) and the logarithmic ones, and the
mixed clause of `constr2_mixed_concrete_K2r` (power part `ε'_nΣ_bB_bw_{γ_b}(k)`) is used for `S`:

* `svL_53d` (`Σ_{b≠τ, b∉S}|v_b|`), `powEnv_53d` (`Σ_{b∈S}|v_b|w_{γ_b}`).
* `sumDℓ_logOsc_53d`: the logarithmic oscillation of `Σ_{b∈T}v_bs_b` for any `T`.
* **`nlbeta_pb_lower_asymp_53d`**: as `nlbeta_pb_lower_asymp`, with the mixed lower envelope
  `c_m(Σ_{b∉S}|v_b| + Σ_{b∈S}|v_b|w_{γ_b}) ≤ m`. With `S = ∅` the hypotheses are those of
  `nlbeta_pb_lower_asymp` (see `nlbeta_jet_lower_of_53d` in `NlBetaMixedSpecial_53d` for the derived old theorem).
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

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- `Σ_{b≠τ, b∉S}|v_b|`: the size of the logarithmic part of a jet direction. -/
def svL_53d (S : Finset (Fin q)) (vj : Fin q → ℝ) : ℝ := ∑ b ∈ Finset.univ.erase P.iτ \ S, |vj b|

/-- `Σ_{b∈S}|v_b|(1+|ω|)^{-γ_b}`: the power part of the envelope of a jet direction. -/
def powEnv_53d (S : Finset (Fin q)) (γ : Fin q → ℝ) (vj : Fin q → ℝ) (ω : E) : ℝ :=
  ∑ b ∈ S, |vj b| * (1 + ‖ω‖) ^ (-γ b)

lemma svL_nonneg_53d (S : Finset (Fin q)) (vj : Fin q → ℝ) : 0 ≤ P.svL_53d S vj :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma powEnv_nonneg_53d (S : Finset (Fin q)) (γ : Fin q → ℝ) (vj : Fin q → ℝ) (ω : E) :
    0 ≤ powEnv_53d S γ vj ω :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (by positivity)

lemma svL_empty_53d (vj : Fin q → ℝ) : P.svL_53d ∅ vj = ∑ b ∈ Finset.univ.erase P.iτ, |vj b| := by
  simp [svL_53d]

lemma powEnv_empty_53d (γ : Fin q → ℝ) (vj : Fin q → ℝ) (ω : E) : powEnv_53d ∅ γ vj ω = 0 := by
  simp [powEnv_53d]

/-- **The logarithmic oscillation of `Σ_{b∈T}v_bs_b`**: there is `C_l ≥ 0` with
`|Σ_{b∈T}v_b(s_b(ω) − s_b(k))| ≤ 2C_l(1 + log(1+|k|))Σ_{b∈T}|v_b| W_k(ω)^{1/2}` for every `T`. -/
theorem sumDℓ_logOsc_53d : ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ (T : Finset (Fin q)) (vj : Fin q → ℝ) (k ω : E),
    |∑ b ∈ T, vj b * (P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) - P.Dℓ P.ϑ0 P.η0 k (Pi.single b 1))| ≤
      2 * (Cl * (1 + Real.log (1 + ‖k‖)) * ∑ b ∈ T, |vj b|) * Real.sqrt (logW k ω) := by
  obtain ⟨ε, hε, Kl, s', hs', hK⟩ := P.locDom P.ϑ0 P.η0
  have hK0 : 0 ≤ Kl := by
    have := (Real.exp_pos (P.ℓ P.ϑ0 P.η0 0)).le.trans (hK P.ϑ0 (mem_ball_self hε) 0).1
    have h1 : 0 < (1 + ‖(0 : E)‖) ^ (-s') := by positivity
    exact nonneg_of_mul_nonneg_left this h1
  refine ⟨Kl, hK0, fun T vj k ω => ?_⟩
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
  rw [sqrt_logW_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [abs_mul]
  calc |vj b| * |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) - P.Dℓ P.ϑ0 P.η0 k (Pi.single b 1)|
      ≤ |vj b| * (2 * (Kl * (1 + Real.log (1 + ‖k‖))) * (1 + lr)) :=
        mul_le_mul_of_nonneg_left (hb b) (abs_nonneg _)
    _ = _ := by ring

/-- The centred symbol minus its power part: `s_v − Σ_{b∈S}v_bs_b = (v_τ + 2v_βLₙ) + Σ_{b≠τ, b∉S}v_bs_b`. -/
lemma symb_sub_pow_53d (L : ℕ → ℝ) (S : Finset (Fin q)) (hSτ : P.iτ ∉ S) (n : ℕ) (vj : Fin q → ℝ) (ω : E) :
    P.symb L n vj ω - ∑ b ∈ S, vj b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) =
      (vj P.iτ + 2 * vj P.iβ * L n) +
        ∑ b ∈ Finset.univ.erase P.iτ \ S, vj b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) := by
  have hsub : S ⊆ Finset.univ.erase P.iτ := fun b hb =>
    Finset.mem_erase.2 ⟨fun h => hSτ (h ▸ hb), Finset.mem_univ _⟩
  rw [P.symb_eq_split, ← Finset.sum_sdiff hsub]
  ring

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

open MLEJets.Part1Lower GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin GaussianLean.L2Compression in
set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(a), lower bound, asymptotic form, mixed power/logarithmic envelopes** (see the module
docstring). -/
theorem nlbeta_pb_lower_asymp_53d (hd : 1 ≤ d) (A : P2Atoms (q + 1) r K) (hii : SlowVar P.f0)
    {D : Set E} (hDi : (interior D).Nonempty)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKp0 : ∀ᶠ n in atTop, 0 ≤ Kp n)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop)
    (S : Finset (Fin q)) (hSτ : P.iτ ∉ S) (γ : Fin q → ℝ) (hγ : ∀ b ∈ S, 0 ≤ γ b ∧ 2 * γ b ≤ d)
    {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hpow : ∀ b ∈ S, ∀ ω : E, |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)| ≤ Cp * (1 + ‖ω‖) ^ (-γ b))
    (Cs : ℝ) (c : ℕ → (Fin (q + 1) → ℝ) → ℝ) (g' mm o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S' : Set E), EnvSys S' (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, c n v + g' n v ω = P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm : ℝ} (hcm : 0 < cm)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n →
      cm * (P.svL_53d S (fun b => v (Fin.castSucc b)) + powEnv_53d S γ (fun b => v (Fin.castSucc b)) ω) ≤
        mm n v ω) :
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
  -- Construction 2 with the mixed Rayleigh clause, power coordinates `S`
  obtain ⟨k, e, he, Wh', ε'p, εU, ϵL, CN, hε'p, hεU0, hεU, hϵL0, hϵL, hϵLh, hCN, hC2⟩ :=
    constr2_mixed_concrete_K2r (P.p1Cov K xd) hd P.c0_pos hC0 P.dim_lt P.lo P.hi P.f0_even P.integrable_logW_f0
      hχ hne h1 a0 hLc hsupp hK₂ m hmd hβm (ι := ↥S) (fun b => γ b.1) (fun b => (hγ b.1 b.2).1)
      (fun b => (hγ b.1 b.2).2) trivial h hh hh0 hfill' ρ Kp hKp hKp0
  obtain ⟨Cl, hCl, hosc⟩ := P.sumDℓ_logOsc_53d
  -- `eq:pb-lower` at fixed `R`, `η`
  set CN' : ℝ := Real.sqrt (CN * CK)
  obtain ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, hfix⟩ := P.nlbeta_pb_lower_fixed L K xd Δ hΔ σ0sq hσ A hii hχ hne a0 hLc
    hsupp h1 (aτ := 2 * P.β0 + (d : ℝ) / 2) le_rfl Cs CN'
  -- `ε'_n = (|ε'^p_n|C_p + ϵ^L_nC_l(1 + log 2 + log(1/h_n)))/c_m`
  set ε' : ℕ → ℝ := fun n => (|ε'p n| * Cp + Cl * ((1 + Real.log 2) * ϵL n + ϵL n * Real.log (1 / h n))) / cm
  have hε' : Tendsto ε' atTop (𝓝 0) := by
    have := (((hε'p.abs).mul_const Cp).add (((hϵL.const_mul (1 + Real.log 2)).add hϵLh).const_mul Cl)).div_const cm
    simp only [abs_zero, zero_mul, mul_zero, add_zero, zero_div] at this
    exact this
  refine ⟨χ, Lc, κ, Cb, Cc, ε', hχ, hLc, hκ, hCb, hCc, hε', fun R hR η hη0 hη1 => ?_⟩
  filter_upwards [hC2, hεU.eventually (ge_mem_nhds one_pos), hKpN,
    hρT.eventually_ge_atTop (max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / Lc))) 1)),
    hh0.eventually (ge_mem_nhds one_pos), hKp, hKp0] with n ⟨M', u, ut, hu1, hgram, hclose, hray, hnoise⟩ hεUn
    hKpNn hρn hh1 hKpn hKp0n v hv
  set vj : Fin q → ℝ := fun b => v (Fin.castSucc b)
  set SvL := P.svL_53d S vj
  have hSvL : 0 ≤ SvL := P.svL_nonneg_53d S vj
  have hhn := hh n
  have hl0 : 0 ≤ Real.log (1 / h n) := Real.log_nonneg (by rw [le_div_iff₀ hhn]; linarith)
  set dk : E → ℝ := fun ω => ε'p n * ∑ i : ↥S, Cp * |vj i.1| * (1 + ‖ω‖) ^ (-γ i.1) +
    ϵL n * (Cl * (1 + Real.log (1 + ‖ω‖)) * SvL)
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
    set kk := lcPt d (2 * Real.pi / Lc) i
    have hik : ‖kk‖ ≤ Kp n := ((mem_annIdx (by positivity) i).1 hi).2
    have hm := hmlow n v _ hik
    have hKh : Kp n ≤ (h n)⁻¹ := by
      refine hKpn.trans ?_
      have := Real.rpow_le_rpow_of_exponent_ge hhn hh1 (show (-1 : ℝ) ≤ -(1 - closeExp d m) by
        have : 0 ≤ closeExp d m := by unfold closeExp; positivity
        linarith)
      rwa [Real.rpow_neg_one] at this
    have hlog : Real.log (1 + ‖kk‖) ≤ Real.log 2 + Real.log (1 / h n) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      have : 1 ≤ (h n)⁻¹ := one_le_inv_iff₀.2 ⟨hhn, hh1⟩
      rw [one_div]; linarith
    have hϵ := hϵL0 n
    have hPE : ∑ i : ↥S, Cp * |vj i.1| * (1 + ‖kk‖) ^ (-γ i.1) = Cp * powEnv_53d S γ vj kk := by
      rw [powEnv_53d, Finset.mul_sum]
      rw [Finset.sum_coe_sort S (fun b => Cp * |vj b| * (1 + ‖kk‖) ^ (-γ b))]
      exact Finset.sum_congr rfl fun b _ => by ring
    have hPE0 := powEnv_nonneg_53d S γ vj kk
    have e1 : ε'p n * ∑ i : ↥S, Cp * |vj i.1| * (1 + ‖kk‖) ^ (-γ i.1) ≤ |ε'p n| * Cp * powEnv_53d S γ vj kk := by
      rw [hPE, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hCp) hPE0
    have e2 : ϵL n * (Cl * (1 + Real.log (1 + ‖kk‖)) * SvL) ≤
        Cl * ((1 + Real.log 2) * ϵL n + ϵL n * Real.log (1 / h n)) * SvL := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith : 1 + Real.log (1 + ‖kk‖) ≤ 1 + Real.log 2 + Real.log (1 / h n)) hCl) hSvL) hϵ
      calc _ ≤ ϵL n * (Cl * (1 + Real.log 2 + Real.log (1 / h n)) * SvL) := this
        _ = _ := by ring
    have hX : 0 ≤ |ε'p n| * Cp := by positivity
    have hY : 0 ≤ Cl * ((1 + Real.log 2) * ϵL n + ϵL n * Real.log (1 / h n)) := by positivity
    have hεm : ε' n * cm = |ε'p n| * Cp + Cl * ((1 + Real.log 2) * ϵL n + ϵL n * Real.log (1 / h n)) := by
      simp only [ε']; field_simp
    have hε'0 : 0 ≤ ε' n := by simp only [ε']; positivity
    calc dk kk = ε'p n * ∑ i : ↥S, Cp * |vj i.1| * (1 + ‖kk‖) ^ (-γ i.1) +
          ϵL n * (Cl * (1 + Real.log (1 + ‖kk‖)) * SvL) := rfl
      _ ≤ |ε'p n| * Cp * powEnv_53d S γ vj kk +
          Cl * ((1 + Real.log 2) * ϵL n + ϵL n * Real.log (1 / h n)) * SvL := add_le_add e1 e2
      _ ≤ (ε' n * cm) * (SvL + powEnv_53d S γ vj kk) := by
          rw [hεm]; nlinarith [mul_nonneg hX hSvL, mul_nonneg hY hPE0]
      _ = ε' n * (cm * (SvL + powEnv_53d S γ vj kk)) := by ring
      _ ≤ ε' n * mm n v kk := mul_le_mul_of_nonneg_left hm hε'0
  · -- the Rayleigh clause
    intro i
    set kk := lat Lc i.1
    have hlk : 0 ≤ Real.log (1 + ‖kk‖) := Real.log_nonneg (by linarith [norm_nonneg kk])
    have hBpos : 0 ≤ Cl * (1 + Real.log (1 + ‖kk‖)) * SvL :=
      mul_nonneg (mul_nonneg hCl (by linarith)) hSvL
    set g₁ : E → ℝ := fun ω => ∑ b ∈ S, vj b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)
    set g₂ : E → ℝ := fun ω => (vj P.iτ + 2 * vj P.iβ * L n) +
      ∑ b ∈ Finset.univ.erase P.iτ \ S, vj b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)
    have hg : ∀ ω, g₁ ω + g₂ ω = P.symb L n vj ω := fun ω => by
      have := P.symb_sub_pow_53d L S hSτ n vj ω
      simp only [g₁, g₂]; linarith
    have hg₁m : Measurable g₁ :=
      Finset.measurable_sum _ fun b _ => measurable_const.mul (P.measurable_Dℓ _ _ _)
    have hg₂m : Measurable g₂ :=
      measurable_const.add (Finset.measurable_sum _ fun b _ => measurable_const.mul (P.measurable_Dℓ _ _ _))
    have hg₁e : ∀ ω, g₁ (-ω) = g₁ ω := fun ω => by simp only [g₁, P.Dℓ0_even]
    have hg₂e : ∀ ω, g₂ (-ω) = g₂ ω := fun ω => by simp only [g₂, P.Dℓ0_even]
    have hg₁b : ∀ ω, |g₁ ω| ≤ ∑ b : ↥S, Cp * |vj b.1| * (1 + ‖ω‖) ^ (-γ b.1) := fun ω => by
      rw [Finset.sum_coe_sort S (fun b => Cp * |vj b| * (1 + ‖ω‖) ^ (-γ b))]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
      rw [abs_mul]
      calc |vj b| * |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)| ≤ |vj b| * (Cp * (1 + ‖ω‖) ^ (-γ b)) :=
            mul_le_mul_of_nonneg_left (hpow b hb ω) (abs_nonneg _)
        _ = _ := by ring
    have hg₂o : ∀ ω, |g₂ ω - g₂ kk| ≤ 2 * (Cl * (1 + Real.log (1 + ‖kk‖)) * SvL) * Real.sqrt (logW kk ω) :=
      fun ω => by
        have := hosc (Finset.univ.erase P.iτ \ S) vj kk ω
        have e : g₂ ω - g₂ kk = ∑ b ∈ Finset.univ.erase P.iτ \ S,
            vj b * (P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) - P.Dℓ P.ϑ0 P.η0 kk (Pi.single b 1)) := by
          simp only [g₂, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, mul_sub]
        rw [e]; exact this
    have H := hray i g₁ g₂ (fun b => Cp * |vj b.1|) (Cl * (1 + Real.log (1 + ‖kk‖)) * SvL) hg₁m hg₂m hg₁e hg₂e
      (fun b => mul_nonneg hCp (abs_nonneg _)) hg₁b hBpos hg₂o
    simp only [hg] at H
    exact H
end NlBetaFamily

end MLEJets.NlBeta

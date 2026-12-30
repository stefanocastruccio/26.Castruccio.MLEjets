import MLEJets.NlBetaQuUpper

/-!
# `prop:quorders` with unknown smoothness: `QuPbInputs` and Assumption `ass:info` on separated quasi-uniform designs

Paper: `supp/part1.tex` l.613-618 (`prop:quorders`, smoothness unknown: "the score symbols satisfy […]
Assumption `ass:nlbeta`(i)–(ii) in the coordinates centred at `L = (1/d)log n`. Then
`vᵀIₙv ≥ c Σ_av_a²∫_{|ω|≤n^{1/d}}m_a²` […] If `Tₙ` satisfies the whole of Assumption `ass:quasi`, […] Assumption
`ass:info` holds, with the smoothness known or unknown"), proof l.619-635; `cor:verify`(d) l.256-257 ("With unknown
smoothness, Assumption `ass:info` holds if moreover the points are at least `cn^{-1/d}` apart and Assumption
`ass:nlbeta`(i)–(ii) holds").

* `qN_at`: at one `n`, `Σ_av_a²∫_{|ω|<n^{1/d}}m_a² ≤ C(l, B)Q` when `lK = n^{1/d}` and `|Lₙ − log K| ≤ B`.
* `qdiv_at`: at one `n`, `Σ_av_a² ≤ (3 + 8B²)(c² + v_β²) + Σ_b(mkP v)_b²`.
* **`nlbetaN_quPbInputs`**: `Part1Partials.QuPbInputs` for the noiseless model with the smoothness as a coordinate,
  in centred coordinates, on any design whose fill distance on a set with nonempty interior is `≤ C_fn^{-1/d}`
  (first part of `ass:quasi`), under `ass:nlbeta`(i)–(ii) (see `nlbetaN_pb_qu`, `nlbetaN_gram`) and
  `|Lₙ − (1/d)log n| ≤ B_L`.
* **`nlbetaN_quorders`**: `prop:quorders` with the smoothness unknown, i.e. the lower bound
  `vᵀIₙv ≥ cΣ_av_a²∫_{|ω|<n^{1/d}}m_a²` and, on designs moreover `c_sn^{-1/d}`-separated in a bounded set, the
  whole of Assumption `ass:info`: `I_{n,aa} ≥ c∫m_a²`, `λ_min(Γₙ) ≥ c` (`Γₙ = ΔₙIₙΔₙ`, `Δₙ = diag(Iₙ)^{-1/2}`),
  `∫m_β⁴dμ_T ≤ Cn` and the points `n^{-C}` apart.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.R1 MLEJets.Part1Lower GaussianLean.Taper

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

lemma sum_sq_split (v : Fin q → ℝ) :
    ∑ a, v a ^ 2 = v P.iτ ^ 2 + v P.iβ ^ 2 + ∑ b, P.mkP v b ^ 2 := by
  rw [P.sum_split3 (fun a => v a ^ 2)]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold mkP
  split_ifs <;> simp

/-- `Σ_av_a² ≤ (3 + 8B²)(c² + v_β²) + Σ_b(mkP v)_b²` when `c = v_τ + 2v_β(L − log K)`, `|L − log K| ≤ B`. -/
lemma qdiv_at (v : Fin q → ℝ) {Ln K B : ℝ} (hB : |Ln - Real.log K| ≤ B) :
    ∑ a, v a ^ 2 ≤ (3 + 8 * B ^ 2) * ((v P.iτ + 2 * v P.iβ * (Ln - Real.log K)) ^ 2 + v P.iβ ^ 2) +
      ∑ b, P.mkP v b ^ 2 := by
  rw [P.sum_sq_split]
  set c0 := v P.iτ + 2 * v P.iβ * (Ln - Real.log K)
  have hvτ : v P.iτ = c0 - 2 * v P.iβ * (Ln - Real.log K) := by simp only [c0]; ring
  have hsq : (Ln - Real.log K) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
  have h1 : v P.iτ ^ 2 ≤ 2 * c0 ^ 2 + 8 * B ^ 2 * v P.iβ ^ 2 := by
    rw [hvτ]
    nlinarith [sq_nonneg (c0 + 2 * v P.iβ * (Ln - Real.log K)), sq_nonneg (v P.iβ),
      mul_le_mul_of_nonneg_left hsq (sq_nonneg (v P.iβ))]
  nlinarith [sq_nonneg c0, sq_nonneg (v P.iβ), sq_nonneg B, mul_nonneg (sq_nonneg B) (sq_nonneg (v P.iβ))]

lemma vτ_sq_le (v : Fin q → ℝ) {Ln K B : ℝ} (hB : |Ln - Real.log K| ≤ B) :
    v P.iτ ^ 2 ≤ 2 * (v P.iτ + 2 * v P.iβ * (Ln - Real.log K)) ^ 2 + 8 * B ^ 2 * v P.iβ ^ 2 := by
  set c0 := v P.iτ + 2 * v P.iβ * (Ln - Real.log K)
  have hvτ : v P.iτ = c0 - 2 * v P.iβ * (Ln - Real.log K) := by simp only [c0]; ring
  have hsq : (Ln - Real.log K) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
  rw [hvτ]
  nlinarith [sq_nonneg (c0 + 2 * v P.iβ * (Ln - Real.log K)), sq_nonneg (v P.iβ),
    mul_le_mul_of_nonneg_left hsq (sq_nonneg (v P.iβ))]

set_option maxHeartbeats 2000000 in
/-- **The envelope integrals against `Q`** at one `n` (see the module docstring). -/
lemma qN_at (hd : 0 < d) (Kd : ℕ → ℕ) (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b) (n : ℕ) (hn : 1 ≤ Kd n)
    (v : Fin q → ℝ) {l K Ln B : ℝ} (hl : 1 ≤ l) (hK1 : 1 ≤ K) (hlK : l * K = (Kd n : ℝ) ^ ((d : ℝ)⁻¹))
    (hB : |Ln - Real.log K| ≤ B)
    (hbig : ∀ b, (∫ ω in (closedAnnulus 0 1 : Set E), wP (γ b) ω ^ 2) ≤ bSqP d (γ b) K) :
    ∑ a, v a ^ 2 * P.menvβ Kd γ n a ≤
      l ^ d * (2 * volume.real (ball (0 : E) 1) + 8 * B ^ 2 * volume.real (ball (0 : E) 1) +
        (2 + 2 * 2) ^ 2 * (∫ w in closedBall (0 : E) 1, ‖w‖ ^ (-(1 / 2 : ℝ))) + 2) *
      (((v P.iτ + 2 * v P.iβ * (Ln - Real.log K)) ^ 2 + v P.iβ ^ 2) * K ^ d +
        ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) K) := by
  classical
  haveI : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  set V1 := volume.real (ball (0 : E) 1)
  have hV1 : 0 ≤ V1 := measureReal_nonneg
  set C2 := (2 + 2 * 2 : ℝ) ^ 2 * (∫ w in closedBall (0 : E) 1, ‖w‖ ^ (-(1 / 2 : ℝ)))
  have hC2 : 0 ≤ C2 := mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_closedBall
    fun w _ => by positivity)
  set c0 := v P.iτ + 2 * v P.iβ * (Ln - Real.log K)
  have hn1 : (1 : ℝ) ≤ Kd n := by exact_mod_cast hn
  have hKd : (Kd n : ℝ) = l ^ d * K ^ d := by
    rw [← mul_pow, hlK, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hd.ne']
  have hlKd : 0 ≤ l ^ d * K ^ d := by positivity
  -- the three kinds of envelope integrals
  have hmτ : P.menvβ Kd γ n P.iτ = l ^ d * K ^ d * V1 := by
    unfold menvβ mfun; simp only [ite_true, one_pow]
    rw [integral_ball_one hd, hKd]
  have hmβ : P.menvβ Kd γ n P.iβ ≤ C2 * (l ^ d * K ^ d) := by
    unfold menvβ mfun; simp only [ite_eq_right P.τβ.symm, ite_true]
    have hint : IntegrableOn (fun ω : E => MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 2)
        (closedBall (0 : E) ((Kd n : ℝ) ^ (1 / (d : ℝ)))) :=
      ((Wendland.continuous_mBeta (d := d) (by linarith : (0 : ℝ) < (Kd n : ℝ)) d).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
    have h1 : ∫ ω in ball (0 : E) ((Kd n : ℝ) ^ ((d : ℝ)⁻¹)), MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 2 ≤
        ∫ ω in closedBall (0 : E) ((Kd n : ℝ) ^ (1 / (d : ℝ))), MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 2 := by
      rw [one_div] at hint ⊢
      exact setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_closedBall fun ω _ => sq_nonneg _)
        (Eventually.of_forall ball_subset_closedBall)
    have h2 := Wendland.integral_mBeta_pow_le (d := d) hd (k := 2) (by norm_num) hn1
    rw [← hKd]
    push_cast at h2
    exact h1.trans h2
  have hmb : ∀ b, b ≠ P.iτ → b ≠ P.iβ → P.menvβ Kd γ n b ≤ 2 * l ^ d * bSqP d (γ b) K := fun b h1 h2 => by
    unfold menvβ mfun; simp only [ite_eq_right h1, ite_eq_right h2]
    rw [← hlK]
    have h3 := Part1Lower.ball_scale_le_bSqP (d := d) (hγ b) hl hK1
    have e : (fun ω : E => wP (γ b) ω ^ 2) = fun ω => MLEJets.Bridge.wN (γ b) ‖ω‖ ^ 2 :=
      funext fun ω => Part1Lower.wP_sq_eq_wN_sq _ _
    rw [e]
    refine h3.trans ?_
    have := hbig b
    have hl0 : 0 ≤ l ^ d := by positivity
    nlinarith
  -- assembly
  rw [P.sum_split3 (fun a => v a ^ 2 * P.menvβ Kd γ n a), hmτ]
  have hvτ := P.vτ_sq_le v hB
  have hS : ∑ b, (if b = P.iτ ∨ b = P.iβ then 0 else v b ^ 2 * P.menvβ Kd γ n b) ≤
      2 * l ^ d * ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) K := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : b = P.iτ ∨ b = P.iβ
    · have : P.mkP v b = 0 := by simp only [mkP, hb, ite_true]
      simp [this, hb]
    · have hm : P.mkP v b = v b := by simp only [mkP, hb, ite_false]
      rw [ite_eq_right hb, hm]
      push Not at hb
      have := mul_le_mul_of_nonneg_left (hmb b hb.1 hb.2) (sq_nonneg (v b))
      linarith
  have hβ' := mul_le_mul_of_nonneg_left hmβ (sq_nonneg (v P.iβ))
  have hτ' : v P.iτ ^ 2 * (l ^ d * K ^ d * V1) ≤ (2 * c0 ^ 2 + 8 * B ^ 2 * v P.iβ ^ 2) * (l ^ d * K ^ d * V1) :=
    mul_le_mul_of_nonneg_right hvτ (by positivity)
  have hSb : 0 ≤ ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) K :=
    Finset.sum_nonneg fun b _ => mul_nonneg (sq_nonneg _) (bSqP_nonneg' _ _)
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg _
  have hX : 0 ≤ l ^ d * K ^ d := hlKd
  have hY : 0 ≤ l ^ d := pow_nonneg (by linarith) d
  set M := 2 * V1 + 8 * B ^ 2 * V1 + C2 + 2
  set S := ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) K
  have h8 : 0 ≤ 8 * B ^ 2 * V1 := mul_nonneg (mul_nonneg (by norm_num) hB2) hV1
  have g1 : 0 ≤ (M - 2 * V1) * (c0 ^ 2 * (l ^ d * K ^ d)) :=
    mul_nonneg (by simp only [M]; linarith) (mul_nonneg (sq_nonneg _) hX)
  have g2 : 0 ≤ (M - (8 * B ^ 2 * V1 + C2)) * (v P.iβ ^ 2 * (l ^ d * K ^ d)) :=
    mul_nonneg (by simp only [M]; linarith) (mul_nonneg (sq_nonneg _) hX)
  have g3 : 0 ≤ (M - 2) * (l ^ d * S) := mul_nonneg (by simp only [M]; linarith) (mul_nonneg hY hSb)
  have e : l ^ d * M * ((c0 ^ 2 + v P.iβ ^ 2) * K ^ d + S) =
      M * (c0 ^ 2 * (l ^ d * K ^ d)) + M * (v P.iβ ^ 2 * (l ^ d * K ^ d)) + M * (l ^ d * S) := by ring
  have e2 : (2 * c0 ^ 2 + 8 * B ^ 2 * v P.iβ ^ 2) * (l ^ d * K ^ d * V1) + v P.iβ ^ 2 * (C2 * (l ^ d * K ^ d)) +
      2 * l ^ d * S = 2 * V1 * (c0 ^ 2 * (l ^ d * K ^ d)) + (8 * B ^ 2 * V1 + C2) * (v P.iβ ^ 2 * (l ^ d * K ^ d)) +
        2 * (l ^ d * S) := by ring
  rw [e]
  nlinarith

/-- The scale identities on a quasi-uniform design: with `h = C'K_m^{-1/d}`, `K = t/h`, `n = Kₙ ≥ 1`:
`(C'/t)K = n^{1/d}` and `log K = log t − log C' + (1/d)log n`. -/
lemma scale_id (hd : 0 < d) {Ch' t : ℝ} (hCh' : 0 < Ch') (ht : 0 < t) {nn : ℝ} (hn : 1 ≤ nn) :
    Ch' / t * (t / (Ch' * nn ^ (-(1 / (d : ℝ))))) = nn ^ ((d : ℝ)⁻¹) ∧
      Real.log (t / (Ch' * nn ^ (-(1 / (d : ℝ))))) = Real.log t - Real.log Ch' + Real.log nn / d := by
  have hn0 : 0 < nn := by linarith
  have hp : 0 < nn ^ (-(1 / (d : ℝ))) := Real.rpow_pos_of_pos hn0 _
  constructor
  · rw [Real.rpow_neg hn0.le, one_div]
    field_simp
  · rw [Real.log_div ht.ne' (by positivity), Real.log_mul hCh'.ne' hp.ne', Real.log_rpow hn0]
    ring

set_option maxHeartbeats 4000000 in
/-- **`QuPbInputs` for the smoothness unknown** (see the module docstring). -/
theorem nlbetaN_quPbInputs (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (hii : SlowVar P.f0)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) :
    ∃ (Q Sfull : ℝ → ℕ → (Fin q → ℝ) → ℝ) (τ : ℝ → ℝ) (ε₀ : ℝ),
      Part1Partials.QuPbInputs (P.Iβ L Kd x hx) (P.menvβ Kd γ) Q Sfull (fun ε _ => Sfull ε) τ ε₀ := by
  classical
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  set Ch' : ℝ := max Ch 1
  have hCh' : 1 ≤ Ch' := le_max_right _ _
  have hCh0 : 0 < Ch' := by linarith
  set Km : ℕ → ℝ := fun n => max ((Kd n : ℕ) : ℝ) 1
  have hKm0 : ∀ n, 0 < Km n := fun n => lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKmT : Tendsto Km atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) hK
  set h : ℕ → ℝ := fun n => Ch' * Km n ^ (-(1 / (d : ℝ)))
  have hh : ∀ n, 0 < h n := fun n => mul_pos hCh0 (Real.rpow_pos_of_pos (hKm0 n) _)
  have hh0 : Tendsto h atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / d)).comp hKmT).const_mul Ch'
    simpa [h] using this
  have hfill' : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ h n := by
    filter_upwards [hfill, hK.eventually_ge_atTop 1] with n hn hn1 y hy
    obtain ⟨i, hi⟩ := hn y hy
    refine ⟨i, hi.trans ?_⟩
    simp only [h, Km, max_eq_left hn1]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
  have hy : Tendsto (fun n => 1 / h n) atTop atTop := by
    have := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hh⟩)
    refine this.congr fun n => ?_
    simp
  set ρ : ℕ → ℝ := fun n => max 2 (Real.log (1 / h n))
  have hρT : Tendsto ρ atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right _ _) (Real.tendsto_log_atTop.comp hy)
  have hρK : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ρ n ≤ c / h n := fun c hc => by
    have hlog : Tendsto (fun n => Real.log (1 / h n) / (c * (1 / h n) + 0)) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop c 0 1 hc.ne').comp hy
      simpa [Function.comp_def] using this
    have hcy : Tendsto (fun n => c * (1 / h n)) atTop atTop := hy.const_mul_atTop hc
    filter_upwards [hlog.eventually (ge_mem_nhds one_pos), hcy.eventually_ge_atTop 2, hy.eventually_gt_atTop 0]
      with n h1 h2 h3
    have e : c / h n = c * (1 / h n) := by ring
    rw [e]
    refine max_le h2 ?_
    have hp : 0 < c * (1 / h n) + 0 := by positivity
    rw [div_le_one hp] at h1; linarith
  obtain ⟨κ, Cq, ε₀, εc, τf, hκ, hCq, hε₀, hτf, hεc, Hpb⟩ :=
    P.nlbetaN_pb_qu hd L Kd x hx hii γ hγ hsdiff hsenv hsgrad hβgrad hDi h hh hh0 hfill' ρ hρT hρK
  obtain ⟨c₁, hc₁, Hgr⟩ := P.nlbetaN_gram hd L γ hγ (fun b => (hsdiff b).continuous) hsenv hgr hbl h hh hh0
  refine ⟨fun ε n v => ((v P.iτ + 2 * v P.iβ * (L n - Real.log (εc ε / h n))) ^ 2 + v P.iβ ^ 2) *
      (εc ε / h n) ^ d + ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) (εc ε / h n),
    fun ε n v => ∫ ω in (closedAnnulus (ρ n) (εc ε / h n) : Set E), P.symb L n v ω ^ 2, τf, ε₀,
    ⟨hε₀, ⟨κ, Cq, hκ, hCq, fun ε hε hεle R hR η hη0 hη1 => Hpb ε hε hεle R hR η hη0 hη1⟩, hτf,
      fun ε _ _ R _ => ⟨0, Eventually.of_forall fun n v => by simp⟩,
      ⟨c₁, hc₁, fun ε hε hεle => Hgr (εc ε) (hεc ε hε hεle).1 (hεc ε hε hεle).2⟩, ?_, ?_⟩⟩
  · -- `qdiv`
    intro ε hε hεle C
    set t := εc ε
    have ht0 : 0 < t := (hεc ε hε hεle).1
    have ht2 : t ≤ 1 / 2 := (hεc ε hε hεle).2
    set B' := BL + |Real.log t| + |Real.log Ch'|
    have hKt : Tendsto (fun n => t / h n) atTop atTop := by
      have := hy.const_mul_atTop ht0
      refine this.congr fun n => ?_
      ring
    have hKd' : Tendsto (fun n => (t / h n) ^ d) atTop atTop :=
      (tendsto_pow_atTop (by omega)).comp hKt
    filter_upwards [hK.eventually_ge_atTop 1, hKd'.eventually_ge_atTop (|C| * (3 + 8 * B' ^ 2)),
      eventually_all.2 fun b => ((bSqP_tendsto_atTop hd0 (hγ b).1 (hγ b).2).comp hKt).eventually_ge_atTop |C|]
      with n hn1 hKC hbC v
    have hKm : Km n = Kd n := max_eq_left hn1
    have hB : |L n - Real.log (t / h n)| ≤ B' := by
      have := (scale_id hd0 hCh0 ht0 hn1).2
      simp only [h, hKm]
      rw [this]
      have e : L n - (Real.log t - Real.log Ch' + Real.log (Kd n) / d) =
          (L n - Real.log (Kd n) / d) - Real.log t + Real.log Ch' := by ring
      rw [e]
      calc _ ≤ |(L n - Real.log (Kd n) / d) - Real.log t| + |Real.log Ch'| := abs_add_le _ _
        _ ≤ |L n - Real.log (Kd n) / d| + |Real.log t| + |Real.log Ch'| := by
            gcongr; exact abs_sub _ _
        _ ≤ B' := by simp only [B']; linarith [hL n]
    have hq := P.qdiv_at v hB
    have hc0 : 0 ≤ (v P.iτ + 2 * v P.iβ * (L n - Real.log (t / h n))) ^ 2 + v P.iβ ^ 2 := by positivity
    have h1 : |C| * ((3 + 8 * B' ^ 2) * ((v P.iτ + 2 * v P.iβ * (L n - Real.log (t / h n))) ^ 2 + v P.iβ ^ 2)) ≤
        ((v P.iτ + 2 * v P.iβ * (L n - Real.log (t / h n))) ^ 2 + v P.iβ ^ 2) * (t / h n) ^ d := by
      rw [← mul_assoc, mul_comm]; exact mul_le_mul_of_nonneg_left hKC hc0
    have h2 : |C| * ∑ b, P.mkP v b ^ 2 ≤ ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) (t / h n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hbC b) (sq_nonneg _)
    have hS0 : 0 ≤ ∑ a, v a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc C * ∑ a, v a ^ 2 ≤ |C| * ∑ a, v a ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) hS0
      _ ≤ |C| * ((3 + 8 * B' ^ 2) * ((v P.iτ + 2 * v P.iβ * (L n - Real.log (t / h n))) ^ 2 + v P.iβ ^ 2) +
          ∑ b, P.mkP v b ^ 2) := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
      _ ≤ _ := by rw [mul_add]; exact add_le_add h1 h2
  · -- `qN`
    intro ε hε hεle
    set t := εc ε
    have ht0 : 0 < t := (hεc ε hε hεle).1
    have ht2 : t ≤ 1 / 2 := (hεc ε hε hεle).2
    set B' := BL + |Real.log t| + |Real.log Ch'|
    set l := Ch' / t
    have hl : 1 ≤ l := by rw [le_div_iff₀ ht0]; linarith
    have hKt : Tendsto (fun n => t / h n) atTop atTop := by
      have := hy.const_mul_atTop ht0
      refine this.congr fun n => ?_
      ring
    set Mc := l ^ d * (2 * volume.real (ball (0 : E) 1) + 8 * B' ^ 2 * volume.real (ball (0 : E) 1) +
        (2 + 2 * 2) ^ 2 * (∫ w in closedBall (0 : E) 1, ‖w‖ ^ (-(1 / 2 : ℝ))) + 2)
    have hMc : 0 < Mc := by
      have h1 : 0 ≤ volume.real (ball (0 : E) 1) := measureReal_nonneg
      have h2 : 0 ≤ ∫ w in closedBall (0 : E) 1, ‖w‖ ^ (-(1 / 2 : ℝ)) :=
        setIntegral_nonneg measurableSet_closedBall fun w _ => by positivity
      have hl0 : 0 < l ^ d := pow_pos (by linarith) d
      simp only [Mc]; positivity
    refine ⟨1 / Mc, by positivity, ?_⟩
    filter_upwards [hK.eventually_ge_atTop 1, hKt.eventually_ge_atTop 1,
      eventually_all.2 fun b => ((bSqP_tendsto_atTop hd0 (hγ b).1 (hγ b).2).comp hKt).eventually_ge_atTop
        (∫ ω in (closedAnnulus 0 1 : Set E), wP (γ b) ω ^ 2)]
      with n hn1 hK1 hbig v
    have hKm : Km n = Kd n := max_eq_left hn1
    have hsid := scale_id hd0 hCh0 ht0 hn1
    have hB : |L n - Real.log (t / h n)| ≤ B' := by
      simp only [h, hKm]
      rw [hsid.2]
      have e : L n - (Real.log t - Real.log Ch' + Real.log (Kd n) / d) =
          (L n - Real.log (Kd n) / d) - Real.log t + Real.log Ch' := by ring
      rw [e]
      calc _ ≤ |(L n - Real.log (Kd n) / d) - Real.log t| + |Real.log Ch'| := abs_add_le _ _
        _ ≤ |L n - Real.log (Kd n) / d| + |Real.log t| + |Real.log Ch'| := by
            gcongr; exact abs_sub _ _
        _ ≤ B' := by simp only [B']; linarith [hL n]
    have hlK : l * (t / h n) = (Kd n : ℝ) ^ ((d : ℝ)⁻¹) := by
      simp only [l, h, hKm]; exact hsid.1
    have hn1' : 1 ≤ Kd n := by exact_mod_cast hn1
    have H := P.qN_at hd0 Kd γ (fun b => (hγ b).1) n hn1' v hl hK1 hlK hB hbig
    have hX : 0 ≤ ∑ a, v a ^ 2 * P.menvβ Kd γ n a := by
      refine Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) ?_
      exact setIntegral_nonneg measurableSet_ball fun ω _ => sq_nonneg _
    calc 1 / Mc * ∑ a, v a ^ 2 * P.menvβ Kd γ n a ≤ 1 / Mc * (Mc * (((v P.iτ + 2 * v P.iβ *
          (L n - Real.log (t / h n))) ^ 2 + v P.iβ ^ 2) * (t / h n) ^ d + ∑ b, P.mkP v b ^ 2 *
            bSqP d (γ b) (t / h n))) := mul_le_mul_of_nonneg_left (by simpa [Mc, mul_assoc] using H) (by positivity)
      _ = _ := by field_simp

lemma menvβ_pos (hd : 0 < d) (Kd : ℕ → ℕ) (γ : Fin q → ℝ) (n : ℕ) (hn : 1 ≤ Kd n) (a : Fin q) :
    0 < P.menvβ Kd γ n a := by
  classical
  haveI : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  set R := (Kd n : ℝ) ^ ((d : ℝ)⁻¹)
  have hn1 : (1 : ℝ) ≤ Kd n := by exact_mod_cast hn
  have hR : 0 < R := Real.rpow_pos_of_pos (by linarith) _
  have hvol : 0 < volume.real (ball (0 : E) R) := by
    simp only [Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ hR).ne' measure_ball_lt_top.ne
  have hm : ∀ ω ∈ ball (0 : E) R, (1 + R) ^ (-(2 * |γ a|)) ≤ P.mfun Kd γ n a ω ^ 2 := fun ω hω => by
    have hω : ‖ω‖ ≤ R := (mem_ball_zero_iff.1 hω).le
    have hsmall : (1 + R) ^ (-(2 * |γ a|)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
      (by linarith [abs_nonneg (γ a)])
    unfold mfun
    split_ifs with h1 h2
    · simpa using hsmall
    · have := one_le_mBeta (d := d) (Kd n : ℝ) d ω
      nlinarith
    · rw [wP_sq]
      by_cases hg : 0 ≤ γ a
      · rw [abs_of_nonneg hg]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      · have : 1 ≤ (1 + ‖ω‖) ^ (-(2 * γ a)) :=
          Real.one_le_rpow (by linarith [norm_nonneg ω]) (by push Not at hg; linarith)
        linarith
  have hint : IntegrableOn (fun ω => P.mfun Kd γ n a ω ^ 2) (ball (0 : E) R) := by
    unfold mfun
    split_ifs with h1 h2
    · exact (continuous_const.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) R)
        |>.mono_set ball_subset_closedBall
    · exact ((Wendland.continuous_mBeta (d := d) (by linarith : (0 : ℝ) < (Kd n : ℝ)) d).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E) R) |>.mono_set ball_subset_closedBall
    · exact ((continuous_wP (γ a)).pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) R)
        |>.mono_set ball_subset_closedBall
  have h1 : ∫ ω in ball (0 : E) R, (1 + R) ^ (-(2 * |γ a|)) ≤ P.menvβ Kd γ n a :=
    setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) R)
      |>.mono_set ball_subset_closedBall) hint measurableSet_ball hm
  rw [setIntegral_const, smul_eq_mul] at h1
  exact lt_of_lt_of_le (mul_pos hvol (by positivity)) h1

/-- **`prop:quorders`, lower bound, smoothness unknown**: on designs whose fill distance on a set with nonempty
interior is `≤ C_fn^{-1/d}` (first part of `ass:quasi`), under `ass:nlbeta`(i)–(ii) in centred coordinates:
`vᵀIₙv ≥ cΣ_av_a²∫_{|ω|<n^{1/d}}m_a²` for all `v` and large `n`. -/
theorem nlbetaN_quorders_lower (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (hii : SlowVar P.f0)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
      c * ∑ a, v a ^ 2 * P.menvβ Kd γ n a ≤ v ⬝ᵥ (P.Iβ L Kd x hx n *ᵥ v) := by
  obtain ⟨Q, Sf, τ, ε₀, H⟩ := P.nlbetaN_quPbInputs hd L Kd x hx hii γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDi hK
    hfill hL
  exact Part1Partials.quorders_lower H

/-- **`prop:quorders` with the smoothness unknown, whole statement** (`cor:verify`(d), unknown-smoothness
clause of Assumption `ass:info`): on designs of `Kₙ → ∞` distinct points of a bounded `D`, filling a subset with
nonempty interior at scale `C_fn^{-1/d}` and `c_sn^{-1/d}`-separated (Assumption `ass:quasi`), under
`ass:nlbeta`(i)–(ii) in centred coordinates (`|Lₙ − (1/d)log n| ≤ B_L`):
1. `vᵀIₙv ≥ cΣ_av_a²∫_{|ω|<n^{1/d}}m_a²`;
2. Assumption `ass:info`: `I_{n,aa} ≥ c∫m_a²` and `λ_min(Γₙ) ≥ c`, `Γₙ = ΔₙIₙΔₙ`, `Δₙ = diag(Iₙ)^{-1/2}`;
3. the unknown-smoothness clause: `∫m_β⁴dμ_T ≤ Cn` (`μ_T = k_Tf₀λ`) and the points `n^{-(1/d+1)}` apart for
   `n ≥ 1/c_s`. -/
theorem nlbetaN_quorders (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (hii : SlowVar P.f0)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
      c * ∑ a, v a ^ 2 * P.menvβ Kd γ n a ≤ v ⬝ᵥ (P.Iβ L Kd x hx n *ᵥ v)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, (∀ a, c * P.menvβ Kd γ n a ≤ P.Iβ L Kd x hx n a a) ∧
      ∀ u : Fin q → ℝ, c * (u ⬝ᵥ u) ≤ GaussianLean.Skeleton.LK.quad (diagonal (fun a => 1 / √(P.Iβ L Kd x hx n a a)) *
        P.Iβ L Kd x hx n * diagonal (fun a => 1 / √(P.Iβ L Kd x hx n a a))) u) ∧
    (∃ C : ℝ, ∀ n, 1 ≤ Kd n →
      ∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (Kd n : ℝ) d ω ^ 4)
          ∂(volume.withDensity (GaussianLean.Christoffel.christDens P.f0 (Finset.univ.image (x n)))) ≤ ENNReal.ofReal (C * Kd n) ∧
      (1 / cs ≤ (Kd n : ℝ) → ∀ j k, j ≠ k → (Kd n : ℝ) ^ (-(1 / (d : ℝ) + 1)) ≤ dist (x n j) (x n k))) := by
  classical
  have hd0 : 0 < d := hd
  haveI : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
    infer_instance
  obtain ⟨c, hc, Hlow⟩ := P.nlbetaN_quorders_lower hd L Kd x hx hii γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hK₂ hK
    hfill hL
  obtain ⟨C, hC, Hdiag⟩ := P.info_diag_le_menv hd0 L Kd x hx hDb hxD hcs hsep hL γ (fun b => (hγ b).1) hsenv
  have hJ : ∀ᶠ n in atTop, ∀ a, 0 < P.menvβ Kd γ n a := by
    filter_upwards [hK.eventually_ge_atTop 1] with n hn a
    exact P.menvβ_pos hd0 Kd γ n (by exact_mod_cast hn) a
  have hdiag : ∀ᶠ n in atTop, ∀ a, P.Iβ L Kd x hx n a a ≤ C * P.menvβ Kd γ n a := by
    filter_upwards [hK.eventually_ge_atTop 1] with n hn a
    exact Hdiag n (by exact_mod_cast hn) a
  have hinfo := Part1Partials.quorders_assInfo hc hC hJ Hlow hdiag
  obtain ⟨Cm, HCm⟩ := Wendland.assInfo_beta_clause_sep (d := d) hd0 P.dim_lt P.c0_pos P.f0_meas P.lo P.hi hcs hDb
  refine ⟨⟨c, hc, Hlow⟩, ⟨min c (c / C), lt_min hc (div_pos hc hC), ?_⟩, ⟨Cm, fun n hn => ?_⟩⟩
  · filter_upwards [hinfo, hJ] with n hn hJn
    refine ⟨fun a => (mul_le_mul_of_nonneg_right (min_le_left _ _) (hJn a).le).trans (hn.1 a), fun u => ?_⟩
    have huu : 0 ≤ u ⬝ᵥ u := by simp only [dotProduct]; exact Finset.sum_nonneg fun a _ => mul_self_nonneg _
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) huu).trans (hn.2 u)
  · set T := Finset.univ.image (x n)
    have hcard : T.card = Kd n := by
      rw [Finset.card_image_of_injective _ (hx n)]; simp
    have hT1 : 1 ≤ T.card := by rw [hcard]; exact hn
    have hTD : ∀ t ∈ T, t ∈ D := fun t ht => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j
    have hTsep : ∀ t ∈ T, ∀ s ∈ T, t ≠ s → cs * (T.card : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist t s := by
      intro t ht s hs hts
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
      rw [hcard]
      exact hsep n j k (fun h => hts (by rw [h]))
    obtain ⟨h1, h2⟩ := HCm T hT1 hTD hTsep
    rw [hcard] at h1 h2
    refine ⟨h1, fun hcs' j k hjk => ?_⟩
    exact h2 hcs' (x n j) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (x n k)
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (fun h => hjk (hx n h))

end NlBetaFamily

end MLEJets.NlBeta

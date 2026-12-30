import MLEJets.Bridge.NlBetaNoisyTV_52u
import MLEJets.NlBetaQuID1
import MLEJets.NlBetaQuErr
import MLEJets.NlBetaAffEnvLow
import MLEJets.NlBetaLowerAsymp
import MLEJets.Bridge.P2NoisyTraceLower

/-!
# (ID1) for the general noisy family from symbol-level data of a truncated symbol

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b)–(c), *(K) on `Uₙ`*: "Truncate by (b) with `r^≤_p = c_p + g_p1_{|ω|≤A}`
[…] so that (c) applies to `r^≤_p` […] In (ID1), Assumption `ass:nlbeta`(iv) at `K = K'` replaces
Assumption `ass:nlglobal`"; `supp/tool_kl.tex`, `prop:kl-ID`(a)–(c); proof of `prop:nlbeta`(a), *Lower bound*
(Construction 2 with noise at `K'`).

The noisy counterpart of `id1_of_quSymEnv` (Construction 3, noiseless): Construction 2 with noise
(`constr2_mixed_concrete_K2r`) at a frequency `K'ₙ` with `hₙ^d(1+K'ₙ)^{2β₀} ≤ C`, the trace form of `eq:pb-lower`
for an arbitrary symmetric matrix (`P2CovData.noisy_trace_lower_fixed`), the noise shift `tW⁻¹W⁻ᵀ`
(`rayleigh_shift_le`, absorbed by adding `|t|/θₙ` to the envelope `m`), the error bookkeeping `qu_err_tendsto`
(with one extra power coordinate of order `0` for the noise) and the truncation step of `prop:kl-ID`(b) in trace
form (`trace_split_53c`).

* `trace_split_53c`: `tr(G⁻¹(A+B)G⁻¹(A+B)) ≥ ½tr(G⁻¹AG⁻¹A) − tr(G⁻¹BG⁻¹B)` (`G ≻ 0`, `A, B` symmetric).
* `subTrunc_eq_53c`: the sub-design image of `specCov(x, Sf₀) + t·1` is `l2Mat(S) + tWWᵀ`.
* **`id1_noisy_of_quSymEnv_53c`**: if eventually every `u ∈ Uₙ` has a symbol `Sₙ(u)` with the data `QuSymEnv` at
  `(ρₙ, K'ₙ)` (decomposition, envelope system, band bound, identification bound `Iₙ(u)`), then eventually on `Uₙ`
  `c₁Iₙ(u) − C₁ − C₂(|σ_ε²(u) − σ₀²|/θₙ)²b₀(K'ₙ) − tr(G⁻¹YG⁻¹Y) ≤ tr(Eₙ(u)²)`, with `Y = Σₙ(u) − Σₙ(0) −
  specCov(x, Sₙ(u)f₀) − (σ_ε²(u) − σ₀²)·1` the truncation remainder and `b₀(K) = ∫_{1≤|ω|≤K}1`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower
open scoped Matrix

variable {d : ℕ}

/-- **The truncation step in trace form**: for `G ≻ 0` and symmetric `A`, `B`,
`tr(G⁻¹(A+B)G⁻¹(A+B)) ≥ ½tr(G⁻¹AG⁻¹A) − tr(G⁻¹BG⁻¹B)`. -/
theorem trace_split_53c {k : ℕ} (G A B : Matrix (Fin k) (Fin k) ℝ) (hG : G.PosDef) (hA : Aᵀ = A)
    (hB : Bᵀ = B) :
    (1 / 2 : ℝ) * (G⁻¹ * A * G⁻¹ * A).trace - (G⁻¹ * B * G⁻¹ * B).trace ≤
      (G⁻¹ * (A + B) * G⁻¹ * (A + B)).trace := by
  set f : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ → ℝ := fun X Y => (G⁻¹ * X * G⁻¹ * Y).trace
  have hsym : f A B = f B A := by
    simp only [f]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
  have hAB : f (A + B) (A + B) = f A A + 2 * f A B + f B B := by
    simp only [f, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    have := hsym; simp only [f] at this
    linarith
  have hA2B : f (A + B + B) (A + B + B) = f A A + 4 * f A B + 4 * f B B := by
    simp only [f, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    have := hsym; simp only [f] at this
    linarith
  have h0 : 0 ≤ f (A + B + B) (A + B + B) :=
    trace_inv_mul_inv_self_nonneg G (A + B + B) hG (by rw [Matrix.transpose_add, Matrix.transpose_add, hA, hB])
  have hB0 : 0 ≤ f B B := trace_inv_mul_inv_self_nonneg G B hG hB
  show (1 / 2 : ℝ) * f A A - f B B ≤ f (A + B) (A + B)
  rw [hAB]
  nlinarith

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `b₀(K) = ∫_{1≤|ω|≤K}w₀² ≥ 0`. -/
lemma bSqP_nonneg_53c (γ K : ℝ) : 0 ≤ bSqP d γ K := by
  unfold bSqP; exact setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _

/-- `w₀ ≡ 1`. -/
lemma wP_zero_53c (ω : E) : GaussianLean.R1.wP 0 ω = 1 := by
  unfold GaussianLean.R1.wP; simp

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **The sub-design image of the truncated matrix** `specCov(x, Sf₀) + t·1`:
`Wᵢ(⋯)_{e,e}Wᵢᵀ = l2Mat(csMeas, csBasis(f₀, x∘e, Wᵢ), S) + tWᵢWᵢᵀ`. -/
theorem subTrunc_eq_53c (n : ℕ) {k : ℕ} (e : Fin k → Fin (K n)) (he : Function.Injective e)
    (Wi : Matrix (Fin k) (Fin k) ℝ) (S : E → ℝ) (hSm : Measurable S)
    (hSi : Integrable fun ω => S ω * P.f0 ω) (t : ℝ) :
    Wi * (specCov volume (xd n) (fun ω => S ω * P.f0 ω) + t • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ)).submatrix e e *
        Wiᵀ =
      l2Mat (csMeas volume) (csBasis P.f0 (xd n ∘ e) Wi) (fun p => S p.1) + t • (Wi * Wiᵀ) := by
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  have hl2 := l2Mat_csBasis (μ := volume) (fun ω => (hf0 ω).le) P.f0_meas (g := S)
    hSm.aestronglyMeasurable hSi (xd n ∘ e) Wi
  have hsub : (specCov volume (xd n) (fun ω => S ω * P.f0 ω) + t •
      (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ)).submatrix e e =
      specCov volume (xd n ∘ e) (fun ω => S ω * P.f0 ω) + t • 1 := by
    ext i j
    simp only [Matrix.submatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      specCov, Function.comp]
    by_cases hij : i = j
    · subst hij; simp
    · have : e i ≠ e j := fun h => hij (he h)
      simp only [this, hij, ite_false]
  rw [hsub, hl2]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

open GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- **(ID1) for the noisy general family from symbol-level data of a truncated symbol** (see the module
docstring). -/
theorem id1_noisy_of_quSymEnv_53c (hd : 1 ≤ d) (hii : SlowVar P.f0)
    {D : Set E} (hDi : (interior D).Nonempty)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0)) (hθ0 : ∀ n, 0 < θ n)
    {p : ℕ} (γ : Fin p → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d)
    {C₀ A C0' Cs' cB CB : ℝ} (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hC0' : 0 < C0') (hCs' : 1 ≤ Cs') (hcB : 0 < cB)
    (U : ℕ → Set (P2Vec (q + 1))) (S : ℕ → P2Vec (q + 1) → E → ℝ) (I : ℕ → P2Vec (q + 1) → ℝ)
    (hS : ∀ᶠ n in atTop, ∀ u ∈ U n, QuSymEnv P.f0 γ C₀ A C0' Cs' cB CB (ρ n) (Kp n) (S n u) (I n u)) :
    ∃ c₁ C₁ C₂ : ℝ, 0 < c₁ ∧ 0 ≤ C₂ ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c₁ * I n u - C₁ -
        C₂ * ((|(P.noisyCov L K xd Δ hΔ σ0sq hσ).nv n u - σ0sq| / θ n) ^ 2 * bSqP d 0 (Kp n)) -
        (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u P.η0 - (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0 -
            (specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n) (fun ω => S n u ω * P.f0 ω) +
              ((P.noisyCov L K xd Δ hΔ σ0sq hσ).nv n u - σ0sq) • 1)) *
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u P.η0 - (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0 -
            (specCov volume ((P.noisyCov L K xd Δ hΔ σ0sq hσ).x n) (fun ω => S n u ω * P.f0 ω) +
              ((P.noisyCov L K xd Δ hΔ σ0sq hσ).nv n u - σ0sq) • 1))).trace ≤
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u P.η0 - (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0) *
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u P.η0 - (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)).trace := by
  classical
  set C := P.noisyCov L K xd Δ hΔ σ0sq hσ with hCdef
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  -- the taper
  obtain ⟨c0, hc0⟩ := hDi
  obtain ⟨εD, hεD, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c0 hc0
  obtain ⟨χ, hχ, hχs, hχ01, hχc, -⟩ := exists_taper c0 (r := εD / 4) (by positivity)
  set K₂ : Set E := closedBall c0 (εD / 2)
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
  have ha2π : 0 < 2 * Real.pi / Lc := by positivity
  -- Construction 2 with noise at `K'`
  obtain ⟨k, e, he, Wh', ε'p, εU, ϵL, CN, hε'p, hεU0, hεU, hϵL0, hϵL, -, hCN, hC2⟩ :=
    constr2_mixed_concrete_K2r (P.p1Cov K xd) hd P.c0_pos P.C0_pos P.dim_lt P.lo P.hi P.f0_even
      (fun k => P.integrable_logW_f0 k) hχ hne h1 a0 hLc hsupp hK₂ m hmd hβm γ (fun b => (hγ b).1)
      (fun b => (hγ b).2) trivial h hh hh0 hfill' ρ Kp hKp (hKpT.eventually_ge_atTop 0)
  -- the trace form of `eq:pb-lower` at a fixed constant
  set CN' : ℝ := Real.sqrt (CN * CK)
  obtain ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, hfix⟩ := C.noisy_trace_lower_fixed
    (fun n => P.noisy_F_zero L K xd Δ hΔ σ0sq hσ n) P.densityRatio_f0 hii hχ hne a0 hLc hsupp h1
    (aτ := 2 * P.β0 + (d : ℝ) / 2) le_rfl Cs' CN'
  -- the bookkeeping, with one extra coordinate of order `0` for the noise
  set γ' : Fin (p + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) γ 0 with hγ'def
  have hγ' : ∀ b, 0 ≤ γ' b ∧ 2 * γ' b ≤ d := fun b => by
    refine Fin.lastCases ?_ (fun b => ?_) b
    · simp only [γ', Fin.snoc_last]; exact ⟨le_rfl, by simp⟩
    · simp only [γ', Fin.snoc_castSucc]; exact hγ b
  set C₀' : ℝ := C₀ + 1
  obtain ⟨CS', hCS', Herr⟩ := qu_err_tendsto (d := d) hd γ' hγ' (Cc := Cc) (Cb := Cb) (C₀ := C₀') (A := A)
    (r := √d * (2 * Real.pi / Lc)) hCc hCb (by positivity) hA (by positivity)
  have hρE : ∀ᶠ n in atTop, 2 ≤ ρ n ∧ √d * (2 * Real.pi / Lc) < ρ n ∧ ρ n ≤ Kp n := by
    filter_upwards [hρT.eventually_ge_atTop (max 2 (√d * (2 * Real.pi / Lc) + 1)), hρK] with n h1' h2'
    exact ⟨(le_max_left _ _).trans h1', lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans h1'), h2'⟩
  obtain ⟨oL, oD, hoL, hoD, Hev⟩ := Herr hKpT hρE
  -- the small constant and `R`
  set δ0 : ℝ := cB / 16
  have hδ0 : 0 < δ0 := by positivity
  set W : ℝ := 2 * Cb * CS' + 1
  have hW : 0 < W := by positivity
  set aτ : ℝ := 2 * P.β0 + (d : ℝ) / 2
  obtain ⟨R, hR0, hRτ⟩ : ∃ R : ℝ, 0 ≤ R ∧ W * tauR (angFT (cplx χ)) aτ R ^ 2 ≤ δ0 := by
    have ht := ((tauR_taper_tendsto hχ aτ).pow 2).const_mul W
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at ht
    obtain ⟨R, hR⟩ := ((ht.eventually (ge_mem_nhds hδ0)).and (eventually_ge_atTop 0)).exists
    exact ⟨R, hR.2, hR.1⟩
  -- the rate `ε'ₙ`
  set ε't : ℕ → ℝ := fun n => (|ε'p n| + ϵL n) / C0' + θ n * (CN * CK)
  have hε't : Tendsto ε't atTop (𝓝 0) := by
    have := ((hε'p.abs.add hϵL).div_const C0').add (hθ.mul_const (CN * CK))
    simp only [abs_zero, add_zero, zero_div, zero_mul] at this
    exact this
  have hsq : Tendsto (fun n => W * ε't n ^ 2) atTop (𝓝 0) := by
    simpa using (hε't.pow 2).const_mul W
  have hoL' : ∀ᶠ n in atTop, |oL n| ≤ 2 * δ0 := by
    have := hoL.abs; simp only [abs_zero] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  have hoD' : ∀ᶠ n in atTop, 2 * Cb * R ^ 2 * |oD n| ≤ δ0 := by
    have := (hoD.abs.const_mul (2 * Cb * R ^ 2)); simp only [abs_zero, mul_zero] at this
    exact this.eventually (ge_mem_nhds hδ0)
  refine ⟨κ / 8, κ * CB / 8, κ * cB / 8, by positivity, by positivity, ?_⟩
  filter_upwards [hC2, hεU.eventually (ge_mem_nhds one_pos), hKpN,
    hρT.eventually_ge_atTop (max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / Lc))) 1)),
    hS, Hev, hoL', hoD', hsq.eventually (ge_mem_nhds hδ0), hKpT.eventually_ge_atTop 0, hρE]
    with n ⟨M', v, ut, hv1, hgram, hclose, hray, hnoise⟩ hεUn hKpNn hρn hSn hev hoLn hoDn hsqn hKp0 hρEn u hu
  obtain ⟨g₁, g₂, Bw, B, cc, vβ, vv, mm, oo, hG, hg₁, hg₂, hev₁, hev₂, hBw, hg₁b, hB, hosc, hGi, hmm, hom,
    henv, hmlo, hmup, houp, hband, hid⟩ := hSn u hu
  -- the noise shift and its envelope `δ = |t|/θₙ`
  set t : ℝ := C.nv n u - σ0sq with ht
  set δ : ℝ := |t| / θ n with hδdef
  have hδ : 0 ≤ δ := div_nonneg (abs_nonneg _) (hθ0 n).le
  have htδ : |t| = θ n * δ := by simp only [δ]; field_simp [(hθ0 n).ne']
  have hKN : CN * h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CN * CK := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hKpNn hCN
  set εN : ℝ := Real.sqrt (CN * h n ^ d * (1 + Kp n) ^ (2 * P.β0))
  have hεN : εN ≤ CN' := Real.sqrt_le_sqrt hKN
  have hCNCK : 0 ≤ CN * CK := le_trans (mul_nonneg (mul_nonneg hCN (pow_nonneg (hh n).le _))
    (Real.rpow_nonneg (by linarith) _)) hKN
  have hεN2 : εN ^ 2 ≤ CN * CK := by
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg hCN (pow_nonneg (hh n).le _)) (Real.rpow_nonneg (by linarith) _))]
    exact hKN
  -- the symbol
  have hSfun : S n u = fun ω => g₁ ω + g₂ ω := funext hG
  have hSm : Measurable (S n u) := by rw [hSfun]; exact hg₁.add hg₂
  -- the truncated matrix and the remainder
  set X : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ := C.Sig n u P.η0 - C.Sig n 0 P.η0 with hXdef
  set X₁ : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ :=
    specCov volume (C.x n) (fun ω => S n u ω * P.f0 ω) + t • 1 with hX₁def
  set Y : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ := X - X₁ with hYdef
  have hXs : Xᵀ = X := by
    rw [hXdef, Matrix.transpose_sub]
    have h1' := (C.Sig_pd n u P.η0).isHermitian.eq
    have h0 := (C.Sig_pd n 0 P.η0).isHermitian.eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1' h0
    rw [h1', h0]
  have hX₁s : X₁ᵀ = X₁ := by
    rw [hX₁def, Matrix.transpose_add, specCov_symm, Matrix.transpose_smul, Matrix.transpose_one]
  have hYs : Yᵀ = Y := by rw [hYdef, Matrix.transpose_sub, hXs, hX₁s]
  have hsplit := trace_split_53c (C.Sig n 0 C.η0) X₁ Y (C.Sig_pd n 0 C.η0) hX₁s hYs
  have hXY : X₁ + Y = X := by rw [hYdef]; abel
  rw [hXY] at hsplit
  -- the whitening of the sub-design
  set Wm : Matrix (Fin (k n)) (Fin (k n)) ℝ := Wh'.W n with hWmdef
  set Wi : Matrix (Fin (k n)) (Fin (k n)) ℝ := (Wh'.W n)⁻¹ with hWidef
  have hWu : IsUnit Wm.det := Wh'.unit n
  have hWW : Wm * Wmᵀ = specCov volume (C.x n ∘ e n) P.f0 := Wh'.eq_f0 n
  -- the envelope system with the noise envelope
  set g' : E → ℝ := fun ω => S n u ω - cc
  have hcg : ∀ ω, cc + g' ω = g₁ ω + g₂ ω := fun ω => by simp only [g']; rw [hG ω]; ring
  have hcgf : (fun ω => cc + g' ω) = fun ω => g₁ ω + g₂ ω := funext hcg
  set m' : E → ℝ := fun ω => mm ω + δ
  have henv' : EnvSys (latK d (2 * Real.pi / Lc) (ρ n) (Kp n)) g' m' oo Cs' :=
    (envSys_subset henv (latK_subset ha2π)).add_const hCs' hδ
  set dk : E → ℝ := fun ω => |ε'p n| * ∑ b, Bw b * (1 + ‖ω‖) ^ (-γ b) + ϵL n * B + |t| * εN ^ 2
  have hdk : ∀ ω ∈ latK d (2 * Real.pi / Lc) (ρ n) (Kp n), dk ω ≤ ε't n * m' ω := by
    intro ω hω
    have hω' := latK_subset ha2π hω
    have hm := hmlo ω hω'.1 hω'.2
    have hm0 : 0 ≤ mm ω := henv.m_nonneg ω
    have hSum : 0 ≤ ∑ b, Bw b * (1 + ‖ω‖) ^ (-γ b) :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hBw b) (Real.rpow_nonneg (by positivity) _)
    have hϵ := hϵL0 n
    have hab : 0 ≤ |ε'p n| + ϵL n := by positivity
    have h1' : |ε'p n| * ∑ b, Bw b * (1 + ‖ω‖) ^ (-γ b) + ϵL n * B ≤ (|ε'p n| + ϵL n) / C0' * mm ω := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hC0']
      have := mul_le_mul_of_nonneg_left hm hab
      nlinarith [mul_nonneg (abs_nonneg (ε'p n)) hB, mul_nonneg hϵ hSum]
    have h2' : |t| * εN ^ 2 ≤ θ n * (CN * CK) * δ := by
      rw [htδ]
      have := mul_le_mul_of_nonneg_left hεN2 (mul_nonneg (hθ0 n).le hδ)
      nlinarith
    have hθ' : 0 ≤ θ n * (CN * CK) := mul_nonneg (hθ0 n).le hCNCK
    have e1 : (|ε'p n| + ϵL n) / C0' * mm ω ≤ (|ε'p n| + ϵL n) / C0' * mm ω + θ n * (CN * CK) * mm ω :=
      le_add_of_nonneg_right (mul_nonneg hθ' hm0)
    have e2 : θ n * (CN * CK) * δ ≤ θ n * (CN * CK) * δ + (|ε'p n| + ϵL n) / C0' * δ :=
      le_add_of_nonneg_right (mul_nonneg (div_nonneg hab hC0'.le) hδ)
    simp only [dk, ε't, m']
    nlinarith
  -- the Rayleigh clause
  have hrayX : ∀ i, |(star (v i) ⬝ᵥ ((Wi * X₁.submatrix (e n) (e n) * Wiᵀ).map
      (fun x : ℝ => (x : ℂ)) *ᵥ v i)).re - (cc + g' (lcPt d (2 * Real.pi / Lc) i.1))| ≤
      ekC P.f0 χ (fun ω => cc + g' ω) (lcPt d (2 * Real.pi / Lc) i.1) + dk (lcPt d (2 * Real.pi / Lc) i.1) := by
    intro i
    have hsub := P.subTrunc_eq_53c K xd n (e n) (he n) Wi (S n u) hSm hGi t
    have hl2 : l2Mat (csMeas volume) (csBasis P.f0 (xd n ∘ e n) Wi) (fun p => S n u p.1) =
        l2Mat (csMeas volume) (csBasis P.f0 (xd n ∘ e n) Wi) (fun p => g₁ p.1 + g₂ p.1) := by
      rw [hSfun]
    have H := hray i g₁ g₂ Bw B hg₁ hg₂ hev₁ hev₂ hBw hg₁b hB (fun ω => hosc _ ω)
    have H2 := rayleigh_shift_le _ Wi t εN _ _ v hnoise i H
    have hSum : 0 ≤ ∑ b, Bw b * (1 + ‖lat Lc i.1‖) ^ (-γ b) :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hBw b) (Real.rpow_nonneg (by positivity) _)
    have hε1 : ε'p n * ∑ b, Bw b * (1 + ‖lat Lc i.1‖) ^ (-γ b) ≤
        |ε'p n| * ∑ b, Bw b * (1 + ‖lat Lc i.1‖) ^ (-γ b) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hSum
    rw [hX₁def]
    erw [hsub]
    rw [hl2, hcgf, hcg]
    simp only [dk]
    have e3 : lcPt d (2 * Real.pi / Lc) i.1 = lat Lc i.1 := rfl
    rw [e3]
    refine H2.trans ?_
    have e5 : ekC (P.p1Cov K xd).f0 χ (fun ω => g₁ ω + g₂ ω) (lat Lc i.1) =
        ekC P.f0 χ (fun ω => g₁ ω + g₂ ω) (lat Lc i.1) := rfl
    rw [e5]
    linarith
  -- `eq:pb-lower` for `X₁`
  have hT := hfix n X₁ hX₁s (k n) (e n) (he n) Wm Wi (Matrix.nonsing_inv_mul _ hWu)
    (Matrix.mul_nonsing_inv _ hWu) hWW M' (ρ n) (Kp n) R hR0 hρn v ut εN (εU n) hv1 hgram hclose hnoise
    (Real.sqrt_nonneg _) hεN (hεU0 n) hεUn cc (ε't n) g' m' oo dk
    (by simp only [g']; exact hSm.sub_const _) (hmm.add_const _) hom henv' hdk hrayX (1 / 2) (by norm_num)
    (by norm_num)
  -- the error bookkeeping
  set v' : Fin (p + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) vv δ with hv'def
  set τR := tauR (angFT (cplx χ)) aτ R
  have hsumV : ∀ ω : E, ∑ b, |v' b| * GaussianLean.R1.wP (γ' b) ω =
      ∑ b, |vv b| * GaussianLean.R1.wP (γ b) ω + δ := fun ω => by
    rw [Fin.sum_univ_castSucc]
    simp only [v', γ', Fin.snoc_castSucc, Fin.snoc_last, wP_zero_53c, mul_one, abs_of_nonneg hδ]
  have hSum0 : ∀ ω : E, 0 ≤ ∑ b, |vv b| * GaussianLean.R1.wP (γ b) ω := fun ω =>
    Finset.sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (by unfold GaussianLean.R1.wP; positivity)
  have hmup' : ∀ ω : E, ‖ω‖ ≤ 2 * Kp n →
      m' ω ≤ C₀' * ∑ b, |v' b| * GaussianLean.R1.wP (γ' b) ω + A * |vβ| * lamE (Kp n)⁻¹ ω := fun ω hω => by
    rw [hsumV]
    have := hmup ω hω
    have := hSum0 ω
    simp only [m', C₀']
    nlinarith
  have houp' : ∀ ω : E, ‖ω‖ ≤ 2 * Kp n →
      oo ω ≤ (1 + ‖ω‖)⁻¹ * (C₀' * ∑ b, |v' b| * GaussianLean.R1.wP (γ' b) ω + A * |vβ| * lamE (Kp n)⁻¹ ω) :=
    fun ω hω => by
      rw [hsumV]
      refine (houp ω hω).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have := hSum0 ω
      simp only [C₀']
      nlinarith
  obtain ⟨hEl, hEd⟩ := hev cc vβ v' m' oo R τR (ε't n) henv'.m_nonneg henv'.o_nonneg hmup' houp'
  set Qx := (cc ^ 2 + vβ ^ 2) * Kp n ^ d + ∑ b, vv b ^ 2 * bSqP d (γ b) (Kp n)
  have hQ0 : 0 ≤ Qx := by
    have : 0 ≤ ∑ b, vv b ^ 2 * bSqP d (γ b) (Kp n) :=
      Finset.sum_nonneg fun b _ => mul_nonneg (sq_nonneg _) (bSqP_nonneg_53c _ _)
    have : 0 ≤ Kp n ^ d := pow_nonneg hKp0 _
    positivity
  set b0 := bSqP d 0 (Kp n)
  have hb0 : 0 ≤ b0 := bSqP_nonneg_53c _ _
  have hQx' : (cc ^ 2 + vβ ^ 2) * Kp n ^ d + ∑ b, v' b ^ 2 * bSqP d (γ' b) (Kp n) = Qx + δ ^ 2 * b0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [v', γ', Fin.snoc_castSucc, Fin.snoc_last, Qx, b0]
    ring
  rw [hQx'] at hEl hEd
  set Qx' := Qx + δ ^ 2 * b0
  have hQ0' : 0 ≤ Qx' := by positivity
  set Sg := ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), (cc + g' ω) ^ 2
  have hSg : Sg = ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), S n u ω ^ 2 := by
    simp only [Sg, g', add_sub_cancel]
  set El := ElatC d Cc (√d * (2 * Real.pi / Lc)) (ρ n) (Kp n) cc m' oo
  set Ed := EdiagC d Cb R τR (ε't n) (ρ n) (Kp n) m' oo
  have hEl' : El ≤ 2 * δ0 * Qx' := hEl.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hoLn) hQ0')
  have hEd2 : 2 * Ed ≤ 3 * δ0 * Qx' := by
    have hτ : 2 * Cb * τR ^ 2 * CS' ≤ δ0 := by
      refine le_trans ?_ hRτ
      have : 2 * Cb * CS' ≤ W := by simp only [W]; linarith
      nlinarith [sq_nonneg τR]
    have hε : 2 * Cb * ε't n ^ 2 * CS' ≤ δ0 := by
      refine le_trans ?_ hsqn
      have : 2 * Cb * CS' ≤ W := by simp only [W]; linarith
      nlinarith [sq_nonneg (ε't n)]
    have hD : 2 * Cb * R ^ 2 * oD n ≤ δ0 := le_trans (by
      have := le_abs_self (oD n); have : 0 ≤ 2 * Cb * R ^ 2 := by positivity
      nlinarith) hoDn
    have : 2 * (Cb * (R ^ 2 * oD n * Qx') + Cb * ((τR ^ 2 + ε't n ^ 2) * CS' * Qx')) =
        (2 * Cb * R ^ 2 * oD n) * Qx' + (2 * Cb * τR ^ 2 * CS') * Qx' + (2 * Cb * ε't n ^ 2 * CS') * Qx' := by
      ring
    have h3 : (2 * Cb * R ^ 2 * oD n) * Qx' + (2 * Cb * τR ^ 2 * CS') * Qx' + (2 * Cb * ε't n ^ 2 * CS') * Qx' ≤
        δ0 * Qx' + δ0 * Qx' + δ0 * Qx' := by gcongr
    linarith
  have hδQ : 16 * δ0 * Qx ≤ Sg + CB := by
    have : 16 * δ0 = cB := by simp only [δ0]; ring
    rw [this, hSg]; exact hband
  have hSg0 : I n u ≤ Sg := by rw [hSg]; exact hid
  have hfin : κ * ((I n u - CB - cB * (δ ^ 2 * b0)) / 4) ≤
      κ * ((1 - 1 / 2) * (Sg - El) - (1 / 2 : ℝ)⁻¹ * Ed) := by
    refine mul_le_mul_of_nonneg_left ?_ hκ.le
    have : 16 * δ0 = cB := by simp only [δ0]; ring
    simp only [Qx'] at hEl' hEd2
    norm_num
    nlinarith
  have hT' : κ * ((I n u - CB - cB * (δ ^ 2 * b0)) / 4) ≤
      ((C.Sig n 0 C.η0)⁻¹ * X₁ * (C.Sig n 0 C.η0)⁻¹ * X₁).trace :=
    hfin.trans hT
  have e4 : κ / 8 * I n u - κ * CB / 8 - κ * cB / 8 * (δ ^ 2 * b0) =
      (1 / 2) * (κ * ((I n u - CB - cB * (δ ^ 2 * b0)) / 4)) := by ring
  show κ / 8 * I n u - κ * CB / 8 - κ * cB / 8 * (δ ^ 2 * b0) -
      ((C.Sig n 0 P.η0)⁻¹ * Y * (C.Sig n 0 P.η0)⁻¹ * Y).trace ≤
    ((C.Sig n 0 P.η0)⁻¹ * X * (C.Sig n 0 P.η0)⁻¹ * X).trace
  rw [e4]
  have h5 : (1 / 2 : ℝ) * (κ * ((I n u - CB - cB * (δ ^ 2 * b0)) / 4)) ≤
      (1 / 2 : ℝ) * ((C.Sig n 0 P.η0)⁻¹ * X₁ * (C.Sig n 0 P.η0)⁻¹ * X₁).trace :=
    mul_le_mul_of_nonneg_left hT' (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h6 : (1 / 2 : ℝ) * ((C.Sig n 0 P.η0)⁻¹ * X₁ * (C.Sig n 0 P.η0)⁻¹ * X₁).trace -
      ((C.Sig n 0 P.η0)⁻¹ * Y * (C.Sig n 0 P.η0)⁻¹ * Y).trace ≤
      ((C.Sig n 0 P.η0)⁻¹ * X * (C.Sig n 0 P.η0)⁻¹ * X).trace := hsplit
  linarith

end NlBetaFamily

end MLEJets.NlBeta

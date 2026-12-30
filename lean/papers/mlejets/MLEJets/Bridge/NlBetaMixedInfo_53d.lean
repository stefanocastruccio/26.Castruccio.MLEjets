import MLEJets.NlBetaInfoPaper
import MLEJets.Bridge.NlBetaMixedNondeg_53d

/-!
# `prop:nlbeta`(a) on the noisy model with per-coordinate weights

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a), end of *Lower bound*: "Lemma `lem:tv-sum`(d) [...] gives
`vᵀIₙv ≥ cB(v) ≥ c{(v_τ²+v_β²)N_n^d + Σ_av_a²∫_{|ω|≤N_n}m_a²}`. Proposition `prop:nlnoise` (last sentence) decouples
the noise variance, and Assumption `ass:infoeps` follows as for Proposition `prop:nlorders`."

`nlbeta_infoConcl_paper` (`NlBetaInfoPaper`) gives this with the weight `N_n^d` on every jet coordinate (its inputs
`hφlow` and the logarithmic envelopes are false for a range coordinate). Here the coordinates `S` carry the weight
`b_{γ_b}(N_n)² = ∫_{|ω|≤N_n}w_{γ_b}²`:

* `sum_sq_le_centred_53d`: the bounded inverse of `v'_τ = v_τ + λv_β` on `{τ} ∪ T`.
* `powW_pow_two_le_53d`, **`powW_scale_le_53d`**: `b_γ(N)² ≤ C b_γ(K)²` for `K ≥ c_KN`.
* **`hlow_of_jet_53d`**: from `c'B(v) ≤ vᵀIₙv` (`nlbeta_jet_lower_53d`), `K'_n ≥ c_KN_n`, the noise information and
  the weighted decoupling, `c''Σ_av_a²w_{n,a} ≤ vᵀIₙv`, `w_{n,b} = wt_b(N_n)` on the jet, `w_{n,e} = n_obs`.
* **`nlbeta_infoConcl_paper_53d`**: `NlBetaInfoConcl` (`I_{n,ττ}, I_{n,ββ} ≍ N_n^d` and `cΣ_av_a²I_{n,aa} ≤ vᵀIₙv`)
  together with the diagonal lower bounds `I_{n,bb} ≥ c wt_b(N_n)` (`= c b_{γ_b}(N_n)²` on `S`), from the paper's named
  inputs with per-coordinate weights.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.R1 GaussianLean.Taper

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `u_τ² + Σ_{b∈T}u_b² ≤ (2Λ² + 2)((u_τ + λu_β)² + (Σ_{b∈T}|u_b|)²)` for `β ∈ T`, `|λ| ≤ Λ`. -/
lemma sum_sq_le_centred_53d {q : ℕ} (iτ iβ : Fin q) (T : Finset (Fin q)) (hβ : iβ ∈ T) (u : Fin q → ℝ)
    {lam Λ : ℝ} (hlam : |lam| ≤ Λ) :
    u iτ ^ 2 + ∑ b ∈ T, u b ^ 2 ≤ (2 * Λ ^ 2 + 2) * ((u iτ + lam * u iβ) ^ 2 + (∑ b ∈ T, |u b|) ^ 2) := by
  set S := (∑ b ∈ T, |u b|) ^ 2
  have h1 : ∑ b ∈ T, u b ^ 2 ≤ S := by
    have := Finset.sum_sq_le_sq_sum_of_nonneg (s := T) (f := fun b => |u b|) (fun b _ => abs_nonneg _)
    simpa only [sq_abs] using this
  have hβS : u iβ ^ 2 ≤ S := le_trans (Finset.single_le_sum (f := fun b => u b ^ 2) (fun b _ => sq_nonneg _) hβ) h1
  have hl2 : lam ^ 2 ≤ Λ ^ 2 := by
    have := sq_abs lam ▸ pow_le_pow_left₀ (abs_nonneg lam) hlam 2; linarith
  have hτ : u iτ ^ 2 ≤ 2 * (u iτ + lam * u iβ) ^ 2 + 2 * Λ ^ 2 * u iβ ^ 2 := by
    have h2 : u iτ ^ 2 ≤ 2 * (u iτ + lam * u iβ) ^ 2 + 2 * (lam * u iβ) ^ 2 := by
      nlinarith [sq_nonneg (u iτ + lam * u iβ + lam * u iβ)]
    have h3 : (lam * u iβ) ^ 2 ≤ Λ ^ 2 * u iβ ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hl2 (sq_nonneg _)
    linarith
  have hS0 : 0 ≤ S := sq_nonneg _
  have hc0 := sq_nonneg (u iτ + lam * u iβ)
  have hΛ := sq_nonneg Λ
  nlinarith

/-- Iterated doubling: `b_γ(2^jK)² ≤ (1+2^d)^j b_γ(K)²`. -/
lemma powW_pow_two_le_53d {γ : ℝ} (hγ : 0 ≤ γ) (j : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    powW_53d d γ (2 ^ j * K) ≤ (1 + 2 ^ d) ^ j * powW_53d d γ K := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := powW_two_le_53d (d := d) hγ (by positivity : (0 : ℝ) ≤ 2 ^ j * K)
    rw [show (2 : ℝ) ^ (j + 1) * K = 2 * (2 ^ j * K) by ring, pow_succ]
    calc powW_53d d γ (2 * (2 ^ j * K)) ≤ (1 + 2 ^ d) * powW_53d d γ (2 ^ j * K) := h1
      _ ≤ (1 + 2 ^ d) * ((1 + 2 ^ d) ^ j * powW_53d d γ K) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

/-- **Scaling**: for `c_K > 0` there is `C` with `b_γ(N)² ≤ C b_γ(K)²` whenever `0 ≤ N`, `c_KN ≤ K`. -/
theorem powW_scale_le_53d {γ : ℝ} (hγ : 0 ≤ γ) {cK : ℝ} (hcK : 0 < cK) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N K : ℝ, 0 ≤ N → cK * N ≤ K → powW_53d d γ N ≤ C * powW_53d d γ K := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / cK) (by norm_num : (1 : ℝ) < 2)
  have h2d : (1 : ℝ) ≤ 1 + 2 ^ d := by
    have : (0 : ℝ) ≤ 2 ^ d := by positivity
    linarith
  refine ⟨(1 + 2 ^ d) ^ j, one_le_pow₀ h2d, fun N K hN hK => ?_⟩
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hNK : N ≤ 2 ^ j * K := by
    have h1 : N = (1 / cK) * (cK * N) := by field_simp
    rw [h1]
    exact mul_le_mul hj.le hK (by positivity) (by positivity)
  exact (powW_mono_53d γ hNK).trans (powW_pow_two_le_53d hγ j hK0)

/-- **`hlow` from the jet-block bound with per-coordinate weights and the noise decoupling** (see the module
docstring). -/
theorem hlow_of_jet_53d {q : ℕ} (I : ℕ → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (iτ iβ : Fin q)
    (S : Finset (Fin q)) (hSτ : iτ ∉ S) (hSβ : iβ ∉ S) (hτβ : iτ ≠ iβ) (γ : Fin q → ℝ) (hγ : ∀ b ∈ S, 0 ≤ γ b)
    (N Kp nobs lam : ℕ → ℝ) (c : ℕ → (Fin (q + 1) → ℝ) → ℝ) {Λ cK c' ce : ℝ}
    (hc' : 0 < c') (hcK : 0 < cK) (hce : 0 < ce) (hN : ∀ n, 0 ≤ N n) (hnobs : ∀ n, 0 ≤ nobs n)
    (hc : ∀ n v, c n v = v (Fin.castSucc iτ) + lam n * v (Fin.castSucc iβ)) (hlam : ∀ n, |lam n| ≤ Λ)
    (hKp : ∀ᶠ n in atTop, cK * N n ≤ Kp n)
    (hjet : ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c' * jetB_53d d S γ (c n v) (∑ b ∈ Finset.univ.erase iτ \ S, |v (Fin.castSucc b)|)
        (fun b => v (Fin.castSucc b)) (Kp n) ≤ v ⬝ᵥ (I n *ᵥ v))
    (hee : ∀ᶠ n in atTop, ce * nobs n ≤ I n (Fin.last q) (Fin.last q))
    (hcross : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ b : Fin q,
      |I n (Fin.castSucc b) (Fin.last q) + I n (Fin.last q) (Fin.castSucc b)| ≤
        2 * δ * Real.sqrt (wtK_53d d S γ (N n) b * nobs n)) :
    ∃ c'' : ℝ, 0 < c'' ∧ ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ,
      c'' * ∑ a, v a ^ 2 * Fin.lastCases (nobs n) (fun b => wtK_53d d S γ (N n) b) a ≤ v ⬝ᵥ (I n *ᵥ v) := by
  classical
  set M := 2 * Λ ^ 2 + 2
  have hM : 0 < M := by positivity
  -- the scaling constants of the power weights
  have hsc : ∀ b ∈ S, ∃ C : ℝ, 1 ≤ C ∧ ∀ N K : ℝ, 0 ≤ N → cK * N ≤ K → powW_53d d (γ b) N ≤ C * powW_53d d (γ b) K :=
    fun b hb => powW_scale_le_53d (hγ b hb) hcK
  choose! Cb hCb1 hCb using hsc
  set CS : ℝ := ∑ b ∈ S, Cb b
  have hCS : 0 ≤ CS := Finset.sum_nonneg fun b hb => le_trans zero_le_one (hCb1 b hb)
  set Mx : ℝ := max (M * (cK ^ d)⁻¹) (max CS 1)
  have hMx : 0 < Mx := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  set c₁ := c' / Mx
  have hc₁ : 0 < c₁ := by positivity
  set δ := Real.sqrt (c₁ * ce / (4 * (q + 1)))
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hδ2 : δ ^ 2 * (Fintype.card (Fin (q + 1)) : ℝ) ≤ c₁ * ce / 4 := by
    rw [Real.sq_sqrt (by positivity), Fintype.card_fin]
    push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨min c₁ ce / 2, by positivity, ?_⟩
  filter_upwards [hKp, hjet, hee, hcross δ hδ] with n hKpn hjn heen hcn v
  set w : Fin (q + 1) → ℝ := fun a => Fin.lastCases (nobs n) (fun b => wtK_53d d S γ (N n) b) a
  have hwt0 : ∀ b, 0 ≤ wtK_53d d S γ (N n) b := fun b => by
    simp only [wtK_53d]; split_ifs
    · exact powW_nonneg_53d _ _
    · exact pow_nonneg (hN n) d
  have hw : ∀ a, 0 ≤ w a := fun a => by
    refine Fin.lastCases ?_ (fun b => ?_) a
    · simp only [w, Fin.lastCases_last]; exact hnobs n
    · simp only [w, Fin.lastCases_castSucc]; exact hwt0 b
  have hwe : w (Fin.last q) = nobs n := by simp only [w, Fin.lastCases_last]
  have hwj : ∀ b : Fin q, w (Fin.castSucc b) = wtK_53d d S γ (N n) b := fun b => by
    simp only [w, Fin.lastCases_castSucc]
  refine quad_lower_add_coord (I n) (Fin.last q) w hw hc₁ hce hδ.le (fun u hu => ?_) (by rw [hwe]; exact heen)
    (fun a ha => ?_) hδ2 v
  · -- the jet block in the weights `wt_b(N)`
    have hJ := hjn u hu
    rw [Fin.sum_univ_castSucc, hu]
    simp only [hwj, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
    set uj : Fin q → ℝ := fun b => u (Fin.castSucc b)
    set T := Finset.univ.erase iτ \ S
    have hβT : iβ ∈ T := Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hτβ.symm, Finset.mem_univ _⟩, hSβ⟩
    have hsub : S ⊆ Finset.univ.erase iτ := fun b hb => Finset.mem_erase.2 ⟨fun h => hSτ (h ▸ hb), Finset.mem_univ _⟩
    have hτS : ∀ b ∈ S, b ≠ iτ := fun b hb h => hSτ (h ▸ hb)
    have hsplit : ∑ b : Fin q, uj b ^ 2 * wtK_53d d S γ (N n) b =
        (uj iτ ^ 2 + ∑ b ∈ T, uj b ^ 2) * N n ^ d + ∑ b ∈ S, uj b ^ 2 * powW_53d d (γ b) (N n) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iτ), ← Finset.sum_sdiff hsub]
      have e1 : wtK_53d d S γ (N n) iτ = N n ^ d := by simp only [wtK_53d, if_neg hSτ]
      have e2 : ∑ b ∈ T, uj b ^ 2 * wtK_53d d S γ (N n) b = (∑ b ∈ T, uj b ^ 2) * N n ^ d := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b hb => ?_
        simp only [wtK_53d, if_neg (Finset.mem_sdiff.1 hb).2]
      have e3 : ∑ b ∈ S, uj b ^ 2 * wtK_53d d S γ (N n) b = ∑ b ∈ S, uj b ^ 2 * powW_53d d (γ b) (N n) :=
        Finset.sum_congr rfl fun b hb => by simp only [wtK_53d, if_pos hb]
      rw [e1, e2, e3]; ring
    have hcen := sum_sq_le_centred_53d iτ iβ T hβT uj (hlam n)
    rw [← hc n u] at hcen
    set SL := ∑ b ∈ T, |uj b|
    have hKd : (cK * N n) ^ d ≤ Kp n ^ d := pow_le_pow_left₀ (by have := hN n; positivity) hKpn d
    rw [mul_pow] at hKd
    have hN0 : 0 ≤ N n ^ d := pow_nonneg (hN n) d
    have hcKd : 0 < cK ^ d := by positivity
    have hNd : N n ^ d ≤ (cK ^ d)⁻¹ * Kp n ^ d := by
      rw [inv_mul_eq_div, le_div_iff₀ hcKd]; linarith
    have hPS : ∑ b ∈ S, uj b ^ 2 * powW_53d d (γ b) (N n) ≤ CS * ∑ b ∈ S, uj b ^ 2 * powW_53d d (γ b) (Kp n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      have h1 := hCb b hb (N n) (Kp n) (hN n) hKpn
      have h2 : Cb b ≤ CS := Finset.single_le_sum (f := Cb) (fun b' hb' => le_trans zero_le_one (hCb1 b' hb')) hb
      have h3 : 0 ≤ powW_53d d (γ b) (Kp n) := powW_nonneg_53d _ _
      calc uj b ^ 2 * powW_53d d (γ b) (N n) ≤ uj b ^ 2 * (Cb b * powW_53d d (γ b) (Kp n)) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ ≤ uj b ^ 2 * (CS * powW_53d d (γ b) (Kp n)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h3) (sq_nonneg _)
        _ = CS * (uj b ^ 2 * powW_53d d (γ b) (Kp n)) := by ring
    set QL := (c n u) ^ 2 + SL ^ 2
    have hQL : 0 ≤ QL := by positivity
    set PB := ∑ b ∈ S, uj b ^ 2 * powW_53d d (γ b) (Kp n)
    have hPB : 0 ≤ PB := Finset.sum_nonneg fun b _ => mul_nonneg (sq_nonneg _) (powW_nonneg_53d _ _)
    have hB : jetB_53d d S γ (c n u) SL uj (Kp n) = QL * Kp n ^ d + PB := rfl
    have hMx1 : M * (cK ^ d)⁻¹ ≤ Mx := le_max_left _ _
    have hMx2 : CS ≤ Mx := (le_max_left _ _).trans (le_max_right _ _)
    have hKp0 : 0 ≤ Kp n ^ d := le_trans (by positivity) hKd
    have hA : (uj iτ ^ 2 + ∑ b ∈ T, uj b ^ 2) * N n ^ d ≤ Mx * (QL * Kp n ^ d) := by
      have h1 : (uj iτ ^ 2 + ∑ b ∈ T, uj b ^ 2) * N n ^ d ≤ (M * QL) * ((cK ^ d)⁻¹ * Kp n ^ d) :=
        mul_le_mul hcen hNd hN0 (by positivity)
      have h2 : (M * QL) * ((cK ^ d)⁻¹ * Kp n ^ d) = (M * (cK ^ d)⁻¹) * (QL * Kp n ^ d) := by ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hMx1 (by positivity))
    have hB' : ∑ b : Fin q, uj b ^ 2 * wtK_53d d S γ (N n) b ≤ Mx * jetB_53d d S γ (c n u) SL uj (Kp n) := by
      rw [hsplit, hB, mul_add]
      exact add_le_add hA (hPS.trans (mul_le_mul_of_nonneg_right hMx2 hPB))
    calc c₁ * ∑ b : Fin q, u (Fin.castSucc b) ^ 2 * wtK_53d d S γ (N n) b
        ≤ c₁ * (Mx * jetB_53d d S γ (c n u) SL uj (Kp n)) := mul_le_mul_of_nonneg_left hB' hc₁.le
      _ = c' * jetB_53d d S γ (c n u) SL uj (Kp n) := by simp only [c₁]; field_simp
      _ ≤ _ := hJ
  · -- the cross entries
    obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 ha
    rw [hwj, hwe]
    exact hcn b

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **`prop:nlbeta`(a) on the noisy model with per-coordinate (power or logarithmic) weights**: `NlBetaInfoConcl`
together with the diagonal lower bounds `I_{n,bb} ≥ c wt_b(N_n)`, from the named inputs (see the module docstring
and `nlbeta_infoConcl_paper`; new: the power coordinates `S` with `|s_b| ≤ C_pw_{γ_b}`, the mixed envelope
systems, `∫φ_{K,b}² ≥ c_φwt_b(K)`, the band ratios of the power weights, the weighted decoupling and the diagonal
upper bounds `I_{n,bb} ≤ C wt_b(N_n)`). -/
theorem nlbeta_infoConcl_paper_53d (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D D₂ : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop)
    (hii : SlowVar P.f0)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - GaussianLean.Taper.closeExp d m)))
    (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    {cK Λ : ℝ} (hcK : 0 < cK) (hKpN' : ∀ᶠ n in atTop, cK * noiseFreq P.β0 (K n) ≤ Kp n)
    (hLK : ∀ n, |2 * (L n - Real.log (Kp n))| ≤ Λ)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0))
    (S : Finset (Fin q)) (hSτ : P.iτ ∉ S) (hSβ : P.iβ ∉ S) (γ : Fin q → ℝ)
    (hγ : ∀ b ∈ S, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hpow : ∀ b ∈ S, ∀ ω : E, |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)| ≤ Cp * (1 + ‖ω‖) ^ (-γ b))
    (hρP : ∀ b ∈ S, Tendsto (fun n => powW_53d d (γ b) (ρ n) / powW_53d d (γ b) (Kp n)) atTop (𝓝 0))
    (hPrat : ∀ b ∈ S, ∀ r0 : ℝ, 0 ≤ r0 →
      Tendsto (fun n => powLat_53d d (γ b) r0 (ρ n) (Kp n) / powW_53d d (γ b) (Kp n)) atTop (𝓝 0))
    (Cs : ℝ) (g' mm o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S' : Set E), EnvSys S' (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ + g' n v ω =
      P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm CA : ℝ} (hcm : 0 < cm) (hCA : 0 ≤ CA)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n →
      cm * (P.svL_53d S (fun b => v (Fin.castSucc b)) + powEnv_53d S γ (fun b => v (Fin.castSucc b)) ω) ≤
        mm n v ω)
    (hmA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      mm n v ω ≤ CA * P.svL_53d S (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d S γ (fun b => v (Fin.castSucc b)) ω)
    (hoA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      o n v ω ≤ (CA * P.svL_53d S (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d S γ (fun b => v (Fin.castSucc b)) ω) * (1 + ‖ω‖)⁻¹)
    (hND : AssNlBetaNondeg (fun Kf => (closedAnnulus 1 Kf : Set E)) P.phiK)
    {cφ : ℝ} (hcφ : 0 < cφ)
    (hφlow : ∀ᶠ Kf in atTop, ∀ b, cφ * wtK_53d d S γ Kf b ≤
      ∫ ω in (closedAnnulus 1 Kf : Set E), P.phiK Kf b ω ^ 2)
    {ce Cj : ℝ} (hce : 0 < ce)
    (hee : ∀ᶠ n in atTop, ce * (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ) ≤
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.last q) (Fin.last q))
    (hcross : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ b : Fin q,
      |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.castSucc b) (Fin.last q) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.last q) (Fin.castSucc b)| ≤
        2 * δ * Real.sqrt (wtK_53d d S γ (noiseFreq P.β0 (K n)) b *
          (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ)))
    (hupJ : ∀ᶠ n in atTop, ∀ b : Fin q, b ≠ P.iτ → b ≠ P.iβ →
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc b) (Fin.castSucc b) ≤ Cj * wtK_53d d S γ (noiseFreq P.β0 (K n)) b) :
    NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ b : Fin q,
      c * wtK_53d d S γ (noiseFreq P.β0 (K n)) b ≤
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.castSucc b) (Fin.castSucc b) := by
  set C := P.noisyCov L K xd Δ hΔ σ0sq hσ
  set M := C.toModel A
  set c : ℕ → (Fin (q + 1) → ℝ) → ℝ := fun n v => P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ
  obtain ⟨c₀, hc₀, hnd⟩ := P.hnd_of_nondeg_53d L hd S hSτ hSβ γ (fun b hb => (hγ b hb).1) hCp hpow hND hcφ
    hφlow Kp ρ hKpT (hρT.eventually_ge_atTop 1) hρK hρr hρP
  obtain ⟨c', hc', hjet⟩ := P.nlbeta_jet_lower_53d L K xd Δ hΔ σ0sq hσ hd A hii hDi m hmd hβm h hh hh0 hfill Kp hKp
    hKpT hKpN ρ hρT hρK S hSτ γ hγ hCp hpow Cs c g' mm o hgm hmm hom henv hcg hcm hCA hmlow hmA hoA hPrat hc₀ hnd
  have hN : ∀ n, 0 ≤ noiseFreq P.β0 (K n) := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨c'', hc'', hlow⟩ := hlow_of_jet_53d (d := d) (fun n => M.Info n 0 M.η0) P.iτ P.iβ S hSτ hSβ P.τβ γ
    (fun b hb => (hγ b hb).1) (fun n => noiseFreq P.β0 (K n)) Kp (fun n => (M.N n : ℝ))
    (fun n => 2 * (L n - Real.log (Kp n))) c hc' hcK hce hN (fun n => Nat.cast_nonneg _)
    (fun n v => by simp only [c, yK, ite_true]; ring) hLK hKpN' hjet hee hcross
  set w : ℕ → Fin (q + 1) → ℝ := fun n a =>
    Fin.lastCases (M.N n : ℝ) (fun b => wtK_53d d S γ (noiseFreq P.β0 (K n)) b) a
  have hw0 : ∀ n a, 0 ≤ w n a := fun n a => by
    refine Fin.lastCases ?_ (fun b => ?_) a
    · simp only [w, Fin.lastCases_last]; exact Nat.cast_nonneg _
    · simp only [w, Fin.lastCases_castSucc, wtK_53d]; split_ifs
      · exact powW_nonneg_53d _ _
      · exact pow_nonneg (hN n) d
  refine ⟨?_, c'', hc'', ?_⟩
  · refine P.nlbeta_infoConcl L K xd Δ hΔ σ0sq hσ hd hL hD hxD A hK w (C := max Cj (1 / (2 * σ0sq ^ 2))) hc''
      (fun n => by simp only [w, Fin.lastCases_castSucc, wtK_53d, if_neg hSτ])
      (fun n => by simp only [w, Fin.lastCases_castSucc, wtK_53d, if_neg hSβ]) hw0 hlow ?_
    filter_upwards [hupJ] with n hu a haτ haβ
    refine Fin.lastCases ?_ (fun b hτ hβ => ?_) a haτ haβ
    · intro _ _
      have h := (C.nlnoise_finite A n).1.2.1
      simp only [w, Fin.lastCases_last]
      have hle : M.Info n 0 M.η0 (Fin.last q) (Fin.last q) ≤ (M.N n : ℝ) / (2 * σ0sq ^ 2) := by
        have : C.σ0sq = σ0sq := rfl
        have he : C.e = Fin.last q := rfl
        rw [this, he] at h
        linarith
      refine hle.trans ?_
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
    · have hb1 : b ≠ P.iτ := fun h => hτ (by rw [h])
      have hb2 : b ≠ P.iβ := fun h => hβ (by rw [h])
      have hw' : 0 ≤ w n (Fin.castSucc b) := hw0 n _
      simp only [w, Fin.lastCases_castSucc] at hw' ⊢
      exact (hu b hb1 hb2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw')
  · filter_upwards [hlow] with n hn b
    have h1 := hn (Pi.single (Fin.castSucc b) 1)
    have hsum : ∑ a, (Pi.single (Fin.castSucc b) (1 : ℝ) : Fin (q + 1) → ℝ) a ^ 2 *
        Fin.lastCases ((M.N n : ℕ) : ℝ) (fun b => wtK_53d d S γ (noiseFreq P.β0 (K n)) b) a =
        wtK_53d d S γ (noiseFreq P.β0 (K n)) b := by
      rw [Finset.sum_eq_single (Fin.castSucc b)]
      · simp
      · intro a _ ha; simp [Pi.single_apply, ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hquad : (Pi.single (Fin.castSucc b) (1 : ℝ) : Fin (q + 1) → ℝ) ⬝ᵥ
        (M.Info n 0 M.η0 *ᵥ Pi.single (Fin.castSucc b) 1) = M.Info n 0 M.η0 (Fin.castSucc b) (Fin.castSucc b) := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hsum, hquad] at h1
    exact h1

end NlBetaFamily

end MLEJets.NlBeta

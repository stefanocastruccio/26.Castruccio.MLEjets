import MLEJets.NlBetaQuPb
import MLEJets.NlEffDesignRate

/-!
# `prop:quorders` with unknown smoothness: nondegeneracy at the scale `K`, and the band `1 ≤ |ω| ≤ ρ`

Paper: `supp/part1.tex` l.626-628 (proof of `prop:quorders`, *Lower bound*): "By Assumption `ass:nlnondeg` (resp.
`ass:nlbeta`(ii)) at the scale `K`, `∫_{1≤|ω|≤K}s_v² ≥ 2c₁Q` (as `∫_{|ω|≤K}(s_β^{(K)})² ≍ K^d`), and the band
`1 ≤ |ω| ≤ ρ` costs `Cρ^d(v'^2_τ + v_β²log²K) + CΣ_av_a²∫_{|ω|≤ρ}w_{γ_a}² = o(Q)`."

`ass:nlbeta`(ii) is used in the form of the paper: the normalised Gram matrix of `1`, `s_β^{(K)} = s_β + 2log K` and the
`s_a` in `L²({1 ≤ |ω| ≤ K})` has eigenvalues `≥ λ` for large `K` (`σ K b` below is the score of `b` in coordinates
centred at `K`: `1` for `τ`, `s_β^{(K)}` for `β`, `s_b` otherwise), together with `ass:nlnondeg`'s
`∫_{1≤|ω|≤K}s_a² ≥ c b_a(K)²`.

* `sigK`, `sv_eq_sum_sigK`: `s_v = Σ_bw_bσ_{K,b}`, `w = v` except `w_τ = v_τ + 2v_β(Lₙ − log K)`.
* **`int_sigβ_ge`**: `∫_{1≤|ω|≤K}(s_β^{(K)})² ≥ cK^d` for large `K` (from `|s_β + 2log(1+|ω|)| ≤ C_β` only; the
  paper's "`≍ K^d`").
* `band_ratio_tendsto`: `ρ^dlog²K/K^d → 0` for `ρ = max(2, log y)`, `K = ty`.
* **`nlbetaN_gram`**: there is `c₁ > 0` such that for every `t ∈ (0,½]`, with `K = t/h_n` and
  `ρ_n = max(2, log h_n⁻¹)`, eventually `2c₁Q ≤ ∫_{ρ_n≤|ω|≤K}s_v²` for every `v` (`Q` of `nlbetaN_pb_qu`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `ρ^d(1 + log 3 + log K)²/K^d → 0` for `ρ = max(2, log y)`, `K = ty`, `y → ∞`. -/
theorem band_ratio_tendsto (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {y : ℕ → ℝ}
    (hy : Tendsto y atTop atTop) :
    Tendsto (fun n => (2 * max 2 (Real.log (y n))) ^ d * (1 + Real.log 3 + Real.log (t * y n)) ^ 2 /
      (t * y n) ^ d) atTop (𝓝 0) := by
  have hL := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 (d + 2) one_ne_zero).comp hy
  have hC : Tendsto (fun n => (2 ^ d * 4 / t ^ d) * (Real.log (y n) ^ (d + 2) / (1 * y n + 0))) atTop (𝓝 0) := by
    simpa using hL.const_mul (2 ^ d * 4 / t ^ d)
  have hl3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have hl3' : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine squeeze_zero' ?_ ?_ hC
  · filter_upwards [hy.eventually_ge_atTop (1 / t)] with n hYt
    have hY0 : 0 < y n := lt_of_lt_of_le (by positivity) hYt
    positivity
  · filter_upwards [hy.eventually_ge_atTop (Real.exp 3), hy.eventually_ge_atTop (1 / t)] with n hY3 hYt
    set Y := y n
    have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 3) hY3
    have hlY : 3 ≤ Real.log Y := by
      have := Real.log_le_log (Real.exp_pos 3) hY3; rwa [Real.log_exp] at this
    have htY : 1 ≤ t * Y := by rw [div_le_iff₀ ht] at hYt; linarith
    have hY1 : 1 ≤ Y := by linarith [Real.add_one_le_exp 3]
    have hmax : max 2 (Real.log Y) = Real.log Y := max_eq_right (by linarith)
    have hlt : Real.log t ≤ 0 := Real.log_nonpos ht.le ht1
    have hltY : Real.log (t * Y) = Real.log t + Real.log Y := Real.log_mul ht.ne' hY0.ne'
    have hA0 : 0 ≤ 1 + Real.log 3 + Real.log (t * Y) := by
      have := Real.log_nonneg htY; linarith
    have hA : 1 + Real.log 3 + Real.log (t * Y) ≤ 2 * Real.log Y := by rw [hltY]; linarith
    have hB : t ^ d * Y ≤ (t * Y) ^ d := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hY1 (by omega)) (by positivity)
    have hlog0 : 0 ≤ Real.log Y := by linarith
    rw [hmax]
    calc (2 * Real.log Y) ^ d * (1 + Real.log 3 + Real.log (t * Y)) ^ 2 / (t * Y) ^ d
        ≤ (2 * Real.log Y) ^ d * (2 * Real.log Y) ^ 2 / (t ^ d * Y) := by
          apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0 hA 2)
            (by positivity)) (by positivity) hB
      _ = 2 ^ d * 4 / t ^ d * (Real.log Y ^ (d + 2) / (1 * Y + 0)) := by
          rw [mul_pow, mul_pow, pow_add]
          field_simp
          ring

lemma bSqP_zero_eq (K : ℝ) : bSqP d 0 K = ∫ ω in (closedAnnulus 1 K : Set E), (1 : ℝ) := by
  unfold bSqP; congr 1; funext ω; simp [wP]

/-- **`∫_{1≤|ω|≤K}(s_β^{(K)})² ≥ cK^d`** for large `K`, for any continuous `g` with `|g + 2log(1+|ω|)| ≤ C`
(`s_β^{(K)} = g + 2log K`). -/
theorem int_sigβ_ge (hd : 1 ≤ d) {g : E → ℝ} (hgc : Continuous g) {C : ℝ}
    (hg : ∀ ω, |g ω + 2 * Real.log (1 + ‖ω‖)| ≤ C) :
    ∃ c > (0 : ℝ), ∀ᶠ K : ℝ in atTop, c * K ^ d ≤ ∫ ω in (closedAnnulus 1 K : Set E), (g ω + 2 * Real.log K) ^ 2 := by
  have hd0 : 0 < d := hd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hg 0)
  set a : ℝ := (C + 1) / 2
  obtain ⟨c0, hc0, H⟩ := MLEJets.Bridge.P1ScoreFamily.bSqP_ge_pow_all (d := d) hd0 le_rfl (by rw [mul_zero]; positivity)
  have hea : 0 < Real.exp (-a) := Real.exp_pos _
  have hT : Tendsto (fun K : ℝ => K * Real.exp (-a) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const hea)
  refine ⟨c0 * (Real.exp (-a) / 2) ^ d, by positivity, ?_⟩
  filter_upwards [hT.eventually H, (tendsto_id.atTop_mul_const hea).eventually_ge_atTop 2,
    eventually_ge_atTop 1] with K hK hK2 hK1
  set K' := K * Real.exp (-a) - 1
  have hK'1 : 1 ≤ K' := by simp only [K']; simp only [id] at hK2; linarith
  have hK'K : K' ≤ K := by
    have : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by simp only [a]; linarith)
    simp only [K']; nlinarith
  rw [mul_zero, sub_zero, Real.rpow_natCast] at hK
  have hint : IntegrableOn (fun ω : E => (g ω + 2 * Real.log K) ^ 2) (closedAnnulus 1 K) :=
    ((hgc.add continuous_const).pow 2).continuousOn.integrableOn_compact (closedAnnulus_isCompact _ _)
  have hsub : (closedAnnulus 1 K' : Set E) ⊆ closedAnnulus 1 K := fun ω hω => ⟨hω.1, hω.2.trans hK'K⟩
  have hge : ∫ ω in (closedAnnulus 1 K' : Set E), (1 : ℝ) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), (g ω + 2 * Real.log K) ^ 2 := by
    refine setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact (closedAnnulus_isCompact _ _))
      (hint.mono_set hsub)
      (closedAnnulus_measurableSet _ _) fun ω hω => ?_
    have hω0 : 0 < 1 + ‖ω‖ := by positivity
    have hle : 1 + ‖ω‖ ≤ K * Real.exp (-a) := by have := hω.2; simp only [K'] at this; linarith
    have hlog : Real.log (1 + ‖ω‖) ≤ Real.log K - a := by
      have := Real.log_le_log hω0 hle
      rwa [Real.log_mul (by linarith) hea.ne', Real.log_exp] at this
    have h1 := (abs_le.1 (hg ω)).1
    have : 1 ≤ g ω + 2 * Real.log K := by simp only [a] at hlog; linarith
    nlinarith
  have hmono : ∫ ω in (closedAnnulus 1 K' : Set E), (g ω + 2 * Real.log K) ^ 2 ≤
      ∫ ω in (closedAnnulus 1 K : Set E), (g ω + 2 * Real.log K) ^ 2 :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem (closedAnnulus_measurableSet _ _)
      fun ω _ => sq_nonneg _) (Eventually.of_forall hsub)
  rw [← bSqP_zero_eq] at hge
  have hKK : Real.exp (-a) / 2 * K ≤ K' := by simp only [K']; simp only [id] at hK2; linarith
  calc c0 * (Real.exp (-a) / 2) ^ d * K ^ d = c0 * (Real.exp (-a) / 2 * K) ^ d := by rw [mul_pow]; ring
    _ ≤ c0 * K' ^ d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hKK d) hc0.le
    _ ≤ _ := hK.trans (hge.trans hmono)

lemma sum_mul_le_sum_abs_mul {ι : Type*} [Fintype ι] (x y : ι → ℝ) (hx : ∀ b, 0 ≤ x b) :
    ∑ b, x b * y b ≤ (∑ b, |y b|) * ∑ b, x b := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  calc x b * y b ≤ x b * |y b| := mul_le_mul_of_nonneg_left (le_abs_self _) (hx b)
    _ ≤ ∑ j, |y b| * x j := by
        rw [mul_comm]; exact Finset.single_le_sum (f := fun j => |y b| * x j)
          (fun j _ => mul_nonneg (abs_nonneg _) (hx j)) (Finset.mem_univ b)

lemma bSqP_nonneg' (γ K : ℝ) : 0 ≤ bSqP d γ K := by
  unfold bSqP; exact setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- The score of `b` in coordinates centred at `K`: `s_β + 2log K` for `β`, `s_b` otherwise. -/
def sigK (K : ℝ) (b : Fin q) (ω : E) : ℝ := P.sc b ω + if b = P.iβ then 2 * Real.log K else 0

lemma sum_split3 (f : Fin q → ℝ) :
    ∑ b, f b = f P.iτ + f P.iβ + ∑ b, (if b = P.iτ ∨ b = P.iβ then 0 else f b) := by
  have h : ∀ b, f b = (if b = P.iτ ∨ b = P.iβ then 0 else f b) + (if b = P.iτ then f P.iτ else 0) +
      (if b = P.iβ then f P.iβ else 0) := fun b => by
    by_cases h1 : b = P.iτ
    · subst h1; simp [P.τβ]
    · by_cases h2 : b = P.iβ
      · subst h2; simp [h1]
      · simp [h1, h2]
  conv_lhs => rw [Finset.sum_congr rfl fun b _ => h b]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

/-- `s_v = Σ_bw_bσ_{K,b}` with `w = v` except `w_τ = v_τ + 2v_β(Lₙ − log K)`. -/
theorem sv_eq_sum_sigK (L : ℕ → ℝ) (n : ℕ) (v : Fin q → ℝ) (K : ℝ) (ω : E) :
    P.symb L n v ω = ∑ b, Function.update v P.iτ (v P.iτ + 2 * v P.iβ * (L n - Real.log K)) b * P.sigK K b ω := by
  set w := Function.update v P.iτ (v P.iτ + 2 * v P.iβ * (L n - Real.log K))
  have hwτ : w P.iτ = v P.iτ + 2 * v P.iβ * (L n - Real.log K) := by simp [w]
  have hwβ : w P.iβ = v P.iβ := by simp [w, P.τβ.symm]
  have hmk : ∀ b, P.mkP w b = P.mkP v b := fun b => by
    unfold mkP
    by_cases h : b = P.iτ ∨ b = P.iβ
    · simp [h]
    · simp only [h, ite_false]; push Not at h; simp [w, h.1]
  have e1 : ∑ b, w b * P.sigK K b ω = ∑ b, w b * P.sc b ω + w P.iβ * (2 * Real.log K) := by
    simp only [sigK, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have e2 := P.sum_mk w ω
  simp only [hmk] at e2
  rw [e1, P.symb_split_K L n v K ω]
  rw [P.sc_τ, hwτ, hwβ] at e2
  rw [hwβ]
  linarith

/-- The algebra of the nondegeneracy step: `c_min Q ≤ Σ_bw_b²I_b`. -/
lemma gram_alg (v : Fin q → ℝ) (c0 K : ℝ) (I : Fin q → ℝ) (γ : Fin q → ℝ) {cmin ca cβ cb : ℝ}
    (h1 : cmin ≤ ca) (h2 : cmin ≤ cβ) (h3 : cmin ≤ cb) (hKd : 0 ≤ K ^ d)
    (hτ : ca * K ^ d ≤ I P.iτ) (hβ : cβ * K ^ d ≤ I P.iβ)
    (hb : ∀ b, b ≠ P.iτ → b ≠ P.iβ → cb * bSqP d (γ b) K ≤ I b) :
    cmin * ((c0 ^ 2 + v P.iβ ^ 2) * K ^ d + ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) K) ≤
      ∑ b, Function.update v P.iτ c0 b ^ 2 * I b := by
  set w := Function.update v P.iτ c0
  have hwτ : w P.iτ = c0 := by simp [w]
  have hwβ : w P.iβ = v P.iβ := by simp [w, P.τβ.symm]
  rw [P.sum_split3 (fun b => w b ^ 2 * I b), hwτ, hwβ]
  have e1 : cmin * (c0 ^ 2 * K ^ d) ≤ c0 ^ 2 * I P.iτ := by
    calc cmin * (c0 ^ 2 * K ^ d) = c0 ^ 2 * (cmin * K ^ d) := by ring
      _ ≤ c0 ^ 2 * (ca * K ^ d) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hKd) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hτ (sq_nonneg _)
  have e2 : cmin * (v P.iβ ^ 2 * K ^ d) ≤ v P.iβ ^ 2 * I P.iβ := by
    calc cmin * (v P.iβ ^ 2 * K ^ d) = v P.iβ ^ 2 * (cmin * K ^ d) := by ring
      _ ≤ v P.iβ ^ 2 * (cβ * K ^ d) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hKd) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hβ (sq_nonneg _)
  have e3 : cmin * ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) K ≤
      ∑ b, (if b = P.iτ ∨ b = P.iβ then 0 else w b ^ 2 * I b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hbb : b = P.iτ ∨ b = P.iβ
    · have : P.mkP v b = 0 := by simp only [mkP, hbb, ite_true]
      simp [this, hbb]
    · have hm : P.mkP v b = v b := by simp only [mkP, hbb, ite_false]
      rw [ite_eq_right hbb]
      push Not at hbb
      have hwb : w b = v b := by simp [w, hbb.1]
      rw [hwb, hm]
      have hb0 := bSqP_nonneg' (d := d) (γ b) K
      calc cmin * (v b ^ 2 * bSqP d (γ b) K) = v b ^ 2 * (cmin * bSqP d (γ b) K) := by ring
        _ ≤ v b ^ 2 * (cb * bSqP d (γ b) K) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hb0) (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hb b hbb.1 hbb.2) (sq_nonneg _)
  have : cmin * ((c0 ^ 2 + v P.iβ ^ 2) * K ^ d + ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) K) =
      cmin * (c0 ^ 2 * K ^ d) + cmin * (v P.iβ ^ 2 * K ^ d) + cmin * ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) K := by
    ring
  linarith

lemma symb_continuous (hsc : ∀ b, Continuous (P.sc b)) (L : ℕ → ℝ) (n : ℕ) (v : Fin q → ℝ) :
    Continuous (P.symb L n v) := by
  have : P.symb L n v = fun ω => (v P.iτ + 2 * v P.iβ * (L n - Real.log 1)) +
      (v P.iβ * (P.sc P.iβ ω + 2 * Real.log 1) + ∑ b, P.mkP v b * P.sc b ω) :=
    funext fun ω => P.symb_split_K L n v 1 ω
  rw [this]
  have hs : Continuous fun ω => ∑ b, P.mkP v b * P.sc b ω := by
    refine continuous_finsetSum _ fun b _ => ?_
    exact continuous_const.mul (hsc b)
  exact continuous_const.add ((continuous_const.mul ((hsc _).add continuous_const)).add hs)

end NlBetaFamily

end MLEJets.NlBeta

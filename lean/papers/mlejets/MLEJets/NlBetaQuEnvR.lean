import MLEJets.NlBetaQuDecomp
import MLEJets.NlBetaMaternEnv

/-!
# The envelope system of the truncated symbol `r^≤` on `𝒦` (power systems plus a logarithmic one)

Paper: `supp/part1.tex`, proof of `prop:qumle`, *(K) on `Uₙ`*: "The non-constant part `g_p^≤` of `r^≤` has an
envelope system on `𝒦` (power systems with `B_a = C|Δₐu_a|` […] plus a logarithmic one with `B = C|β − β₀|`)";
`ass:nlbeta`(i) (Assumption F on `Θ'`, part (iii) at every point, `|∇_ωlog f| ≤ C(1+|ω|)⁻¹`).

* **`envSys_mixed`** (general): a symbol with a global bound `|g| ≤ C_m(Σ_bB_bw_{γ_b} + B_lΛ_K)` and the local
  Lipschitz bound `|g(ω) − g(k)| ≤ |ω − k|C_o(Σ_bB_bw_{γ_b+1}(k) + B_l(1+|k|)⁻¹)` on `|ω − k| ≤ |k|/2` (`k ∈ 𝒦`) has
  the envelope system `m = M(Σ_bB_bw_{γ_b} + B_lΛ_K)`, `o = M(Σ_bB_bw_{γ_b+1} + B_l(1+|ω|)⁻¹)`, `M = 4C_m + C_o`,
  `C_s = 2^{d/2+1}` (`0 ≤ 2γ_b ≤ d`).
* `QuNearG`: the ω-gradient of the centred log ratio `Φ_θ = ℓ_θ − ℓ₀ + 2(β−β₀)log(1+|ω|)` on `Θ_c` (at `η₀`):
  `‖∇_ωΦ_θ‖ ≤ C_G(|β−β₀|(1+|ω|)⁻¹ + Σ_{j≠τ,β}|θ_j − ϑ₀_j|w_{γ_j+1})` for `ω ≠ 0`. **Analytic input not stated in
  this form in the paper**: the paper assumes Assumption F(iii) at every point of `Θ'` (gradient bounds of the scores
  in `ω`); the bound on `∇_ωΦ_θ` follows from it by integrating `∂_θ∇_ω = ∇_ω∂_θ` along the segment, which needs the
  symmetry of the mixed derivatives (not formalised here).
* **`envSys_rTr`**: on `𝒰ₙ` with `bₙlog(1+A) ≤ B_b`, `1 ≤ K`, `3K/2 ≤ A`, `2 ≤ ρ`, the symbol `r^≤ − c_K`
  (`c_K = e^{δ_τ − 2δ_βlog K} − 1`) has an envelope system on `{ρ ≤ |k| ≤ K}` of the form of `envSys_mixed` with
  `B_b = |δ_b|` (`b ≠ τ, β`), `B_l = |δ_β|`, and its `m` dominates the weights of the decomposition `decomp_rTr`.
* **`quRemEnv_of_band`**: hence `QuRemEnv` (the input of `quSymEnv_rTr`) from the band and identification bounds
  alone.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma sum_mul_le_of_le {p : ℕ} (a x y : Fin p → ℝ) (ha : ∀ b, 0 ≤ a b) {T : ℝ} (h : ∀ b, x b ≤ T * y b) :
    ∑ b, a b * x b ≤ T * ∑ b, a b * y b := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have := mul_le_mul_of_nonneg_left (h b) (ha b)
  linarith

/-- `Λ_K(ω) ≤ Λ_K(k) + |log((1+|ω|)/(1+|k|))|`. -/
lemma lamE_le_add_log {K : ℝ} (hK : 0 < K) (ω k : E) :
    lamE K⁻¹ ω ≤ lamE K⁻¹ k + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| := by
  unfold lamE
  have e : Real.log (K⁻¹ * (1 + ‖ω‖)) = Real.log (K⁻¹ * (1 + ‖k‖)) + Real.log ((1 + ‖ω‖) / (1 + ‖k‖)) := by
    rw [Real.log_mul (inv_pos.2 hK).ne' (by positivity), Real.log_mul (inv_pos.2 hK).ne' (by positivity),
      Real.log_div (by positivity) (by positivity)]; ring
  rw [e]
  have := abs_add_le (Real.log (K⁻¹ * (1 + ‖k‖))) (Real.log ((1 + ‖ω‖) / (1 + ‖k‖)))
  linarith

set_option maxHeartbeats 1000000 in
/-- **Mixed envelope systems from a global bound and a local Lipschitz bound** (see the module docstring). -/
theorem envSys_mixed (hd : 1 ≤ d) {K : ℝ} (hK : 0 < K) {p : ℕ} (γ : Fin p → ℝ)
    (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) (Bv : Fin p → ℝ) (hBv : ∀ b, 0 ≤ Bv b) {Bl : ℝ} (hBl : 0 ≤ Bl)
    {Cm Co : ℝ} (hCm : 0 ≤ Cm) (hCo : 0 ≤ Co) (S : Set E) (g : E → ℝ)
    (hm : ∀ ω, |g ω| ≤ Cm * (∑ b, Bv b * wP (γ b) ω + Bl * lamE K⁻¹ ω))
    (hl : ∀ k ∈ S, ∀ ω, ‖ω - k‖ ≤ ‖k‖ / 2 →
      |g ω - g k| ≤ ‖ω - k‖ * (Co * (∑ b, Bv b * wP (γ b + 1) k + Bl * (1 + ‖k‖)⁻¹))) :
    EnvSys S g (fun ω => (4 * Cm + Co) * (∑ b, Bv b * wP (γ b) ω + Bl * lamE K⁻¹ ω))
      (fun ω => (4 * Cm + Co) * (∑ b, Bv b * wP (γ b + 1) ω + Bl * (1 + ‖ω‖)⁻¹))
      ((2 : ℝ) ^ ((d : ℝ) / 2 + 1)) := by
  set G : ℝ := (d : ℝ) / 2 + 1
  set T : ℝ := (2 : ℝ) ^ G
  have hG1 : 1 ≤ G := by simp only [G]; have : (0 : ℝ) ≤ d / 2 := by positivity
                         linarith
  have hT2 : 2 ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hG1
    simpa [T] using this
  have hT0 : 0 < T := by linarith
  set M := 4 * Cm + Co
  have hM : 0 ≤ M := by positivity
  set mT : E → ℝ := fun ω => ∑ b, Bv b * wP (γ b) ω + Bl * lamE K⁻¹ ω
  set oT : E → ℝ := fun ω => ∑ b, Bv b * wP (γ b + 1) ω + Bl * (1 + ‖ω‖)⁻¹
  have hm0 : ∀ ω, 0 ≤ mT ω := fun ω => add_nonneg (Finset.sum_nonneg fun b _ =>
    mul_nonneg (hBv b) (wP_nonneg _ _)) (mul_nonneg hBl ((zero_le_one).trans (one_le_lamE _ _)))
  have ho0 : ∀ ω, 0 ≤ oT ω := fun ω => add_nonneg (Finset.sum_nonneg fun b _ =>
    mul_nonneg (hBv b) (wP_nonneg _ _)) (mul_nonneg hBl (by positivity))
  -- comparabilities
  have hmc : ∀ ω k : E, ‖ω - k‖ ≤ ‖k‖ / 2 → mT ω ≤ T * mT k := fun ω k h => by
    have h1 : ∑ b, Bv b * wP (γ b) ω ≤ T * ∑ b, Bv b * wP (γ b) k :=
      sum_mul_le_of_le _ _ _ hBv fun b => (rpow_neg_near h (hγ b).1 (by simp only [G]; linarith [(hγ b).2] : γ b ≤ G)).1
    have h2 : lamE K⁻¹ ω ≤ T * lamE K⁻¹ k :=
      (lamE_comp hK h).1.trans (mul_le_mul_of_nonneg_right hT2 ((zero_le_one).trans (one_le_lamE _ _)))
    simp only [mT, mul_add]
    have := mul_le_mul_of_nonneg_left h2 hBl
    nlinarith
  have hoc : ∀ ω k : E, ‖ω - k‖ ≤ ‖k‖ / 2 → oT ω ≤ T * oT k := fun ω k h => by
    have h1 : ∑ b, Bv b * wP (γ b + 1) ω ≤ T * ∑ b, Bv b * wP (γ b + 1) k :=
      sum_mul_le_of_le _ _ _ hBv fun b =>
        (rpow_neg_near h (by linarith [(hγ b).1]) (by simp only [G]; linarith [(hγ b).2])).1
    have h2 : (1 + ‖ω‖)⁻¹ ≤ T * (1 + ‖k‖)⁻¹ :=
      (inv_one_add_comp h).2.trans (mul_le_mul_of_nonneg_right hT2 (by positivity))
    simp only [oT, mul_add]
    have := mul_le_mul_of_nonneg_left h2 hBl
    nlinarith
  have hsym : ∀ ω k : E, ‖ω - k‖ ≤ ‖k‖ / 2 → ‖k - ω‖ ≤ ‖ω‖ := fun ω k h => by
    have := (norm_comp_half h).1
    rw [norm_sub_rev]; linarith
  refine ⟨fun ω => mul_nonneg hM (hm0 ω), fun ω => mul_nonneg hM (ho0 ω), fun ω k h => ?_, fun ω k h => ?_,
    fun ω _ => ?_, fun k hk ω => ?_, fun k hk ω h => ?_⟩
  · -- `m` comparable
    have hk : mT k ≤ T * mT ω := by
      -- reverse comparability via `rpow_neg_near` (second part) and `lamE_comp`
      have h1 : ∑ b, Bv b * wP (γ b) k ≤ T * ∑ b, Bv b * wP (γ b) ω :=
        sum_mul_le_of_le _ _ _ hBv fun b => (rpow_neg_near h (hγ b).1 (by simp only [G]; linarith [(hγ b).2] : γ b ≤ G)).2
      have h2 : lamE K⁻¹ k ≤ T * lamE K⁻¹ ω :=
        (lamE_comp hK h).2.trans (mul_le_mul_of_nonneg_right hT2 ((zero_le_one).trans (one_le_lamE _ _)))
      simp only [mT, mul_add]
      have := mul_le_mul_of_nonneg_left h2 hBl
      nlinarith
    have h1 := hmc ω k h
    constructor
    · rw [inv_mul_le_iff₀ hT0]
      have := mul_le_mul_of_nonneg_left hk hM
      nlinarith
    · have := mul_le_mul_of_nonneg_left h1 hM
      nlinarith
  · -- `o` comparable
    have hk : oT k ≤ T * oT ω := by
      have h1 : ∑ b, Bv b * wP (γ b + 1) k ≤ T * ∑ b, Bv b * wP (γ b + 1) ω :=
        sum_mul_le_of_le _ _ _ hBv fun b =>
          (rpow_neg_near h (by linarith [(hγ b).1]) (by simp only [G]; linarith [(hγ b).2])).2
      have h2 : (1 + ‖k‖)⁻¹ ≤ T * (1 + ‖ω‖)⁻¹ :=
        (inv_one_add_comp h).1.trans (mul_le_mul_of_nonneg_right hT2 (by positivity))
      simp only [oT, mul_add]
      have := mul_le_mul_of_nonneg_left h2 hBl
      nlinarith
    have h1 := hoc ω k h
    constructor
    · rw [inv_mul_le_iff₀ hT0]
      have := mul_le_mul_of_nonneg_left hk hM
      nlinarith
    · have := mul_le_mul_of_nonneg_left h1 hM
      nlinarith
  · -- (S1a)
    refine (hm ω).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (hm0 ω)
  · -- (S1b)
    rw [finrank_euclideanSpace_fin]
    set P : ℝ := (1 + ‖ω - k‖) ^ ((d : ℝ) / 2)
    have hP1 : 1 ≤ P := Real.one_le_rpow (by linarith [norm_nonneg (ω - k)]) (by positivity)
    have hpow : ∑ b, Bv b * wP (γ b) ω ≤ P * ∑ b, Bv b * wP (γ b) k :=
      sum_mul_le_of_le _ _ _ hBv fun b => by
        unfold wP
        refine (peetre_rpow ω k (hγ b).1).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (ω - k)]) (by linarith [(hγ b).2])
    have hlam : lamE K⁻¹ ω ≤ 3 * P * lamE K⁻¹ k := by
      have h1 := lamE_le_add_log hK ω k
      have h2 := abs_log_ratio_le_log (ω := ω) (k := k)
      have h3 := log_one_add_le_two_rpow (d := d) hd (norm_nonneg (ω - k))
      have h4 := one_le_lamE K⁻¹ k
      nlinarith
    have hmω : mT ω ≤ 3 * P * mT k := by
      simp only [mT, mul_add]
      have := mul_le_mul_of_nonneg_left hlam hBl
      have hs0 : 0 ≤ ∑ b, Bv b * wP (γ b) k := Finset.sum_nonneg fun b _ => mul_nonneg (hBv b) (wP_nonneg _ _)
      nlinarith
    have hmk := hm0 k
    calc |g ω - g k| ≤ |g ω| + |g k| := abs_sub _ _
      _ ≤ Cm * mT ω + Cm * mT k := add_le_add (hm ω) (hm k)
      _ ≤ Cm * (3 * P * mT k) + Cm * (P * mT k) := by
          gcongr
          nlinarith
      _ ≤ P * (M * mT k) := by
          have : 0 ≤ P * mT k := by positivity
          nlinarith
  · -- (S2)
    refine (hl k hk ω h).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (ho0 k)) (norm_nonneg _)

/-- `|log(a/b)| ≤ |a − b|/m` for `0 < m ≤ a, b`. -/
lemma abs_log_div_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log (a / b)| ≤ |a - b| / m := by
  have ha0 : 0 < a := lt_of_lt_of_le hm ha
  have hb0 : 0 < b := lt_of_lt_of_le hm hb
  rw [abs_le]
  constructor
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    have e : Real.log (b / a) = -Real.log (a / b) := by
      rw [Real.log_div hb0.ne' ha0.ne', Real.log_div ha0.ne' hb0.ne']; ring
    rw [e] at h1
    have h2 : b / a - 1 = (b - a) / a := by field_simp
    have h3 : (b - a) / a ≤ |a - b| / m := by
      rw [div_le_div_iff₀ ha0 hm]
      have : b - a ≤ |a - b| := by rw [abs_sub_comm]; exact le_abs_self _
      nlinarith [abs_nonneg (a - b)]
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    have h2 : a / b - 1 = (a - b) / b := by field_simp
    have h3 : (a - b) / b ≤ |a - b| / m := by
      rw [div_le_div_iff₀ hb0 hm]
      nlinarith [le_abs_self (a - b), abs_nonneg (a - b)]
    linarith

lemma wP_add_one (γ : ℝ) (ω : E) : wP (γ + 1) ω = wP γ ω * (1 + ‖ω‖)⁻¹ := by
  unfold wP
  rw [neg_add, Real.rpow_add (by positivity), Real.rpow_neg_one]

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **The ω-gradient of the centred log ratio** `Φ_θ = ℓ_θ − ℓ₀ + 2(β−β₀)log(1+|ω|)` on `Θ_c` at `η₀` (see the
module docstring; an analytic input in this form). -/
structure QuNearG (Θc : Set (Fin q → ℝ)) (γ : Fin q → ℝ) (CG : ℝ)
    (Lg : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) : Prop where
  nonneg : 0 ≤ CG
  deriv : ∀ θ ∈ Θc, ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => P.ℓ θ P.η0 ω - P.ℓ P.ϑ0 P.η0 ω +
    2 * (θ P.iβ - P.ϑ0 P.iβ) * Real.log (1 + ‖ω‖)) (Lg θ ω) ω
  bound : ∀ θ ∈ Θc, ∀ ω : E, ω ≠ 0 → ‖Lg θ ω‖ ≤ CG * (|θ P.iβ - P.ϑ0 P.iβ| * (1 + ‖ω‖)⁻¹ +
    ∑ j, (if j = P.iτ ∨ j = P.iβ then 0 else |θ j - P.ϑ0 j|) * wP (γ j + 1) ω)

/-- The centring constant at scale `K`, `c_K = e^{δ_τ − 2δ_βlog K} − 1`. -/
def cKT (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) (K : ℝ) : ℝ :=
  Real.exp (P.dlt L Δ n u P.iτ - 2 * P.dlt L Δ n u P.iβ * Real.log K) - 1

/-- The power coefficients `B_b = |δ_b|` (`b ≠ τ, β`). -/
def BvT (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) (b : Fin q) : ℝ :=
  if b = P.iτ ∨ b = P.iβ then 0 else |P.dlt L Δ n u b|

lemma BvT_nonneg (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) (b : Fin q) :
    0 ≤ P.BvT L Δ n u b := by
  unfold BvT; split_ifs <;> positivity

/-- `Σ_c BwT_c(1+|ω|)^{-γT_c} ≤ e^{B_m}C_F(Σ_bB_bw_{γT_b} + |δ_β|)`. -/
lemma sum_BwT_le (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (u : Fin q → ℝ) (γ : Fin q → ℝ) {CF Bm : ℝ}
    (hCF : 0 ≤ CF) (ω : E) :
    ∑ c, P.BwT L Δ n u CF Bm c * (1 + ‖ω‖) ^ (-P.γT γ c) ≤
      Real.exp Bm * CF * (∑ b, P.BvT L Δ n u b * wP (P.γT γ b) ω + |P.dlt L Δ n u P.iβ|) := by
  classical
  have hterm : ∀ c, P.BwT L Δ n u CF Bm c * (1 + ‖ω‖) ^ (-P.γT γ c) ≤
      Real.exp Bm * CF * (P.BvT L Δ n u c * wP (P.γT γ c) ω +
        (if c = P.iβ then |P.dlt L Δ n u P.iβ| else 0)) := fun c => by
    by_cases hcτ : c = P.iτ
    · subst hcτ
      simp only [BwT, BvT, ite_eq_left rfl, true_or, ite_true, zero_mul, zero_add, ite_eq_right P.τβ, mul_zero, le_refl]
    · by_cases hcβ : c = P.iβ
      · subst hcβ
        have hg : P.γT γ P.iβ = 0 := by simp [γT]
        simp only [BwT, BvT, ite_eq_right hcτ, ite_eq_left rfl, or_true, ite_true, hg, neg_zero, Real.rpow_zero, mul_one,
          zero_mul, zero_add, le_refl]
      · have hg : P.γT γ c = γ c := by simp [γT, hcτ, hcβ]
        have hv : P.BvT L Δ n u c = |P.dlt L Δ n u c| := by simp [BvT, hcτ, hcβ]
        simp only [BwT, ite_eq_right hcτ, ite_eq_right hcβ, hg, hv, add_zero, wP]
        ring_nf; exact le_refl _
  refine (Finset.sum_le_sum fun c _ => hterm c).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ P.iβ, ite_eq_left (Finset.mem_univ _)]

set_option maxHeartbeats 2000000 in
/-- **The envelope system of `r^≤ − c_K` on `{ρ ≤ |k| ≤ K}`** (see the module docstring). -/
theorem envSys_rTr (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d)
    {R CF BH CG : ℝ} (hN : P.QuNearF Θc H (fun j => wP (γ j)) R CF BH)
    {Lg : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)} (hG : P.QuNearG Θc γ CG Lg)
    (b : ℕ → ℝ) {n : ℕ} {u : Fin q → ℝ}
    (hu : u ∈ P.calU L Δ Θc b n) {A Bb K ρ : ℝ} (hbA : b n * Real.log (1 + A) ≤ Bb) (hK1 : 1 ≤ K)
    (hKA : 3 / 2 * K ≤ A) (hρ : 2 ≤ ρ) :
    EnvSys {k : E | ρ ≤ ‖k‖ ∧ ‖k‖ ≤ K}
      (fun ω => P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω - P.cKT L Δ n u K)
      (fun ω => (4 * (Real.exp ((1 + CF) * R + BH + 2 * Bb) * (CF + 2)) +
          Real.exp ((1 + CF) * R + BH + 2 * Bb) * (CG * 2 ^ ((d : ℝ) / 2 + 1) + 4)) *
        (∑ b, P.BvT L Δ n u b * wP (P.γT γ b) ω + |P.dlt L Δ n u P.iβ| * lamE K⁻¹ ω))
      (fun ω => (4 * (Real.exp ((1 + CF) * R + BH + 2 * Bb) * (CF + 2)) +
          Real.exp ((1 + CF) * R + BH + 2 * Bb) * (CG * 2 ^ ((d : ℝ) / 2 + 1) + 4)) *
        (∑ b, P.BvT L Δ n u b * wP (P.γT γ b + 1) ω + |P.dlt L Δ n u P.iβ| * (1 + ‖ω‖)⁻¹))
      ((2 : ℝ) ^ ((d : ℝ) / 2 + 1)) := by
  classical
  set Bm := (1 + CF) * R + BH + 2 * Bb with hBm
  have hK0 : 0 < K := by linarith
  have hA : 0 ≤ A := by linarith
  obtain ⟨h1, -, -, -, -, -, hg1b, -, -, -, -⟩ := P.decomp_rTr L Kd x Δ γ hN b hu hA hbA
  obtain ⟨hθ, hb⟩ := hu
  have hCF := hN.CF_nonneg
  have hBH := hN.BH_nonneg
  have hR := hN.R_nonneg
  have hCG := hG.nonneg
  have hb0 : 0 ≤ b n := (abs_nonneg _).trans hb
  have hlogA : 0 ≤ Real.log (1 + A) := Real.log_nonneg (by linarith)
  have hBb : 0 ≤ Bb := le_trans (mul_nonneg hb0 hlogA) hbA
  set δ := P.dlt L Δ n u
  have hδβ : |δ P.iβ| ≤ b n := by
    simp only [δ, dlt]; rw [P.cptN_beta]; simpa using hb
  have hδa : ∀ a, |δ a| ≤ R := fun a =>
    (Finset.single_le_sum (f := fun a => |P.cptN L Δ n u a - P.ϑ0 a|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a)).trans (hN.bdd _ hθ)
  have hRR : R ≤ (1 + CF) * R := by nlinarith
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlogKA : Real.log K ≤ Real.log (1 + A) := Real.log_le_log hK0 (by linarith)
  -- exponents
  have hψ : ∀ ω : E, |δ P.iτ - 2 * δ P.iβ * Real.log (1 + min ‖ω‖ A)| ≤ Bm := fun ω => by
    have hl0 : 0 ≤ Real.log (1 + min ‖ω‖ A) := Real.log_nonneg (by have := le_min (norm_nonneg ω) hA; linarith)
    have hl1 : Real.log (1 + min ‖ω‖ A) ≤ Real.log (1 + A) :=
      Real.log_le_log (by have := le_min (norm_nonneg ω) hA; linarith) (by linarith [min_le_right ‖ω‖ A])
    have h1 : |2 * δ P.iβ * Real.log (1 + min ‖ω‖ A)| ≤ 2 * Bb := by
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hl0]
      have : |δ P.iβ| * Real.log (1 + min ‖ω‖ A) ≤ b n * Real.log (1 + A) := mul_le_mul hδβ hl1 hl0 hb0
      linarith
    have h2 := hδa P.iτ
    calc _ ≤ |δ P.iτ| + |2 * δ P.iβ * Real.log (1 + min ‖ω‖ A)| := abs_sub _ _
      _ ≤ _ := by linarith
  have hψK : |δ P.iτ - 2 * δ P.iβ * Real.log K| ≤ Bm := by
    have h1 : |2 * δ P.iβ * Real.log K| ≤ 2 * Bb := by
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hlogK0]
      have : |δ P.iβ| * Real.log K ≤ b n * Real.log (1 + A) := mul_le_mul hδβ hlogKA hlogK0 hb0
      linarith
    have h2 := hδa P.iτ
    calc _ ≤ |δ P.iτ| + |2 * δ P.iβ * Real.log K| := abs_sub _ _
      _ ≤ _ := by linarith
  obtain ⟨hmain, -, -⟩ := P.range_calU L Kd x Δ hN b ⟨hθ, hb⟩ hN.η0mem
  have hφ : ∀ ω : E, ‖ω‖ ≤ A → |P.ℓ (P.cptN L Δ n u) P.η0 ω - P.ℓ P.ϑ0 P.η0 ω| ≤ Bm := fun ω hω => by
    have h1 := hmain ω
    have hl1 : Real.log (1 + ‖ω‖) ≤ Real.log (1 + A) := Real.log_le_log (by positivity) (by linarith)
    have : b n * Real.log (1 + ‖ω‖) ≤ Bb := (mul_le_mul_of_nonneg_left hl1 hb0).trans hbA
    linarith
  have hrE : ∀ ω : E, (P.p1CovC L Kd x Δ).rE n u P.η0 ω =
      Real.exp (P.ℓ (P.cptN L Δ n u) P.η0 ω - P.ℓ P.ϑ0 P.η0 ω) - 1 := fun ω => by
    have := P.one_add_rE L Kd x Δ n u P.η0 ω; linarith
  have hBv := P.BvT_nonneg L Δ n u
  have hγT := P.γT_bounds γ hγ
  set Cm := Real.exp Bm * (CF + 2)
  set Co := Real.exp Bm * (CG * 2 ^ ((d : ℝ) / 2 + 1) + 4)
  refine envSys_mixed hd hK0 (P.γT γ) hγT (P.BvT L Δ n u) hBv (abs_nonneg (δ P.iβ)) (by positivity)
    (by positivity) _ _ (fun ω => ?_) (fun k hk ω hωk => ?_)
  · -- the global bound
    have hl1 := one_le_lamE K⁻¹ ω
    have hS0 : 0 ≤ ∑ b, P.BvT L Δ n u b * wP (P.γT γ b) ω :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hBv b) (wP_nonneg _ _)
    have hsplit : P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω - P.cKT L Δ n u K =
        P.g1T L Kd x Δ n u A ω + (P.g2T L Δ n u A ω - P.cKT L Δ n u K) := by rw [h1]; ring
    rw [hsplit]
    have hA1 : |P.g1T L Kd x Δ n u A ω| ≤ Real.exp Bm * CF *
        (∑ b, P.BvT L Δ n u b * wP (P.γT γ b) ω + |δ P.iβ| * lamE K⁻¹ ω) := by
      refine (hg1b ω).trans ((P.sum_BwT_le L Δ n u γ hCF ω).trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := mul_le_mul_of_nonneg_left hl1 (abs_nonneg (δ P.iβ))
      linarith
    have hlog : |Real.log (1 + min ‖ω‖ A) - Real.log K| ≤ lamE K⁻¹ ω := by
      unfold lamE
      have e : Real.log (K⁻¹ * (1 + ‖ω‖)) = Real.log (1 + ‖ω‖) - Real.log K := by
        rw [Real.log_mul (inv_pos.2 hK0).ne' (by positivity), Real.log_inv]; ring
      rw [e]
      by_cases hω : ‖ω‖ ≤ A
      · rw [min_eq_left hω]; linarith
      · rw [min_eq_right (le_of_lt (not_le.1 hω))]
        have h0 : 0 ≤ Real.log (1 + A) - Real.log K := by linarith
        have h2 : Real.log (1 + A) ≤ Real.log (1 + ‖ω‖) :=
          Real.log_le_log (by linarith) (by linarith [le_of_lt (not_le.1 hω)])
        rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]; linarith
    have hA2 : |P.g2T L Δ n u A ω - P.cKT L Δ n u K| ≤ Real.exp Bm * 2 * (|δ P.iβ| * lamE K⁻¹ ω) := by
      have e : P.g2T L Δ n u A ω - P.cKT L Δ n u K =
          Real.exp (δ P.iτ - 2 * δ P.iβ * Real.log (1 + min ‖ω‖ A)) -
            Real.exp (δ P.iτ - 2 * δ P.iβ * Real.log K) := by simp only [g2T, cKT, δ]; ring
      rw [e]
      refine (abs_exp_sub_exp_le_of_le ((le_abs_self _).trans (hψ ω)) ((le_abs_self _).trans hψK)).trans ?_
      have e2 : δ P.iτ - 2 * δ P.iβ * Real.log (1 + min ‖ω‖ A) - (δ P.iτ - 2 * δ P.iβ * Real.log K) =
          -(2 * δ P.iβ) * (Real.log (1 + min ‖ω‖ A) - Real.log K) := by ring
      rw [e2, abs_mul, abs_neg, abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left hlog (abs_nonneg (δ P.iβ))
      have hE := Real.exp_pos Bm
      nlinarith
    have hT : 0 ≤ ∑ b, P.BvT L Δ n u b * wP (P.γT γ b) ω + |δ P.iβ| * lamE K⁻¹ ω := by positivity
    have hlam0 : 0 ≤ |δ P.iβ| * lamE K⁻¹ ω := by positivity
    calc _ ≤ |P.g1T L Kd x Δ n u A ω| + |P.g2T L Δ n u A ω - P.cKT L Δ n u K| := abs_add_le _ _
      _ ≤ Real.exp Bm * CF * (∑ b, P.BvT L Δ n u b * wP (P.γT γ b) ω + |δ P.iβ| * lamE K⁻¹ ω) +
          Real.exp Bm * 2 * (|δ P.iβ| * lamE K⁻¹ ω) := add_le_add hA1 hA2
      _ ≤ _ := by
          have hE := Real.exp_pos Bm
          simp only [Cm]
          nlinarith [mul_nonneg hE.le hS0, mul_nonneg hE.le hlam0]
  · -- the local Lipschitz bound
    obtain ⟨hkρ, hkK⟩ := hk
    have hk0 : 0 < ‖k‖ := by linarith
    obtain ⟨hn1, hn2⟩ := norm_comp_half hωk
    have hωA : ‖ω‖ ≤ A := by linarith
    have hkA : ‖k‖ ≤ A := by linarith
    have hrω : P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω =
        Real.exp (P.ℓ (P.cptN L Δ n u) P.η0 ω - P.ℓ P.ϑ0 P.η0 ω) - 1 := by
      simp only [rTr, ite_eq_left hωA, hrE]
    have hrk : P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A k =
        Real.exp (P.ℓ (P.cptN L Δ n u) P.η0 k - P.ℓ P.ϑ0 P.η0 k) - 1 := by
      simp only [rTr, ite_eq_left hkA, hrE]
    have e : P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω - P.cKT L Δ n u K -
        (P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A k - P.cKT L Δ n u K) =
        Real.exp (P.ℓ (P.cptN L Δ n u) P.η0 ω - P.ℓ P.ϑ0 P.η0 ω) -
          Real.exp (P.ℓ (P.cptN L Δ n u) P.η0 k - P.ℓ P.ϑ0 P.η0 k) := by rw [hrω, hrk]; ring
    rw [e]
    refine (abs_exp_sub_exp_le_of_le ((le_abs_self _).trans (hφ ω hωA)) ((le_abs_self _).trans (hφ k hkA))).trans ?_
    -- `φ = Φ − 2δ_βlog(1+|·|)`
    set Φ : E → ℝ := fun z => P.ℓ (P.cptN L Δ n u) P.η0 z - P.ℓ P.ϑ0 P.η0 z +
      2 * (P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ) * Real.log (1 + ‖z‖)
    have hδβe : P.cptN L Δ n u P.iβ - P.ϑ0 P.iβ = δ P.iβ := rfl
    have eφ : P.ℓ (P.cptN L Δ n u) P.η0 ω - P.ℓ P.ϑ0 P.η0 ω - (P.ℓ (P.cptN L Δ n u) P.η0 k - P.ℓ P.ϑ0 P.η0 k) =
        (Φ ω - Φ k) - 2 * δ P.iβ * Real.log ((1 + ‖ω‖) / (1 + ‖k‖)) := by
      simp only [Φ, hδβe]
      rw [Real.log_div (by positivity) (by positivity)]; ring
    rw [eφ]
    -- the mean value theorem for `Φ` on `B(k,|k|/2)`
    set T : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2 + 1)
    have hT2 : 2 ≤ T := by
      have h1' : (1 : ℝ) ≤ (d : ℝ) / 2 + 1 := by
        have : (0 : ℝ) ≤ d / 2 := by positivity
        linarith
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1'
      simpa [T] using this
    set oK : ℝ := |δ P.iβ| * (1 + ‖k‖)⁻¹ +
      ∑ j, (if j = P.iτ ∨ j = P.iβ then 0 else |P.cptN L Δ n u j - P.ϑ0 j|) * wP (γ j + 1) k
    have hbd : ∀ z ∈ Metric.closedBall k (‖k‖ / 2), ‖Lg (P.cptN L Δ n u) z‖ ≤ CG * T * oK := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hz0 : z ≠ 0 := by
        intro h0; rw [h0] at hz; simp at hz; linarith
      refine (hG.bound _ hθ z hz0).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCG
      simp only [oK, mul_add, hδβe]
      have hi := (inv_one_add_comp hz).2
      have h1' : |δ P.iβ| * (1 + ‖z‖)⁻¹ ≤ T * (|δ P.iβ| * (1 + ‖k‖)⁻¹) := by
        have := mul_le_mul_of_nonneg_left hi (abs_nonneg (δ P.iβ))
        have h0 : 0 ≤ |δ P.iβ| * (1 + ‖k‖)⁻¹ := by positivity
        nlinarith
      have h2' : ∑ j, (if j = P.iτ ∨ j = P.iβ then 0 else |P.cptN L Δ n u j - P.ϑ0 j|) * wP (γ j + 1) z ≤
          T * ∑ j, (if j = P.iτ ∨ j = P.iβ then 0 else |P.cptN L Δ n u j - P.ϑ0 j|) * wP (γ j + 1) k :=
        sum_mul_le_of_le _ _ _ (fun j => by split_ifs <;> positivity) fun j =>
          (rpow_neg_near hz (by linarith [(hγ j).1]) (by linarith [(hγ j).2])).1
      linarith
    have hderiv : ∀ z ∈ Metric.closedBall k (‖k‖ / 2),
        HasFDerivWithinAt Φ (Lg (P.cptN L Δ n u) z) (Metric.closedBall k (‖k‖ / 2)) z := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hz0 : z ≠ 0 := by
        intro h0; rw [h0] at hz; simp at hz; linarith
      exact (hG.deriv _ hθ z hz0).hasFDerivWithinAt
    have hkk : k ∈ Metric.closedBall k (‖k‖ / 2) := Metric.mem_closedBall_self (by positivity)
    have hωk' : ω ∈ Metric.closedBall k (‖k‖ / 2) := by rw [Metric.mem_closedBall, dist_eq_norm]; exact hωk
    have hmv := (convex_closedBall k (‖k‖ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbd hkk hωk'
    rw [Real.norm_eq_abs] at hmv
    -- the logarithm
    have hlr : |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| ≤ 2 * ‖ω - k‖ * (1 + ‖k‖)⁻¹ := by
      have hm : 0 < (1 + ‖k‖) / 2 := by positivity
      refine (abs_log_div_le hm (by linarith) (by linarith)).trans ?_
      have h1' : |(1 + ‖ω‖) - (1 + ‖k‖)| ≤ ‖ω - k‖ := by
        have := abs_norm_sub_norm_le ω k
        simpa using this
      rw [div_le_iff₀ hm]
      have : 2 * ‖ω - k‖ * (1 + ‖k‖)⁻¹ * ((1 + ‖k‖) / 2) = ‖ω - k‖ := by field_simp
      linarith
    -- assemble
    have hsum : ∑ j, (if j = P.iτ ∨ j = P.iβ then 0 else |P.cptN L Δ n u j - P.ϑ0 j|) * wP (γ j + 1) k =
        ∑ b, P.BvT L Δ n u b * wP (P.γT γ b + 1) k := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = P.iτ ∨ j = P.iβ
      · simp [BvT, hj]
      · simp only [BvT, ite_eq_right hj, γT, dlt]
    have hoK : oK = ∑ b, P.BvT L Δ n u b * wP (P.γT γ b + 1) k + |δ P.iβ| * (1 + ‖k‖)⁻¹ := by
      simp only [oK, hsum]; ring
    have hoK0 : 0 ≤ oK := by
      rw [hoK]; exact add_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg (hBv b) (wP_nonneg _ _))
        (by positivity)
    have hdist : ‖ω - k‖ = ‖ω - k‖ := rfl
    have hfin : |(Φ ω - Φ k) - 2 * δ P.iβ * Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| ≤
        ‖ω - k‖ * ((CG * T + 4) * oK) := by
      have h1' : |2 * δ P.iβ * Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| ≤ 4 * ‖ω - k‖ * (|δ P.iβ| * (1 + ‖k‖)⁻¹) := by
        rw [abs_mul, abs_mul, abs_two]
        have := mul_le_mul_of_nonneg_left hlr (abs_nonneg (δ P.iβ))
        nlinarith
      have h2' : |δ P.iβ| * (1 + ‖k‖)⁻¹ ≤ oK := by
        rw [hoK]; have := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) =>
          mul_nonneg (hBv b) (wP_nonneg (P.γT γ b + 1) k)
        linarith
      have h3' : 4 * ‖ω - k‖ * (|δ P.iβ| * (1 + ‖k‖)⁻¹) ≤ 4 * ‖ω - k‖ * oK :=
        mul_le_mul_of_nonneg_left h2' (by positivity)
      calc _ ≤ |Φ ω - Φ k| + |2 * δ P.iβ * Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| := abs_sub _ _
        _ ≤ CG * T * oK * ‖ω - k‖ + 4 * ‖ω - k‖ * oK := add_le_add hmv (h1'.trans h3')
        _ = _ := by ring
    calc Real.exp Bm * |(Φ ω - Φ k) - 2 * δ P.iβ * Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| ≤
        Real.exp Bm * (‖ω - k‖ * ((CG * T + 4) * oK)) := mul_le_mul_of_nonneg_left hfin (Real.exp_pos _).le
      _ = ‖ω - k‖ * (Co * (∑ b, P.BvT L Δ n u b * wP (P.γT γ b + 1) k + |δ P.iβ| * (1 + ‖k‖)⁻¹)) := by
          rw [← hoK]; simp only [Co, T]; ring

set_option maxHeartbeats 1000000 in
/-- **`QuRemEnv` from the band and identification bounds** (the envelope system is `envSys_rTr`; `c = c_K`,
`v_β = δ_β`, `v = B` with `B_b = |δ_b|`). -/
theorem quRemEnv_of_band (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (Δ : ℕ → Fin q → ℝ) {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} (γ : Fin q → ℝ)
    (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d)
    {R CF BH CG : ℝ} (hN : P.QuNearF Θc H (fun j => wP (γ j)) R CF BH)
    {Lg : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)} (hG : P.QuNearG Θc γ CG Lg)
    (b : ℕ → ℝ) {n : ℕ} {u : Fin q → ℝ}
    (hu : u ∈ P.calU L Δ Θc b n) {A Bb K ρ cB CB I : ℝ} (hbA : b n * Real.log (1 + A) ≤ Bb) (hK1 : 1 ≤ K)
    (hKA : 3 / 2 * K ≤ A) (hρ : 2 ≤ ρ)
    (hband : cB * ((P.cKT L Δ n u K ^ 2 + P.dlt L Δ n u P.iβ ^ 2) * K ^ d +
        ∑ b, P.BvT L Δ n u b ^ 2 * bSqP d (P.γT γ b) K) ≤
      (∫ ω in (closedAnnulus ρ K : Set E), P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω ^ 2) + CB)
    (hid : I ≤ ∫ ω in (closedAnnulus ρ K : Set E), P.rTr L Kd x Δ n u (P.cpT L Δ n u A) A ω ^ 2) :
    P.QuRemEnv L Kd x Δ n u A γ CF ((1 + CF) * R + BH + 2 * Bb)
      (4 * (Real.exp ((1 + CF) * R + BH + 2 * Bb) * (CF + 2)) +
          Real.exp ((1 + CF) * R + BH + 2 * Bb) * (CG * 2 ^ ((d : ℝ) / 2 + 1) + 4))
      (4 * (Real.exp ((1 + CF) * R + BH + 2 * Bb) * (CF + 2)) +
          Real.exp ((1 + CF) * R + BH + 2 * Bb) * (CG * 2 ^ ((d : ℝ) / 2 + 1) + 4))
      ((4 * (Real.exp ((1 + CF) * R + BH + 2 * Bb) * (CF + 2)) +
          Real.exp ((1 + CF) * R + BH + 2 * Bb) * (CG * 2 ^ ((d : ℝ) / 2 + 1) + 4)) /
        (Real.exp ((1 + CF) * R + BH + 2 * Bb) * (CF + 1)))
      ((2 : ℝ) ^ ((d : ℝ) / 2 + 1)) cB CB ρ K I := by
  classical
  set Bm := (1 + CF) * R + BH + 2 * Bb with hBm
  have hCF := hN.CF_nonneg
  have hCG := hG.nonneg
  have hK0 : 0 < K := by linarith
  set M := 4 * (Real.exp Bm * (CF + 2)) + Real.exp Bm * (CG * 2 ^ ((d : ℝ) / 2 + 1) + 4)
  have hE := Real.exp_pos Bm
  have hM : 0 ≤ M := by positivity
  have hBv := P.BvT_nonneg L Δ n u
  set δ := P.dlt L Δ n u
  have henv := P.envSys_rTr hd L Kd x Δ γ hγ hN hG b hu hbA hK1 hKA hρ
  have hwP : ∀ γ' : ℝ, Measurable (fun ω : E => wP γ' ω) := fun γ' => by
    unfold wP; exact (measurable_const.add measurable_norm).pow_const _
  have hΛm : Measurable (fun ω : E => lamE K⁻¹ ω) := by unfold lamE; fun_prop
  refine ⟨P.cKT L Δ n u K, δ P.iβ, P.BvT L Δ n u,
    fun ω => M * (∑ b, P.BvT L Δ n u b * wP (P.γT γ b) ω + |δ P.iβ| * lamE K⁻¹ ω),
    fun ω => M * (∑ b, P.BvT L Δ n u b * wP (P.γT γ b + 1) ω + |δ P.iβ| * (1 + ‖ω‖)⁻¹),
    Measurable.const_mul ((Finset.measurable_sum _ fun b _ => (hwP _).const_mul _).add (hΛm.const_mul _)) _,
    Measurable.const_mul ((Finset.measurable_sum _ fun b _ => (hwP _).const_mul _).add
      ((measurable_const.add measurable_norm).inv.const_mul _)) _,
    henv, fun k _ _ => ?_, fun ω _ => ?_, fun ω _ => ?_, hband, hid⟩
  · -- `m` dominates the weights of the decomposition
    have h1 := P.sum_BwT_le L Δ n u γ hCF k (Bm := Bm)
    have hl1 := one_le_lamE K⁻¹ k
    have hS0 : 0 ≤ ∑ b, P.BvT L Δ n u b * wP (P.γT γ b) k :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hBv b) (wP_nonneg _ _)
    have hX : ∑ c, P.BwT L Δ n u CF Bm c * (1 + ‖k‖) ^ (-P.γT γ c) + P.BT L Δ n u Bm ≤
        Real.exp Bm * (CF + 1) * (∑ b, P.BvT L Δ n u b * wP (P.γT γ b) k + |δ P.iβ| * lamE K⁻¹ k) := by
      simp only [BT]
      have hd0 : 0 ≤ |δ P.iβ| := abs_nonneg _
      have : |δ P.iβ| ≤ |δ P.iβ| * lamE K⁻¹ k := le_mul_of_one_le_right hd0 hl1
      nlinarith [mul_nonneg hE.le hS0, mul_nonneg hE.le hd0, mul_nonneg (mul_nonneg hE.le hCF) hd0,
        mul_nonneg (mul_nonneg hE.le hCF) hS0]
    have hpos : 0 < Real.exp Bm * (CF + 1) := by positivity
    calc M / (Real.exp Bm * (CF + 1)) * (∑ c, P.BwT L Δ n u CF Bm c * (1 + ‖k‖) ^ (-P.γT γ c) +
          P.BT L Δ n u Bm) ≤ M / (Real.exp Bm * (CF + 1)) * (Real.exp Bm * (CF + 1) *
            (∑ b, P.BvT L Δ n u b * wP (P.γT γ b) k + |δ P.iβ| * lamE K⁻¹ k)) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ = _ := by field_simp
  · -- the `m` upper bound
    have : ∀ b, |P.BvT L Δ n u b| = P.BvT L Δ n u b := fun b => abs_of_nonneg (hBv b)
    simp only [this]; apply le_of_eq; ring
  · -- the `o` upper bound
    have : ∀ b, |P.BvT L Δ n u b| = P.BvT L Δ n u b := fun b => abs_of_nonneg (hBv b)
    simp only [this, wP_add_one]
    have hl1 := one_le_lamE K⁻¹ ω
    have hi : 0 ≤ (1 + ‖ω‖)⁻¹ := by positivity
    have e : ∑ b, P.BvT L Δ n u b * (wP (P.γT γ b) ω * (1 + ‖ω‖)⁻¹) =
        (1 + ‖ω‖)⁻¹ * ∑ b, P.BvT L Δ n u b * wP (P.γT γ b) ω := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    have h2 : |δ P.iβ| * (1 + ‖ω‖)⁻¹ ≤ (1 + ‖ω‖)⁻¹ * (|δ P.iβ| * lamE K⁻¹ ω) := by
      have := mul_le_mul_of_nonneg_left hl1 (mul_nonneg (abs_nonneg (δ P.iβ)) hi)
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hM
    nlinarith

end NlBetaFamily

end MLEJets.NlBeta

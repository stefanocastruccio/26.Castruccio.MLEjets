import MLEJets.Bridge.NoisyRemlSPaper_52b

/-!
# the paper's linear local coordinate for the noise variance

The noisy covariance data (`noisyCov`) parametrise the noise variance as `σ_ε²(u) = σ₀²exp(Δₙ,ε uₑ/σ₀²)`. The paper
(supp/remlbvm.tex l.10: `u = Δₙ⁻¹(ϑ^ε - ϑ^ε₀)` with `σ_ε²` included) uses the linear coordinate
`vₑ = Δₙ,ε⁻¹(σ_ε² - σ₀²)`. Here:

* `noisyLinG Δ σ₀² n v`: the model coordinate of the paper's local parameter `v` (jet coordinates unchanged,
  `uₑ = σ₀²log(1 + Δₙ,ε vₑ/σ₀²)/Δₙ,ε`); `noisyLinH` its inverse;
* `noisyLinG_noise`: `σ_ε²(noisyLinG v) = σ₀² + Δₙ,ε vₑ` (so `Lₙ(noisyLinG v, η)` is the log-likelihood ratio at the
  paper's parameter `(ϑ₀ + Δₙv, σ₀² + Δₙ,ε vₑ, η)`), `jetRest_noisyLinG`;
* `noisyLinSet Θ S`: the paper's local parameter set `Δₙ⁻¹(Θ × S - (ϑ₀, σ₀²))`;
* the four properties used by `bvmLik_comp_of_parts`: `noisyLinG_zero`, `noisyLinG_close`, `noisyLinG_mem`,
  `noisyLinG_lower`; and `klM_lin_to_log` (the paper's `ass:identeps` in linear coordinates gives the KL lower bound
  in the model coordinates on `noisyLocSetS Θ S`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set

set_option linter.unusedSectionVars false

noncomputable section

namespace P1ScoreFamily

variable {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ)

/-- **The model coordinate of the paper's local parameter** `v` (noise coordinate `σ₀²log(1 + Δₙ,ε vₑ/σ₀²)/Δₙ,ε`). -/
def noisyLinG (n : ℕ) (v : Fin (q + 1) → ℝ) : Fin (q + 1) → ℝ :=
  Function.update v (Fin.last q)
    (σ0sq * Real.log (1 + Δ n (Fin.last q) * v (Fin.last q) / σ0sq) / Δ n (Fin.last q))

/-- The inverse of `noisyLinG` (noise coordinate `σ₀²(exp(Δₙ,ε uₑ/σ₀²) - 1)/Δₙ,ε`). -/
def noisyLinH (n : ℕ) (u : Fin (q + 1) → ℝ) : Fin (q + 1) → ℝ :=
  Function.update u (Fin.last q)
    (σ0sq * (Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) - 1) / Δ n (Fin.last q))

lemma noisyLinG_last (n : ℕ) (v : Fin (q + 1) → ℝ) : noisyLinG Δ σ0sq n v (Fin.last q) =
    σ0sq * Real.log (1 + Δ n (Fin.last q) * v (Fin.last q) / σ0sq) / Δ n (Fin.last q) := by
  simp [noisyLinG]

lemma noisyLinG_castSucc (n : ℕ) (v : Fin (q + 1) → ℝ) (j : Fin q) :
    noisyLinG Δ σ0sq n v (Fin.castSucc j) = v (Fin.castSucc j) := by
  simp [noisyLinG, Fin.castSucc_ne_last]

lemma noisyLinH_last (n : ℕ) (u : Fin (q + 1) → ℝ) : noisyLinH Δ σ0sq n u (Fin.last q) =
    σ0sq * (Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) - 1) / Δ n (Fin.last q) := by
  simp [noisyLinH]

lemma noisyLinH_castSucc (n : ℕ) (u : Fin (q + 1) → ℝ) (j : Fin q) :
    noisyLinH Δ σ0sq n u (Fin.castSucc j) = u (Fin.castSucc j) := by
  simp [noisyLinH, Fin.castSucc_ne_last]

lemma jetRest_noisyLinG (n : ℕ) (v : Fin (q + 1) → ℝ) : jetRest q (noisyLinG Δ σ0sq n v) = jetRest q v := by
  ext j; simp only [jetRest_apply, noisyLinG_castSucc]

lemma jetRest_noisyLinH (n : ℕ) (u : Fin (q + 1) → ℝ) : jetRest q (noisyLinH Δ σ0sq n u) = jetRest q u := by
  ext j; simp only [jetRest_apply, noisyLinH_castSucc]

lemma noisyLinG_zero (n : ℕ) : noisyLinG Δ σ0sq n 0 = 0 := by
  ext i
  by_cases h : i = Fin.last q
  · subst h; simp [noisyLinG]
  · simp [noisyLinG, h]

variable {σ0sq}

/-- **The noise variance at the model coordinate `noisyLinG v` is `σ₀² + Δₙ,ε vₑ`** (when positive). -/
lemma noisyLinG_noise (hσ : 0 < σ0sq) {n : ℕ} (hΔ : 0 < Δ n (Fin.last q)) {v : Fin (q + 1) → ℝ}
    (hv : 0 < σ0sq + Δ n (Fin.last q) * v (Fin.last q)) :
    σ0sq * Real.exp (Δ n (Fin.last q) * noisyLinG Δ σ0sq n v (Fin.last q) / σ0sq) =
      σ0sq + Δ n (Fin.last q) * v (Fin.last q) := by
  rw [noisyLinG_last]
  have hy : 0 < 1 + Δ n (Fin.last q) * v (Fin.last q) / σ0sq := by
    have : 1 + Δ n (Fin.last q) * v (Fin.last q) / σ0sq = (σ0sq + Δ n (Fin.last q) * v (Fin.last q)) / σ0sq := by
      field_simp
    rw [this]; positivity
  have e : Δ n (Fin.last q) * (σ0sq * Real.log (1 + Δ n (Fin.last q) * v (Fin.last q) / σ0sq) /
      Δ n (Fin.last q)) / σ0sq = Real.log (1 + Δ n (Fin.last q) * v (Fin.last q) / σ0sq) := by
    field_simp
  rw [e, Real.exp_log hy]
  field_simp

/-- `noisyLinG ∘ noisyLinH = id`. -/
lemma noisyLinG_noisyLinH (hσ : 0 < σ0sq) {n : ℕ} (hΔ : 0 < Δ n (Fin.last q)) (u : Fin (q + 1) → ℝ) :
    noisyLinG Δ σ0sq n (noisyLinH Δ σ0sq n u) = u := by
  ext i
  by_cases h : i = Fin.last q
  · subst h
    rw [noisyLinG_last, noisyLinH_last]
    have e : 1 + Δ n (Fin.last q) * (σ0sq * (Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) - 1) /
        Δ n (Fin.last q)) / σ0sq = Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) := by
      field_simp; ring
    rw [e, Real.log_exp]
    field_simp
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 h
    rw [noisyLinG_castSucc, noisyLinH_castSucc]

variable {r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d)

/-- **The paper's local parameter set** `Δₙ⁻¹(Θ × S - (ϑ₀, σ₀²))` (linear in `σ_ε²`). -/
def noisyLinSet (σ0sq : ℝ) (Θ : Set (Fin q → ℝ)) (S : Set ℝ) (n : ℕ) : Set (Fin (q + 1) → ℝ) :=
  {v | p3Loc P.θ0 (jetΔ Δ n) (jetRest q v) ∈ Θ ∧ σ0sq + Δ n (Fin.last q) * v (Fin.last q) ∈ S}

/-- **Balls lie in the paper's local parameter set** eventually (`Θ ∈ 𝓝ϑ₀`, `S ∈ 𝓝σ₀²`, `Δₙ → 0`): the priors of
`BvMPrior` on `noisyLinSet Θ S` exist (the Bernstein–von Mises statements are not vacuous). -/
lemma balls_noisyLinSet (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) {Θ : Set (Fin q → ℝ)}
    (hΘ : Θ ∈ 𝓝 P.θ0) {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) (T : ℝ) :
    ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyLinSet Δ σ0sq Θ S n := by
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 hS
  have hT1 : 0 < |T| + 1 := by positivity
  filter_upwards [P.balls_locSet (Δ := jetΔ Δ) (fun a => hΔ0 _) hΘ T,
    eventually_abs_le_of_tendsto (hΔ0 (Fin.last q)) (show 0 < ε / 2 / (|T| + 1) by positivity)]
    with n h1 h2 u hu
  have hu' : ‖u‖ ≤ T := mem_closedBall_zero_iff.1 hu
  refine ⟨h1 (mem_closedBall_zero_iff.2 ?_), ?_⟩
  · refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hu')).2 fun i => ?_
    rw [jetRest_apply]; exact (norm_le_pi_norm u _).trans hu'
  · have he : |u (Fin.last q)| ≤ |T| := by
      have := (norm_le_pi_norm u (Fin.last q)).trans hu'
      rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self T)
    have hb : |Δ n (Fin.last q) * u (Fin.last q)| ≤ ε / 2 := by
      rw [abs_mul]
      calc |Δ n (Fin.last q)| * |u (Fin.last q)| ≤ ε / 2 / (|T| + 1) * (|T| + 1) :=
            mul_le_mul h2 (by linarith) (abs_nonneg _) (by positivity)
        _ = ε / 2 := by field_simp
    refine hεS ?_
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
    linarith

/-- `noisyLinG` maps the paper's local parameter set into `noisyLocSetS` (the model's local image of `Θ × S`). -/
lemma noisyLinG_mem (hσ : 0 < σ0sq) {Θ : Set (Fin q → ℝ)} {S : Set ℝ} (hSpos : S ⊆ Ioi 0) {n : ℕ}
    (hΔ : 0 < Δ n (Fin.last q)) {v : Fin (q + 1) → ℝ} (hv : v ∈ P.noisyLinSet Δ σ0sq Θ S n) :
    noisyLinG Δ σ0sq n v ∈ P.noisyLocSetS Δ σ0sq Θ S n := by
  refine ⟨by rw [jetRest_noisyLinG]; exact hv.1, ?_⟩
  rw [noisyLinG_noise Δ hσ hΔ (hSpos hv.2)]
  exact hv.2

/-- `noisyLinH` maps `noisyLocSetS` into the paper's local parameter set. -/
lemma noisyLinH_mem (hσ : 0 < σ0sq) {Θ : Set (Fin q → ℝ)} {S : Set ℝ} {n : ℕ}
    (hΔ : 0 < Δ n (Fin.last q)) {u : Fin (q + 1) → ℝ} (hu : u ∈ P.noisyLocSetS Δ σ0sq Θ S n) :
    noisyLinH Δ σ0sq n u ∈ P.noisyLinSet Δ σ0sq Θ S n := by
  refine ⟨by rw [jetRest_noisyLinH]; exact hu.1, ?_⟩
  rw [noisyLinH_last]
  have e : σ0sq + Δ n (Fin.last q) * (σ0sq * (Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) - 1) /
      Δ n (Fin.last q)) = σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) := by
    field_simp; ring
  rw [e]; exact hu.2

/-- **`noisyLinG → id` uniformly on balls** (`Δₙ,ε → 0`). -/
lemma noisyLinG_close (hσ : 0 < σ0sq) (hΔ : ∀ n, 0 < Δ n (Fin.last q))
    (hΔ0 : Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0)) (T δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, ‖v‖ ≤ T → ‖noisyLinG Δ σ0sq n v - v‖ ≤ δ := by
  set T' := |T| + 1 with hT'
  have hT'pos : 0 < T' := by positivity
  have hb : 0 < min (σ0sq / (2 * T')) (δ * σ0sq / (2 * T' ^ 2)) := lt_min (by positivity) (by positivity)
  filter_upwards [eventually_abs_le_of_tendsto hΔ0 hb] with n hn v hv
  have hΔn := hΔ n
  set D := Δ n (Fin.last q)
  have hD1 : D ≤ σ0sq / (2 * T') := ((le_abs_self D).trans hn).trans (min_le_left _ _)
  have hD2 : D ≤ δ * σ0sq / (2 * T' ^ 2) := ((le_abs_self D).trans hn).trans (min_le_right _ _)
  refine (pi_norm_le_iff_of_nonneg hδ.le).2 fun i => ?_
  by_cases hi : i = Fin.last q
  · subst hi
    rw [Pi.sub_apply, noisyLinG_last, Real.norm_eq_abs]
    set w := v (Fin.last q)
    have hw : |w| ≤ T' := by
      have := (norm_le_pi_norm v (Fin.last q)).trans hv
      rw [Real.norm_eq_abs] at this; linarith [le_abs_self T]
    set y := D * w / σ0sq with hy
    have hyabs : |y| ≤ 1 / 2 := by
      rw [hy, abs_div, abs_mul, abs_of_pos hΔn, abs_of_pos hσ, div_le_iff₀ hσ]
      calc D * |w| ≤ σ0sq / (2 * T') * T' := mul_le_mul hD1 hw (abs_nonneg _) (by positivity)
        _ = 1 / 2 * σ0sq := by field_simp
    have hlog := Real.abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg]; linarith) 1
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero, div_one,
      sub_neg_eq_add, abs_neg] at hlog
    have hlog' : |Real.log (1 + y) - y| ≤ 2 * y ^ 2 := by
      have h1 : |y| ^ 2 / (1 - |y|) ≤ 2 * y ^ 2 := by
        rw [div_le_iff₀ (by linarith), sq_abs]; nlinarith [sq_nonneg y]
      calc |Real.log (1 + y) - y| = |-y + Real.log (1 + y)| := by ring_nf
        _ ≤ _ := hlog
        _ ≤ 2 * y ^ 2 := h1
    have e : σ0sq * Real.log (1 + D * w / σ0sq) / D - w = σ0sq / D * (Real.log (1 + y) - y) := by
      rw [hy]; field_simp
    rw [e, abs_mul, abs_of_pos (div_pos hσ hΔn)]
    calc σ0sq / D * |Real.log (1 + y) - y| ≤ σ0sq / D * (2 * y ^ 2) :=
          mul_le_mul_of_nonneg_left hlog' (div_pos hσ hΔn).le
      _ = 2 * D * w ^ 2 / σ0sq := by rw [hy]; field_simp
      _ ≤ 2 * (δ * σ0sq / (2 * T' ^ 2)) * T' ^ 2 / σ0sq := by
          have hw2 : w ^ 2 ≤ T' ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
          gcongr
      _ = δ := by field_simp
  · rw [Pi.sub_apply]
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    rw [noisyLinG_castSucc, sub_self, norm_zero]; exact hδ.le

/-- `|y - 1| ≤ m|log y|` for `0 < y ≤ m`, `1 ≤ m`. -/
lemma abs_sub_one_le_mul_abs_log {y m : ℝ} (hy : 0 < y) (hym : y ≤ m) (hm : 1 ≤ m) :
    |y - 1| ≤ m * |Real.log y| := by
  rcases le_or_gt 1 y with h | h
  · have h1 := Real.one_sub_inv_le_log_of_pos hy
    have hl : 0 ≤ Real.log y := Real.log_nonneg h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hl]
    have : y - 1 ≤ y * Real.log y := by
      have e : y * (1 - y⁻¹) = y - 1 := by field_simp
      rw [← e]; exact mul_le_mul_of_nonneg_left h1 hy.le
    nlinarith
  · have h1 := Real.log_le_sub_one_of_pos hy
    have hl : Real.log y < 0 := Real.log_neg hy h
    rw [abs_of_neg (by linarith), abs_of_neg hl]
    nlinarith

/-- `|t| ≤ m|exp t - 1|` when `exp t ≥ 1/m`, `1 ≤ m`. -/
lemma abs_le_mul_abs_exp_sub_one {t m : ℝ} (hm : 1 ≤ m) (ht : 1 / m ≤ Real.exp t) :
    |t| ≤ m * |Real.exp t - 1| := by
  rcases le_or_gt 0 t with h | h
  · have h1 := Real.add_one_le_exp t
    rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
    nlinarith
  · have h1 := Real.add_one_le_exp (-t)
    have he : Real.exp t < 1 := Real.exp_lt_one_iff.2 h
    rw [abs_of_neg h, abs_of_neg (by linarith)]
    have hprod : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have hm0 : 0 < m := by linarith
    have : 1 ≤ m * Real.exp t := by
      have := mul_le_mul_of_nonneg_left ht hm0.le
      rwa [mul_one_div_cancel hm0.ne'] at this
    -- `-t ≤ exp(-t) - 1 = (1 - exp t)/exp t ≤ m(1 - exp t)`
    have h2 : -t * Real.exp t ≤ 1 - Real.exp t := by nlinarith [Real.exp_pos t]
    nlinarith [Real.exp_pos t]

/-- **`‖noisyLinG v‖ ≥ a‖v‖` on the paper's local parameter set** (`S ⊆ [α, β]`, `a = 1/max 1 (β/σ₀²)`). -/
lemma noisyLinG_lower (hσ : 0 < σ0sq) {Θ : Set (Fin q → ℝ)} {S : Set ℝ} {α β : ℝ} (hα : 0 < α)
    (hS : S ⊆ Icc α β) {n : ℕ} (hΔ : 0 < Δ n (Fin.last q)) {v : Fin (q + 1) → ℝ}
    (hv : v ∈ P.noisyLinSet Δ σ0sq Θ S n) :
    1 / max 1 (β / σ0sq) * ‖v‖ ≤ ‖noisyLinG Δ σ0sq n v‖ := by
  set m := max 1 (β / σ0sq)
  have hm : 1 ≤ m := le_max_left _ _
  have hm0 : 0 < m := by linarith
  rw [one_div, inv_mul_le_iff₀ hm0]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  by_cases hi : i = Fin.last q
  · subst hi
    have hmem := hS hv.2
    set D := Δ n (Fin.last q)
    set w := v (Fin.last q)
    set y := 1 + D * w / σ0sq with hy
    have hyeq : y = (σ0sq + D * w) / σ0sq := by rw [hy]; field_simp
    have hy0 : 0 < y := by rw [hyeq]; exact div_pos (hα.trans_le hmem.1) hσ
    have hym : y ≤ m := by
      rw [hyeq]; exact (div_le_div_of_nonneg_right hmem.2 hσ.le).trans (le_max_right _ _)
    have key := abs_sub_one_le_mul_abs_log hy0 hym hm
    have hg := norm_le_pi_norm (noisyLinG Δ σ0sq n v) (Fin.last q)
    rw [noisyLinG_last, Real.norm_eq_abs] at hg
    rw [Real.norm_eq_abs]
    have e1 : |w| = σ0sq / D * |y - 1| := by
      rw [hy, add_sub_cancel_left, abs_div, abs_mul, abs_of_pos hσ, abs_of_pos hΔ]; field_simp
    have e2 : |σ0sq * Real.log y / D| = σ0sq / D * |Real.log y| := by
      rw [abs_div, abs_mul, abs_of_pos hσ, abs_of_pos hΔ]; ring
    rw [e2] at hg
    rw [e1]
    calc σ0sq / D * |y - 1| ≤ σ0sq / D * (m * |Real.log y|) :=
          mul_le_mul_of_nonneg_left key (div_pos hσ hΔ).le
      _ = m * (σ0sq / D * |Real.log y|) := by ring
      _ ≤ m * ‖noisyLinG Δ σ0sq n v‖ := mul_le_mul_of_nonneg_left hg hm0.le
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    have hg := norm_le_pi_norm (noisyLinG Δ σ0sq n v) (Fin.castSucc j)
    rw [noisyLinG_castSucc] at hg
    calc ‖v (Fin.castSucc j)‖ ≤ ‖noisyLinG Δ σ0sq n v‖ := hg
      _ ≤ m * ‖noisyLinG Δ σ0sq n v‖ := le_mul_of_one_le_left (norm_nonneg _) hm

/-- **`‖noisyLinH u‖ ≥ a'‖u‖` on `noisyLocSetS`** (`S ⊆ [α, β]`, `a' = 1/max 1 (σ₀²/α)`). -/
lemma noisyLinH_lower (hσ : 0 < σ0sq) {Θ : Set (Fin q → ℝ)} {S : Set ℝ} {α β : ℝ} (hα : 0 < α)
    (hS : S ⊆ Icc α β) {n : ℕ} (hΔ : 0 < Δ n (Fin.last q)) {u : Fin (q + 1) → ℝ}
    (hu : u ∈ P.noisyLocSetS Δ σ0sq Θ S n) :
    1 / max 1 (σ0sq / α) * ‖u‖ ≤ ‖noisyLinH Δ σ0sq n u‖ := by
  set m := max 1 (σ0sq / α)
  have hm : 1 ≤ m := le_max_left _ _
  have hm0 : 0 < m := by linarith
  rw [one_div, inv_mul_le_iff₀ hm0]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  by_cases hi : i = Fin.last q
  · subst hi
    have hmem := hS hu.2
    set D := Δ n (Fin.last q)
    set w := u (Fin.last q)
    set t := D * w / σ0sq with ht
    have hexp : 1 / m ≤ Real.exp t := by
      have h1 : α ≤ σ0sq * Real.exp t := hmem.1
      have h2 : α / σ0sq ≤ Real.exp t := by rw [div_le_iff₀ hσ]; linarith
      refine le_trans ?_ h2
      rw [div_le_div_iff₀ hm0 hσ, one_mul]
      have := le_max_right 1 (σ0sq / α)
      rw [div_le_iff₀ hα] at this
      linarith [mul_comm α m]
    have key := abs_le_mul_abs_exp_sub_one hm hexp
    have hh := norm_le_pi_norm (noisyLinH Δ σ0sq n u) (Fin.last q)
    rw [noisyLinH_last, Real.norm_eq_abs] at hh
    rw [Real.norm_eq_abs]
    have e1 : |w| = σ0sq / D * |t| := by
      rw [ht, abs_div, abs_mul, abs_of_pos hσ, abs_of_pos hΔ]; field_simp
    have e2 : |σ0sq * (Real.exp t - 1) / D| = σ0sq / D * |Real.exp t - 1| := by
      rw [abs_div, abs_mul, abs_of_pos hσ, abs_of_pos hΔ]; ring
    rw [e2] at hh
    rw [e1]
    calc σ0sq / D * |t| ≤ σ0sq / D * (m * |Real.exp t - 1|) :=
          mul_le_mul_of_nonneg_left key (div_pos hσ hΔ).le
      _ = m * (σ0sq / D * |Real.exp t - 1|) := by ring
      _ ≤ m * ‖noisyLinH Δ σ0sq n u‖ := mul_le_mul_of_nonneg_left hh hm0.le
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    have hh := norm_le_pi_norm (noisyLinH Δ σ0sq n u) (Fin.castSucc j)
    rw [noisyLinH_castSucc] at hh
    calc ‖u (Fin.castSucc j)‖ ≤ ‖noisyLinH Δ σ0sq n u‖ := hh
      _ ≤ m * ‖noisyLinH Δ σ0sq n u‖ := le_mul_of_one_le_left (norm_nonneg _) hm

/-- **`ass:identeps` in the paper's coordinates gives it in the model coordinates**: a lower bound
`c‖v‖² - C ≤ Fₙ(noisyLinG v)` on the paper's local parameter set gives `c'‖u‖² - C ≤ Fₙ(u)` on `noisyLocSetS`
(`Fₙ` any function, e.g. the KL divergence `klM n · η`). -/
lemma lower_lin_to_log (hσ : 0 < σ0sq) {Θ : Set (Fin q → ℝ)} {S : Set ℝ} {α β : ℝ} (hα : 0 < α)
    (hS : S ⊆ Icc α β) (hΔ : ∀ n, 0 < Δ n (Fin.last q)) (F : ℕ → (Fin (q + 1) → ℝ) → ℝ)
    (h : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ P.noisyLinSet Δ σ0sq Θ S n,
      c * ‖v‖ ^ 2 - C₀ ≤ F n (noisyLinG Δ σ0sq n v)) :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS Δ σ0sq Θ S n, c * ‖u‖ ^ 2 - C₀ ≤ F n u := by
  obtain ⟨c, C₀, hc, hev⟩ := h
  set a := 1 / max 1 (σ0sq / α)
  have ha : 0 < a := by positivity
  refine ⟨c * a ^ 2, C₀, by positivity, hev.mono fun n hn u hu => ?_⟩
  have h1 := hn _ (P.noisyLinH_mem Δ hσ (hΔ n) hu)
  rw [noisyLinG_noisyLinH Δ hσ (hΔ n)] at h1
  have h2 := P.noisyLinH_lower Δ hσ hα hS (hΔ n) hu
  have h3 : (a * ‖u‖) ^ 2 ≤ ‖noisyLinH Δ σ0sq n u‖ ^ 2 := by
    have : 0 ≤ a * ‖u‖ := by positivity
    nlinarith
  nlinarith

end P1ScoreFamily

end

end MLEJets.Bridge

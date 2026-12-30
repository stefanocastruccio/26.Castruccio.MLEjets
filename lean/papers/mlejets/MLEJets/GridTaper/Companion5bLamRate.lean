import MLEJets.GridTaper.Companion5bDBetaRate
import MLEJets.GridTaper.Companion5bDiagO
import MLEJets.GridTaper.Companion5bFoldLog
/-!
# Companion Theorem 5(b), P4: Lemma `gridlambda` in `o(1)` form under `RegC2`, and conclusion (2) of `Thm5b'`

(companion paper: `supplement_aos_flat.tex`, proof of Lemma `gridlambda`:
`λ^h(k) = -μ_0{2 log|k| - L_c(hk)} + r^h_k`, `r^h_k → 0` for `|k| → ∞` uniformly in `h`, and
`|r^h_k| ≤ C(1 + log(1/h))`.)

* `fold_tail_bound`: a symbol with `|g| ≤ C(1+|ω|)^{-t}` on `|ω| ≥ 1` has `|g_h(y)| ≤ C K (1+|y|)^{-t}` on the cell,
  `|y| ≥ 1` (the aliases of `y` stay in `|ω| ≥ 1`).
* `rpow_mul_one_add_log_le`: `|ω|^{-a}(1+log|ω|) ≤ (1+1/ε)2^{a-ε}(1+|ω|)^{-(a-ε)}` for `|ω| ≥ 1`.
-/

open MeasureTheory Filter GaussianLean Metric Set
open scoped Real Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace Microergodic.C5b

open GridModelPaper CompanionLoc

variable {d J : ℕ}

/-- `|ω|^{-a}(1+log|ω|) ≤ (1+1/ε)2^{a-ε}(1+|ω|)^{-(a-ε)}` for `|ω| ≥ 1`, `0 < ε ≤ a`. -/
lemma rpow_mul_one_add_log_le {x a ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (hεa : ε ≤ a) :
    x ^ (-a) * (1 + Real.log x) ≤ (1 + 1 / ε) * 2 ^ (a - ε) * (1 + x) ^ (-(a - ε)) := by
  have hx0 : 0 < x := by linarith
  have h1 := one_add_log_le_rpow hx hε
  have h2 : x ^ (-a) * x ^ ε = x ^ (-(a - ε)) := by rw [← Real.rpow_add hx0]; ring_nf
  have h3 := GridModelPaper.rpow_le_two_rpow_bracket hx (by linarith : 0 ≤ a - ε)
  calc x ^ (-a) * (1 + Real.log x) ≤ x ^ (-a) * ((1 + 1 / ε) * x ^ ε) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 + 1 / ε) * (x ^ (-a) * x ^ ε) := by ring
    _ ≤ (1 + 1 / ε) * (2 ^ (a - ε) * (1 + x) ^ (-(a - ε))) := by
        rw [h2]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- **Folding a symbol known only on `|ω| ≥ 1`**: if `g` is even and `|g| ≤ C(1+|ω|)^{-t}` on `|ω| ≥ 1`, `t > d`,
then on the cell `1 ≤ |y| ≤ π/h` the fold is summable and `|g_h(y)| ≤ C K_t (1+|y|)^{-t}`. -/
lemma fold_tail_bound {g : Freq d → ℝ} (hge : ∀ ω, g (-ω) = g ω) {t C : ℝ} (ht : (d : ℝ) < t) (hC : 0 ≤ C)
    (hg : ∀ ω : Freq d, 1 ≤ ‖ω‖ → |g ω| ≤ C * (1 + ‖ω‖) ^ (-t)) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    {y : Fin d → ℝ} (hy : ‖y‖ ≤ π / h) (hy1 : 1 ≤ ‖y‖) :
    Summable (fun q : Fin d → ℤ => gE g (y + (2 * π / h) • intVec q)) ∧
      |foldSum h (gE g) y| ≤ C * foldOneConst 1 t d * (1 + ‖y‖) ^ (-t) := by
  set W : (Fin d → ℝ) → ℝ := fun η => (1 + ‖η‖) ^ (-t)
  have SW := summable_fold_of_le (C := 1) hh ht (g := W) (fun η => by positivity) (fun η => by simp [W]) y
  have hterm : ∀ q : Fin d → ℤ, ‖gE g (y + (2 * π / h) • intVec q)‖ ≤ C * W (y + (2 * π / h) • intVec q) := by
    intro q
    set x := y + (2 * π / h) • intVec q
    have hx : ‖y‖ ≤ ‖x‖ := norm_le_norm_alias hh hy q
    have hx' : ‖x‖ ≤ ‖(WithLp.toLp 2 x : Freq d)‖ := GaussianLean.Poisson.norm_le_norm_toLp (ι := Fin d) x
    rw [gE_of_even hge, Real.norm_eq_abs]
    refine (hg _ (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith [lt_of_le_of_lt (Nat.cast_nonneg d) ht])
  have hS : Summable (fun q : Fin d → ℤ => gE g (y + (2 * π / h) • intVec q)) :=
    Summable.of_norm_bounded (SW.mul_left C) hterm
  refine ⟨hS, ?_⟩
  have hK := (fold_one (f := W) (c := 1) (C := 1) one_pos (fun η => by simp [W])
    (fun η => le_of_eq (by simp [W])) ht hh hh1 y).2
  rw [mEnv_eq_wEnv hh hy] at hK
  simp only [wEnv] at hK
  calc |foldSum h (gE g) y| = ‖∑' q, gE g (y + (2 * π / h) • intVec q)‖ := by rw [Real.norm_eq_abs]; rfl
    _ ≤ ∑' q, C * W (y + (2 * π / h) • intVec q) := tsum_of_norm_bounded (SW.mul_left C).hasSum hterm
    _ = C * foldSum h W y := by rw [tsum_mul_left]; rfl
    _ ≤ C * (foldOneConst 1 t d * (1 + ‖y‖) ^ (-t)) := mul_le_mul_of_nonneg_left hK hC
    _ = _ := by ring

/-- Ratio perturbation: `|X/B - G/F| ≤ 2e₁/(κf₀) + 2ge₂/(κf₀²)` for `F ≥ f₀ > 0`, `|B - κF| ≤ e₂ ≤ κf₀/2`,
`|X - κG| ≤ e₁`, `|G| ≤ g`, `κ > 0`. -/
lemma ratio_err {X B G F κ f₀ e₁ e₂ g : ℝ} (hκ : 0 < κ) (hf₀ : 0 < f₀) (hF : f₀ ≤ F)
    (hB : |B - κ * F| ≤ e₂) (he₂ : e₂ ≤ κ * f₀ / 2) (hX : |X - κ * G| ≤ e₁) (hG : |G| ≤ g) :
    |X / B - G / F| ≤ 2 * e₁ / (κ * f₀) + 2 * g * e₂ / (κ * f₀ ^ 2) := by
  have hFp : 0 < F := lt_of_lt_of_le hf₀ hF
  have hB1 : κ * F / 2 ≤ B := by have := (abs_le.1 hB).1; nlinarith
  have hB2 : κ * f₀ / 2 ≤ B := by nlinarith
  have hBp : 0 < B := lt_of_lt_of_le (by positivity) hB2
  have e : X / B - G / F = (X - κ * G) / B + G * (κ * F - B) / (B * F) := by field_simp; ring
  rw [e]
  have t1 : |(X - κ * G) / B| ≤ 2 * e₁ / (κ * f₀) := by
    rw [abs_div, abs_of_pos hBp, div_le_div_iff₀ hBp (by positivity)]
    have he₁ : 0 ≤ e₁ := (abs_nonneg _).trans hX
    calc |X - κ * G| * (κ * f₀) ≤ e₁ * (κ * f₀) := mul_le_mul_of_nonneg_right hX (by positivity)
      _ ≤ e₁ * (2 * B) := mul_le_mul_of_nonneg_left (by linarith) he₁
      _ = 2 * e₁ * B := by ring
  have t2 : |G * (κ * F - B) / (B * F)| ≤ 2 * g * e₂ / (κ * f₀ ^ 2) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hBp hFp), div_le_div_iff₀ (mul_pos hBp hFp) (by positivity)]
    have h1 : |κ * F - B| ≤ e₂ := by rw [abs_sub_comm]; exact hB
    have hg : 0 ≤ g := (abs_nonneg _).trans hG
    have he : 0 ≤ e₂ := (abs_nonneg _).trans hB
    have h2 : |G| * |κ * F - B| ≤ g * e₂ := mul_le_mul hG h1 (abs_nonneg _) hg
    have h3 : κ * f₀ ^ 2 ≤ 2 * (B * F) := by nlinarith
    calc |G| * |κ * F - B| * (κ * f₀ ^ 2) ≤ g * e₂ * (2 * (B * F)) :=
          mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = 2 * g * e₂ * (B * F) := by ring
  exact (abs_add_le _ _).trans (add_le_add t1 t2)

/-- `r^{-a} ≤ r^{-κ}` for `r ≥ 1`, `κ ≤ a`. -/
lemma rpow_neg_le_of_le {r a κ : ℝ} (hr : 1 ≤ r) (h : κ ≤ a) : r ^ (-a) ≤ r ^ (-κ) :=
  Real.rpow_le_rpow_of_exponent_le hr (by linarith)

variable {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- The value bound of `AssD.deriv_symbol` (`a = 0`, `r = 1`) at the truth:
`|∂_β b_j(ω)| ≤ C|ω|^{-2β-γ_j}(1+log|ω|)` for `|ω| ≥ 1`. -/
lemma AssD.dbeta_value (A : AssD bβ eβ ℓ lo hi β γ γR) :
    ∃ C, 0 ≤ C ∧ ∀ j, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      |dbeta bβ β j ω| ≤ C * ‖ω‖ ^ (-(2 * β + γ j)) * (1 + Real.log ‖ω‖) := by
  obtain ⟨C₁, hC₁⟩ := A.deriv_symbol {β} (singleton_sub A.mem) isCompact_singleton
  refine ⟨|C₁|, abs_nonneg _, fun j ω hω => ?_⟩
  have h1 := hC₁ β rfl 1 (by norm_num) 0 (by norm_num) j ω hω
  have e1 : dbeta bβ β j ω = iteratedDeriv 1 (fun β'' => bβ β'' j ω) β := by
    rw [iteratedDeriv_one]; rfl
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, ← e1] at h1
  simp only [CharP.cast_eq_zero, sub_zero, pow_one] at h1
  have h0 : 0 ≤ 1 + Real.log ‖ω‖ := by have := Real.log_nonneg hω; linarith
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
    (Real.rpow_nonneg (by linarith) _)) h0)

/-- The remainder `e_{0,1} = ∂_β b_0 - φ b_0` of the log expansion. -/
def eRem (bβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (β : ℝ) (ω : Freq d) : ℝ :=
  dbeta bβ β 0 ω - logWeight (ℓ β 0) ω * bβ β 0 ω

lemma logWeight_neg {ℓ0 : Freq d → ℝ} (hℓe : ∀ y, ℓ0 (-y) = ℓ0 y) (ω : Freq d) :
    logWeight ℓ0 (-ω) = logWeight ℓ0 ω := by
  unfold logWeight; rw [norm_neg, smul_neg, hℓe]

/-- `|e_{0,1}(ω)| ≤ K(1+|ω|)^{-2β-1}` for `|ω| ≥ 1`, and `e_{0,1}` is even. -/
lemma GM.eRem_bound (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) :
    (∀ ω, eRem bβ ℓ β (-ω) = eRem bβ ℓ β ω) ∧
    ∃ K, 0 ≤ K ∧ ∀ ω : Freq d, 1 ≤ ‖ω‖ → |eRem bβ ℓ β ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β + 1)) := by
  refine ⟨fun ω => ?_, ?_⟩
  · unfold eRem
    rw [(GM.dbeta_meas_even A 0).2, logWeight_neg (A.ell_even β 0), (A.assC β A.mem).even 0]
  obtain ⟨C, hC⟩ := A.log_expansion {β} (singleton_sub A.mem) isCompact_singleton
  have hβ0 := Mo.beta_nonneg
  refine ⟨|C| * ((1 + 1 / 1) * 2 ^ (2 * β + 2 - 1)), by positivity, fun ω hω => ?_⟩
  have h1 := hC β rfl 0 (by norm_num) 0 ω hω
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  simp only [CharP.cast_eq_zero, sub_zero, Mo.gamma_zero, add_zero] at h1
  have e : eRem bβ ℓ β ω = deriv (fun β'' => bβ β'' 0 ω) β -
      (-2 * Real.log ‖ω‖ + dirExt (ℓ β 0) ω) * bβ β 0 ω := rfl
  rw [e]
  have h2 := rpow_mul_one_add_log_le hω one_pos (by linarith : (1 : ℝ) ≤ 2 * β + 2)
  have e2 : -(2 * β) - 2 = -(2 * β + 2) := by ring
  rw [e2] at h1
  have e3 : -(2 * β + 2 - 1) = -(2 * β + 1) := by ring
  rw [e3] at h2
  calc _ ≤ C * ‖ω‖ ^ (-(2 * β + 2)) * (1 + Real.log ‖ω‖) := h1
    _ ≤ |C| * (‖ω‖ ^ (-(2 * β + 2)) * (1 + Real.log ‖ω‖)) := by
        rw [← mul_assoc]
        have h0 : 0 ≤ 1 + Real.log ‖ω‖ := by have := Real.log_nonneg hω; linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.rpow_nonneg (by linarith) _)) h0
    _ ≤ |C| * ((1 + 1 / 1) * 2 ^ (2 * β + 2 - 1) * (1 + ‖ω‖) ^ (-(2 * β + 1))) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = _ := by ring

/-- For `j ≥ 1`: `|∂_β b_j(ω)| ≤ K(1+|ω|)^{-2β-γ_1/2}` for `|ω| ≥ 1`. -/
lemma GM.dbeta_hi_bound (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) :
    ∃ K, 0 ≤ K ∧ ∀ j : Fin (J + 1), 0 < j → ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      |dbeta bβ β j ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β + gam1 γ γR / 2)) := by
  obtain ⟨C, hC0, hC⟩ := AssD.dbeta_value A
  have hg := gam1_pos Mo
  have hβ0 := Mo.beta_nonneg
  set g1 := gam1 γ γR
  -- a uniform constant: `ε_j = γ_j - γ_1/2 ≥ γ_1/2`
  set Kc : Fin (J + 1) → ℝ := fun j => C * ((1 + 1 / (γ j - g1 / 2)) * 2 ^ (2 * β + g1 / 2))
  refine ⟨∑ j, |Kc j|, Finset.sum_nonneg fun j _ => abs_nonneg _, fun j hj ω hω => ?_⟩
  have hγj : g1 ≤ γ j := by have := GM.gam1_le_gamma Mo j hj; rw [Mo.gamma_zero, zero_add] at this; exact this
  have hε : 0 < γ j - g1 / 2 := by linarith
  have h2 := rpow_mul_one_add_log_le hω hε (by linarith : γ j - g1 / 2 ≤ 2 * β + γ j)
  have e1 : 2 * β + γ j - (γ j - g1 / 2) = 2 * β + g1 / 2 := by ring
  rw [e1] at h2
  calc |dbeta bβ β j ω| ≤ C * (‖ω‖ ^ (-(2 * β + γ j)) * (1 + Real.log ‖ω‖)) := by
        rw [← mul_assoc]; exact hC j ω hω
    _ ≤ C * ((1 + 1 / (γ j - g1 / 2)) * 2 ^ (2 * β + g1 / 2) * (1 + ‖ω‖) ^ (-(2 * β + g1 / 2))) :=
        mul_le_mul_of_nonneg_left h2 hC0
    _ = Kc j * (1 + ‖ω‖) ^ (-(2 * β + g1 / 2)) := by simp only [Kc]; ring
    _ ≤ (∑ j, |Kc j|) * (1 + ‖ω‖) ^ (-(2 * β + g1 / 2)) := by
        refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (by positivity)
        exact Finset.single_le_sum (f := fun j => |Kc j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)

/-- On the cell, `(1+|y|)^{-t} ≤ (1+d)^t|k|^{-t}`, `y = k` in sup-norm coordinates. -/
lemma cell_bracket_le {t : ℝ} (ht : 0 ≤ t) {kk : Freq d} (hk : 0 < ‖kk‖) :
    (1 + ‖WithLp.ofLp kk‖) ^ (-t) ≤ (1 + d) ^ t * ‖kk‖ ^ (-t) :=
  (wE_le t ht kk).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hk (by linarith) (by linarith)) (by positivity))

/-- Lower bound for the folded leading basis function on the cell: `(b_0)_h(y) ≥ c(1+|y|)^{-2β}`. -/
lemma GM.fold_b0_lower (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) :
    ∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ y : Fin d → ℝ, ‖y‖ ≤ π / h →
      c * (1 + ‖y‖) ^ (-(2 * β)) ≤ foldSum h (gE (bβ β 0)) y := by
  obtain ⟨c₁, c₂, hc₁, hb0⟩ := Mo.basis.b0_asymp
  have hβ0 := Mo.beta_nonneg
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hc₂ : 0 ≤ c₂ := by have := (hb0 0).1.trans (hb0 0).2; simp at this; linarith
  have hG : ∀ y, gE (bβ β 0) y = bβ β 0 (WithLp.toLp 2 y) := gE_of_even (Mo.basis.even 0)
  set c' := c₁ * (1 + (d : ℝ)) ^ (-(2 * β))
  have hc' : 0 < c' := by positivity
  have hlo : ∀ y, c' * (1 + ‖y‖) ^ (-(2 * β)) ≤ gE (bβ β 0) y := by
    intro y
    rw [hG]
    refine le_trans ?_ (hb0 _).1
    have h1 : 1 + ‖(WithLp.toLp 2 y : Freq d)‖ ≤ (1 + d) * (1 + ‖y‖) := by
      have := norm_toLp_le y; nlinarith [norm_nonneg y]
    have h2 : ((1 + d) * (1 + ‖y‖)) ^ (-(2 * β)) ≤ (1 + ‖(WithLp.toLp 2 y : Freq d)‖) ^ (-(2 * β)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    rw [Real.mul_rpow (by positivity) (by positivity)] at h2
    simp only [c']
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hc₁.le
  have hhi : ∀ y, gE (bβ β 0) y ≤ c₂ * (1 + ‖y‖) ^ (-(2 * β)) := by
    intro y
    rw [hG]
    refine (hb0 _).2.trans (mul_le_mul_of_nonneg_left ?_ hc₂)
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [GaussianLean.Poisson.norm_le_norm_toLp (ι := Fin d) y]) (by linarith)
  refine ⟨c', hc', fun h hh hh1 y hy => ?_⟩
  have := (fold_one hc' hlo hhi Mo.two_beta hh hh1 y).1
  rwa [mEnv_eq_wEnv hh hy] at this

/-- `∂_β b_0` folds as `(φ b_0)_h + (e_{0,1})_h` on the cell. -/
lemma GM.fold_dbeta0_split (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {y : Fin d → ℝ}
    (hy : ‖y‖ ≤ π / h) (hy1 : 1 ≤ ‖y‖) :
    foldSum h (gE (dbeta bβ β 0)) y =
      foldSum h (gE fun ω => logWeight (ℓ β 0) ω * bβ β 0 ω) y + foldSum h (gE (eRem bβ ℓ β)) y := by
  obtain ⟨Kd, hKd0, hKd⟩ := GM.dbeta_bound Mo A 0
  obtain ⟨hev, Ke, hKe0, hKe⟩ := GM.eRem_bound Mo A
  have hde := (GM.dbeta_meas_even A 0 (bβ := bβ) (β := β)).2
  have S1 := (fold_tail_bound hde (d_lt_sub_epsL Mo) hKd0 (fun ω _ => hKd ω) hh hh1 hy hy1).1
  have S2 := (fold_tail_bound hev (by linarith [Mo.two_beta] : (d : ℝ) < 2 * β + 1) hKe0 hKe hh hh1 hy hy1).1
  have hφe : ∀ ω, (fun ω => logWeight (ℓ β 0) ω * bβ β 0 ω) (-ω) = (fun ω => logWeight (ℓ β 0) ω * bβ β 0 ω) ω :=
    fun ω => by simp only [logWeight_neg (A.ell_even β 0), (A.assC β A.mem).even 0]
  have hpt : ∀ x, gE (fun ω => logWeight (ℓ β 0) ω * bβ β 0 ω) x = gE (dbeta bβ β 0) x - gE (eRem bβ ℓ β) x := by
    intro x
    rw [gE_of_even hφe, gE_of_even hde, gE_of_even hev]
    simp only [eRem]; ring
  unfold foldSum
  rw [tsum_congr fun q => hpt _, S1.tsum_sub S2]
  ring

set_option maxHeartbeats 4000000 in
/-- **Lemma `gridlambda` with rate for large `|k|`** (under `RegC2`):
`|r^h_k| ≤ C|k|^{-κ}(1+log|k|)` for `h_N ≤ h₁`, `k ∈ 𝒦_N`, `|k| ≥ ρ₁`, some `κ > 0`. -/
theorem GM.lamErr_rate (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) (R : RegC2 bβ eβ f lo hi) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C ρ₁ h₁ : ℝ, 0 < h₁ ∧ ∀ N, D.h N ≤ h₁ → ∀ k ∈ D.K N, ρ₁ ≤ ‖freqPt D.L k‖ →
      |lamErr D bβ eβ ℓ μ β N k| ≤ C * ‖freqPt D.L k‖ ^ (-κ) * (1 + Real.log ‖freqPt D.L k‖) := by
  have hβm := A.mem
  have hβ0 := Mo.beta_nonneg
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hε := epsL_pos Mo
  set ε := epsL d β
  have hε2 : ε ≤ 1 / 2 := min_le_right _ _
  set s' := 2 * β - ε
  have hs' : (d : ℝ) < s' := d_lt_sub_epsL Mo
  have hs'0 : 0 ≤ s' := by linarith
  have hg1 := gam1_pos Mo
  set g1 := gam1 γ γR
  -- inputs
  have hdb := fun j => GM.dBh_rate Mo A R j
  choose Cd hCd using hdb
  have hdbd := fun j => GM.dbeta_bound Mo A j
  choose Kd hKd0 hKd using hdbd
  obtain ⟨CB, hCB⟩ := gridB_b_rate Mo R hβm 0
  obtain ⟨δ, hδ, CR, ρ₀, h2, hh2, HR⟩ := GridModelPaper.foldRatio_approx Mo (ℓ0 := ℓ β 0) (A.ell_even β 0)
    (A.ell_continuousOn 0)
  have HR' : ∀ N, D.h N ≤ h2 → ∀ k ∈ D.K N, ρ₀ ≤ ‖freqPt D.L k‖ →
      |foldE (D.h N) (gE fun ω => logWeight (ℓ β 0) ω * bβ β 0 ω) (freqPt D.L k) /
          foldE (D.h N) (gE (bβ β 0)) (freqPt D.L k) -
        (-2 * Real.log ‖freqPt D.L k‖ + Lc (eβ β 0) (ℓ β 0) β (D.h N • freqPt D.L k))| ≤
        CR * ‖freqPt D.L k‖ ^ (-δ) * (1 + Real.log ‖freqPt D.L k‖) := HR
  obtain ⟨hev, Ke, hKe0, hKe⟩ := GM.eRem_bound Mo A
  obtain ⟨Kh, hKh0, hKh⟩ := GM.dbeta_hi_bound Mo A
  obtain ⟨c', hc', hF0⟩ := GM.fold_b0_lower Mo
  have hI2 : 0 < ∫ x, D.χ x ^ 2 := by
    have hN0 := TaperGrid.integral_norm_sq_chiHat_pos Mo.isTaper (GridModelPaper.chi_ne Mo)
    rw [TaperGrid.integral_norm_sq_chiHat Mo.isTaper] at hN0
    exact pos_of_mul_pos_right hN0 (by positivity)
  set cχ := (2 * π) ^ d * (∫ x, D.χ x ^ 2) with hcχ
  have hcχ0 : 0 < cχ := by positivity
  set c'' := c' * 2 ^ (-(2 * β))
  have hc'' : 0 < c'' := by positivity
  -- constants
  set Kfs := foldOneConst 1 s' d
  set Kf1 := foldOneConst 1 (2 * β + 1) d
  set Kfh := foldOneConst 1 (2 * β + g1 / 2) d
  have hKfs : 0 ≤ Kfs := foldOneConst_nonneg zero_le_one
  have hKf1 : 0 ≤ Kf1 := foldOneConst_nonneg zero_le_one
  have hKfh : 0 ≤ Kfh := foldOneConst_nonneg zero_le_one
  set gc : Fin (J + 1) → ℝ := fun j => Kd j * Kfs * (1 + d) ^ s'
  set Tc : Fin (J + 1) → ℝ := fun j => 2 * |Cd j| / (cχ * c'') + 2 * gc j * |CB| / (cχ * c'' ^ 2)
  have hTc : ∀ j, 0 ≤ Tc j := fun j => by have := hKd0 j; positivity
  set Ce := Ke * Kf1 * (1 + d) ^ (2 * β + 1) / c''
  set Ch := Kh * Kfh * (1 + d) ^ (2 * β + g1 / 2) / c''
  set κ := min (min (1 - ε) δ) (min 1 (g1 / 2))
  have hκ : 0 < κ := lt_min (lt_min (by linarith) hδ) (lt_min one_pos (by positivity))
  refine ⟨κ, hκ, (∑ j, |μ j| * Tc j) + |μ 0| * |CR| + |μ 0| * Ce + ∑ i : Fin J, |μ i.succ| * Ch,
    max (max ((1 + d) * 4) ρ₀) (max (1 + d) (2 * |CB| / (cχ * c'') + 1)), min 1 h2,
    lt_min one_pos hh2, fun N hN k hk hkρ => ?_⟩
  have hh := Mo.design.h_pos N
  have hh1 : D.h N ≤ 1 := hN.trans (min_le_left _ _)
  set kk := freqPt D.L k
  set r := ‖kk‖
  set y := WithLp.ofLp kk
  have hr4 : (1 + d) * 4 ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hkρ)
  have hrρ₀ : ρ₀ ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hkρ)
  have hrd : 1 + d ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hkρ)
  have hrB : 2 * |CB| / (cχ * c'') + 1 ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hkρ)
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hc1 : D.c < 1 := Mo.design.c_lt_one
  have hc0 : 0 < D.c := Mo.design.c_pos
  have hkle : r ≤ D.c * π / D.h N := Mo.norm_freq_le hk
  have hyk : ‖y‖ ≤ π / D.h N := by
    have h1 : ‖y‖ ≤ r := by simpa using MLEJets.PcLower.norm_ofLp_le kk
    have h3 : D.c * π / D.h N ≤ π / D.h N :=
      div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hh.le
    linarith
  have hyr : ‖y‖ ≤ r := by simpa using MLEJets.PcLower.norm_ofLp_le kk
  have hry : r ≤ (1 + d) * ‖y‖ := by have := norm_toLp_le y; simpa [y] using this
  have hy1 : 1 ≤ ‖y‖ := by
    by_contra hn; push Not at hn
    have : (1 + d) * ‖y‖ < (1 + d) * 1 := mul_lt_mul_of_pos_left hn (by positivity)
    linarith
  -- powers of `r`
  have hmul : ∀ a b : ℝ, r ^ a * r ^ b = r ^ (a + b) := fun a b => (Real.rpow_add hr0 a b).symm
  set P := r ^ (2 * β)
  have hP : 0 < P := Real.rpow_pos_of_pos hr0 _
  -- the normalized quantities
  set F0 := foldE (D.h N) (gE (bβ β 0)) kk
  set B0 := Bh D bβ N β 0 k
  set G : Fin (J + 1) → ℝ := fun j => foldE (D.h N) (gE (dbeta bβ β j)) kk
  set X : Fin (J + 1) → ℝ := fun j => dBh D bβ N β j k
  set Φ := foldE (D.h N) (gE fun ω => logWeight (ℓ β 0) ω * bβ β 0 ω) kk
  set Er := foldE (D.h N) (gE (eRem bβ ℓ β)) kk
  have hF0l : c'' ≤ P * F0 := by
    have h1 : c' * (1 + ‖y‖) ^ (-(2 * β)) ≤ F0 := hF0 (D.h N) hh hh1 y hyk
    have h2 : (2 * r) ^ (-(2 * β)) ≤ (1 + ‖y‖) ^ (-(2 * β)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    rw [Real.mul_rpow (by norm_num) hr0.le] at h2
    have h3 : P * r ^ (-(2 * β)) = 1 := by rw [hmul]; simp
    calc c'' = c' * 2 ^ (-(2 * β)) * (P * r ^ (-(2 * β))) := by rw [h3]; ring
      _ = P * (c' * (2 ^ (-(2 * β)) * r ^ (-(2 * β)))) := by ring
      _ ≤ P * (c' * (1 + ‖y‖) ^ (-(2 * β))) := by gcongr
      _ ≤ P * F0 := mul_le_mul_of_nonneg_left h1 hP.le
  have hB0 : |P * B0 - cχ * (P * F0)| ≤ |CB| * r ^ (-(1 : ℝ)) := by
    have := hCB N hh1 k hk hr4
    have e : P * B0 - cχ * (P * F0) = P * (B0 - cχ * F0) := by ring
    rw [e, abs_mul, abs_of_pos hP]
    calc P * |B0 - cχ * F0| ≤ P * (CB * r ^ (-(2 * β + 1))) := mul_le_mul_of_nonneg_left this hP.le
      _ = CB * (P * r ^ (-(2 * β + 1))) := by ring
      _ = CB * r ^ (-(1 : ℝ)) := by rw [hmul]; ring_nf
      _ ≤ |CB| * r ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hB0' : |CB| * r ^ (-(1 : ℝ)) ≤ cχ * c'' / 2 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hr0]
    have : 2 * |CB| / (cχ * c'') ≤ r := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have hX : ∀ j, |P * X j - cχ * (P * G j)| ≤ |Cd j| * r ^ (-(1 - ε)) := by
    intro j
    have := hCd j N hh1 k hk hr4
    have e : P * X j - cχ * (P * G j) = P * (X j - cχ * G j) := by ring
    rw [e, abs_mul, abs_of_pos hP]
    calc P * |X j - cχ * G j| ≤ P * (Cd j * r ^ (-(2 * β - ε + 1))) := mul_le_mul_of_nonneg_left this hP.le
      _ = Cd j * (P * r ^ (-(2 * β - ε + 1))) := by ring
      _ = Cd j * r ^ (-(1 - ε)) := by rw [hmul]; ring_nf
      _ ≤ |Cd j| * r ^ (-(1 - ε)) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hGb : ∀ j, |P * G j| ≤ gc j * r ^ ε := by
    intro j
    have hb := (fold_tail_bound (GM.dbeta_meas_even A j (bβ := bβ) (β := β)).2 hs' (hKd0 j)
      (fun ω _ => hKd j ω) hh hh1 hyk hy1).2
    have hc := cell_bracket_le hs'0 (show 0 < ‖kk‖ from hr0)
    change |foldSum (D.h N) (gE (dbeta bβ β j)) y| ≤ _ at hb
    change |P * foldSum (D.h N) (gE (dbeta bβ β j)) y| ≤ _
    rw [abs_mul, abs_of_pos hP]
    calc P * |foldSum (D.h N) (gE (dbeta bβ β j)) y| ≤ P * (Kd j * Kfs * ((1 + d) ^ s' * r ^ (-s'))) :=
          mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hc (by have := hKd0 j; positivity)))
            hP.le
      _ = gc j * (P * r ^ (-s')) := by simp only [gc]; ring
      _ = gc j * r ^ ε := by rw [hmul]; simp only [s']; ring_nf
  -- the ratio errors
  have hT : ∀ j, |X j / B0 - G j / F0| ≤ Tc j * r ^ (-(1 - ε)) := by
    intro j
    have e1 : X j / B0 = (P * X j) / (P * B0) := (mul_div_mul_left _ _ hP.ne').symm
    have e2 : G j / F0 = (P * G j) / (P * F0) := (mul_div_mul_left _ _ hP.ne').symm
    rw [e1, e2]
    refine (ratio_err hcχ0 hc'' hF0l hB0 hB0' (hX j) (hGb j)).trans (le_of_eq ?_)
    have e3 : gc j * r ^ ε * (|CB| * r ^ (-(1 : ℝ))) = gc j * |CB| * r ^ (-(1 - ε)) := by
      rw [show gc j * r ^ ε * (|CB| * r ^ (-(1 : ℝ))) = gc j * |CB| * (r ^ ε * r ^ (-(1 : ℝ))) by ring, hmul]
      ring_nf
    rw [mul_assoc 2 (gc j * r ^ ε), e3]
    simp only [Tc]; field_simp
  have hF0p : 0 < P * F0 := lt_of_lt_of_le hc'' hF0l
  have hF0pos : 0 < F0 := pos_of_mul_pos_right hF0p hP.le
  -- the decomposition of `G 0`
  have hG0 : G 0 = Φ + Er := GM.fold_dbeta0_split Mo A hh hh1 hyk hy1
  have hΦ := HR' N (hN.trans (min_le_right _ _)) k hk hrρ₀
  set Lcu := Lc (eβ β 0) (ℓ β 0) β (D.h N • kk)
  -- the remainder term
  have hEr : |Er / F0| ≤ Ce * r ^ (-(1 : ℝ)) := by
    have hb := (fold_tail_bound hev (by linarith [Mo.two_beta] : (d : ℝ) < 2 * β + 1) hKe0 hKe hh hh1 hyk hy1).2
    have hc := cell_bracket_le (by positivity : (0 : ℝ) ≤ 2 * β + 1) (show 0 < ‖kk‖ from hr0)
    change |foldSum (D.h N) (gE (eRem bβ ℓ β)) y| ≤ _ at hb
    have e1 : Er / F0 = (P * Er) / (P * F0) := (mul_div_mul_left _ _ hP.ne').symm
    rw [e1, abs_div, abs_of_pos hF0p, div_le_iff₀ hF0p]
    have h1 : |P * Er| ≤ Ke * Kf1 * (1 + d) ^ (2 * β + 1) * r ^ (-(1 : ℝ)) := by
      change |P * foldSum (D.h N) (gE (eRem bβ ℓ β)) y| ≤ _
      rw [abs_mul, abs_of_pos hP]
      calc P * |foldSum (D.h N) (gE (eRem bβ ℓ β)) y|
          ≤ P * (Ke * Kf1 * ((1 + d) ^ (2 * β + 1) * r ^ (-(2 * β + 1)))) :=
            mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hc (by positivity))) hP.le
        _ = Ke * Kf1 * (1 + d) ^ (2 * β + 1) * (P * r ^ (-(2 * β + 1))) := by ring
        _ = _ := by rw [hmul]; ring_nf
    have h2 : Ke * Kf1 * (1 + d) ^ (2 * β + 1) * r ^ (-(1 : ℝ)) ≤ Ce * r ^ (-(1 : ℝ)) * (P * F0) := by
      have : Ce * c'' = Ke * Kf1 * (1 + d) ^ (2 * β + 1) := by simp only [Ce]; field_simp
      rw [← this]
      have h0 : 0 ≤ Ce * r ^ (-(1 : ℝ)) := by positivity
      nlinarith
    linarith
  -- the higher terms
  have hGh : ∀ i : Fin J, |G i.succ / F0| ≤ Ch * r ^ (-(g1 / 2)) := by
    intro i
    have hb := (fold_tail_bound (GM.dbeta_meas_even A i.succ (bβ := bβ) (β := β)).2
      (by linarith [Mo.two_beta] : (d : ℝ) < 2 * β + g1 / 2) hKh0 (hKh i.succ (Fin.succ_pos i)) hh hh1 hyk hy1).2
    have hc := cell_bracket_le (by positivity : (0 : ℝ) ≤ 2 * β + g1 / 2) (show 0 < ‖kk‖ from hr0)
    change |foldSum (D.h N) (gE (dbeta bβ β i.succ)) y| ≤ _ at hb
    have e1 : G i.succ / F0 = (P * G i.succ) / (P * F0) := (mul_div_mul_left _ _ hP.ne').symm
    rw [e1, abs_div, abs_of_pos hF0p, div_le_iff₀ hF0p]
    have h1 : |P * G i.succ| ≤ Kh * Kfh * (1 + d) ^ (2 * β + g1 / 2) * r ^ (-(g1 / 2)) := by
      change |P * foldSum (D.h N) (gE (dbeta bβ β i.succ)) y| ≤ _
      rw [abs_mul, abs_of_pos hP]
      calc P * |foldSum (D.h N) (gE (dbeta bβ β i.succ)) y|
          ≤ P * (Kh * Kfh * ((1 + d) ^ (2 * β + g1 / 2) * r ^ (-(2 * β + g1 / 2)))) :=
            mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hc (by positivity))) hP.le
        _ = Kh * Kfh * (1 + d) ^ (2 * β + g1 / 2) * (P * r ^ (-(2 * β + g1 / 2))) := by ring
        _ = _ := by rw [hmul]; ring_nf
    have h2 : Kh * Kfh * (1 + d) ^ (2 * β + g1 / 2) * r ^ (-(g1 / 2)) ≤ Ch * r ^ (-(g1 / 2)) * (P * F0) := by
      have : Ch * c'' = Kh * Kfh * (1 + d) ^ (2 * β + g1 / 2) := by simp only [Ch]; field_simp
      rw [← this]
      have h0 : 0 ≤ Ch * r ^ (-(g1 / 2)) := by positivity
      nlinarith
    linarith
  -- the identity
  have hlam : lamErr D bβ eβ ℓ μ β N k = ∑ j, μ j * (X j / B0 - G j / F0) +
      μ 0 * (Φ / F0 - (-2 * Real.log r + Lcu)) + μ 0 * (Er / F0) + ∑ i : Fin J, μ i.succ * (G i.succ / F0) := by
    unfold lamErr lamh
    have h1 : ∑ j, μ j * dBh D bβ N β j k / Bh D bβ N β 0 k =
        ∑ j, μ j * (X j / B0 - G j / F0) + ∑ j, μ j * (G j / F0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [X, B0]; ring
    rw [h1, Fin.sum_univ_succ (f := fun j => μ j * (G j / F0)), hG0]
    ring
  -- the bounds
  have hlog0 : 0 ≤ Real.log r := Real.log_nonneg hr1
  have hκX : ∀ a, κ ≤ a → r ^ (-a) ≤ r ^ (-κ) * (1 + Real.log r) := fun a ha =>
    (rpow_neg_le_of_le hr1 ha).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have k1 : r ^ (-(1 - ε)) ≤ r ^ (-κ) * (1 + Real.log r) :=
    hκX _ ((min_le_left _ _).trans (min_le_left _ _))
  have k2 : r ^ (-δ) * (1 + Real.log r) ≤ r ^ (-κ) * (1 + Real.log r) :=
    mul_le_mul_of_nonneg_right (rpow_neg_le_of_le hr1 ((min_le_left _ _).trans (min_le_right _ _)))
      (by linarith)
  have k3 : r ^ (-(1 : ℝ)) ≤ r ^ (-κ) * (1 + Real.log r) :=
    hκX _ ((min_le_right _ _).trans (min_le_left _ _))
  have k4 : r ^ (-(g1 / 2)) ≤ r ^ (-κ) * (1 + Real.log r) :=
    hκX _ ((min_le_right _ _).trans (min_le_right _ _))
  set Z := r ^ (-κ) * (1 + Real.log r)
  have hZ : 0 ≤ Z := by positivity
  rw [hlam]
  have s1 : |∑ j, μ j * (X j / B0 - G j / F0)| ≤ (∑ j, |μ j| * Tc j) * Z := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hT j).trans (mul_le_mul_of_nonneg_left k1 (hTc j))) (abs_nonneg _)
  have s2 : |μ 0 * (Φ / F0 - (-2 * Real.log r + Lcu))| ≤ |μ 0| * |CR| * Z := by
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hΦ.trans ?_) (abs_nonneg _)
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) k2 (by positivity) (abs_nonneg _)
  have s3 : |μ 0 * (Er / F0)| ≤ |μ 0| * Ce * Z := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hEr.trans (mul_le_mul_of_nonneg_left k3 (by positivity))) (abs_nonneg _)
  have s4 : |∑ i : Fin J, μ i.succ * (G i.succ / F0)| ≤ (∑ i : Fin J, |μ i.succ| * Ch) * Z := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hGh i).trans (mul_le_mul_of_nonneg_left k4 (by positivity))) (abs_nonneg _)
  calc _ ≤ |∑ j, μ j * (X j / B0 - G j / F0)| + |μ 0 * (Φ / F0 - (-2 * Real.log r + Lcu))| +
        |μ 0 * (Er / F0)| + |∑ i : Fin J, μ i.succ * (G i.succ / F0)| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ (∑ j, |μ j| * Tc j) * Z + |μ 0| * |CR| * Z + |μ 0| * Ce * Z + (∑ i : Fin J, |μ i.succ| * Ch) * Z := by
        gcongr
    _ = _ := by simp only [Z]; ring

/-- `r^{-κ}(1+log r) ≤ (1+2/κ)r^{-κ/2}` for `r ≥ 1`. -/
lemma rpow_neg_mul_log_le {r κ : ℝ} (hr : 1 ≤ r) (hκ : 0 < κ) :
    r ^ (-κ) * (1 + Real.log r) ≤ (1 + 1 / (κ / 2)) * r ^ (-(κ / 2)) := by
  have hr0 : 0 < r := by linarith
  have h1 := one_add_log_le_rpow hr (by positivity : 0 < κ / 2)
  calc r ^ (-κ) * (1 + Real.log r) ≤ r ^ (-κ) * ((1 + 1 / (κ / 2)) * r ^ (κ / 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 + 1 / (κ / 2)) * (r ^ (-κ) * r ^ (κ / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add hr0]; ring_nf

/-- **`hsmall` of `thm5b_diag_of_gridlambda_o`** under `RegC2`. -/
theorem GM.lamErr_small (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) (R : RegC2 bβ eβ f lo hi) :
    ∀ ε > 0, ∃ ρ : ℝ, ∀ᶠ N in atTop, ∀ k ∈ D.K N, ρ ≤ ‖freqPt D.L k‖ →
      |lamErr D bβ eβ ℓ μ β N k| ≤ ε := by
  intro ε hε
  obtain ⟨κ, hκ, C, ρ₁, h₁, hh₁, H⟩ := GM.lamErr_rate Mo A R
  set K := (|C| + 1) * (1 + 1 / (κ / 2))
  obtain ⟨ρ, hρ1, hρ⟩ := GridModelPaper.exists_rpow_neg_le (by positivity : 0 < κ / 2)
    (by positivity : (0 : ℝ) < ε / K)
  refine ⟨max ρ₁ ρ, ?_⟩
  filter_upwards [Mo.design.h_tendsto.eventually (ge_mem_nhds hh₁)] with N hN k hk hkρ
  set r := ‖freqPt D.L k‖
  have hr1 : 1 ≤ r := hρ1.trans ((le_max_right _ _).trans hkρ)
  have h1 := H N hN k hk ((le_max_left _ _).trans hkρ)
  have h2 := rpow_neg_mul_log_le hr1 hκ
  have h3 := hρ r ((le_max_right _ _).trans hkρ)
  have hK : 0 < K := by positivity
  calc |lamErr D bβ eβ ℓ μ β N k| ≤ C * r ^ (-κ) * (1 + Real.log r) := h1
    _ ≤ |C| * (r ^ (-κ) * (1 + Real.log r)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _)
          (mul_nonneg (by positivity) (by have := Real.log_nonneg hr1; linarith))
    _ ≤ (|C| + 1) * ((1 + 1 / (κ / 2)) * r ^ (-(κ / 2))) :=
        mul_le_mul (by linarith) h2 (mul_nonneg (by positivity) (by have := Real.log_nonneg hr1; linarith))
          (by positivity)
    _ = K * r ^ (-(κ / 2)) := by simp only [K]; ring
    _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_left h3 hK.le
    _ = ε := by field_simp

/-- **`hlog` of `thm5b_diag_of_gridlambda_o`** under `RegC2`. -/
theorem GM.lamErr_log (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) (R : RegC2 bβ eβ f lo hi) :
    ∃ C, ∀ᶠ N in atTop, ∀ k ∈ D.K N, |lamErr D bβ eβ ℓ μ β N k| ≤ C * (1 + Real.log (1 / D.h N)) := by
  obtain ⟨κ, hκ, C, ρ₁, h₁, hh₁, H⟩ := GM.lamErr_rate Mo A R
  have hβ0 := Mo.beta_nonneg
  have hε := epsL_pos Mo
  set ε := epsL d β
  set s' := 2 * β - ε
  have hs' : (d : ℝ) < s' := d_lt_sub_epsL Mo
  obtain ⟨Cu, hCu0, hCu⟩ := Mo.gridB_upper hs'
  obtain ⟨cl, hcl, h₀, hh₀, hlow⟩ := Mo.B0_lower
  have hdbd := fun j => GM.dbeta_bound Mo A j
  choose Kd hKd0 hKd using hdbd
  obtain ⟨CL, hCL⟩ := GcHyp'.Lc_bdd Mo.gcHyp (A.ell_continuousOn 0)
  have hK0 : 0 < D.K₀ := Mo.design.K0_pos
  set ρ := max ρ₁ 1
  set Cs := (∑ j, |μ j| * (Kd j * Cu / cl)) * (1 + ρ) ^ ε +
    |μ 0| * (2 * (|Real.log D.K₀| + |Real.log ρ|) + |CL|)
  set Cb := |C| * (1 + 1 / (κ / 2))
  have hc1 : D.c < 1 := Mo.design.c_lt_one
  set hm := min (min h₁ h₀) (min 1 ((2 - D.c) * π))
  have hhm : 0 < hm := lt_min (lt_min hh₁ hh₀) (lt_min one_pos (by nlinarith [Real.pi_pos]))
  refine ⟨Cs + Cb, ?_⟩
  filter_upwards [Mo.design.h_tendsto.eventually (ge_mem_nhds hhm)] with N hN k hk
  have hh : 0 < D.h N := Mo.design.h_pos N
  have hh1 : D.h N ≤ 1 := hN.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlogh : 0 ≤ Real.log (1 / D.h N) := Real.log_nonneg (by rw [one_div]; exact one_le_inv_iff₀.2 ⟨hh, hh1⟩)
  have hCs0 : 0 ≤ Cs := by
    have : ∀ j, 0 ≤ Kd j * Cu / cl := fun j => by have := hKd0 j; positivity
    have : 0 ≤ ∑ j, |μ j| * (Kd j * Cu / cl) := Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (this j)
    positivity
  have hCb0 : 0 ≤ Cb := by positivity
  set r := ‖freqPt D.L k‖
  have hkK := (mem_freqSet Mo.design.L_pos).1 hk
  have hrK : D.K₀ ≤ r := hkK.2.1
  have hr0 : 0 < r := lt_of_lt_of_le hK0 hrK
  suffices hb : |lamErr D bβ eβ ℓ μ β N k| ≤ Cs + Cb by
    calc _ ≤ Cs + Cb := hb
      _ ≤ (Cs + Cb) * (1 + Real.log (1 / D.h N)) := le_mul_of_one_le_right (by positivity) (by linarith)
  by_cases hρr : ρ ≤ r
  · have hr1 : 1 ≤ r := (le_max_right _ _).trans hρr
    have h1 := H N (hN.trans ((min_le_left _ _).trans (min_le_left _ _))) k hk ((le_max_left _ _).trans hρr)
    have h2 := rpow_neg_mul_log_le hr1 hκ
    have h3 : r ^ (-(κ / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith)
    have hl : 0 ≤ 1 + Real.log r := by have := Real.log_nonneg hr1; linarith
    calc _ ≤ C * r ^ (-κ) * (1 + Real.log r) := h1
      _ ≤ |C| * (r ^ (-κ) * (1 + Real.log r)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C| * ((1 + 1 / (κ / 2)) * 1) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (abs_nonneg _)
      _ = Cb := by simp only [Cb]; ring
      _ ≤ Cs + Cb := by linarith
  · push Not at hρr
    -- small `|k|`: everything is bounded
    have hB0 : cl * (1 + r) ^ (-(2 * β)) ≤ Bh D bβ N β 0 k :=
      hlow N (hN.trans ((min_le_left _ _).trans (min_le_right _ _))) (freqPt D.L k)
    have hB0p : 0 < Bh D bβ N β 0 k := lt_of_lt_of_le (by positivity) hB0
    have hrat : ∀ j, |dBh D bβ N β j k / Bh D bβ N β 0 k| ≤ Kd j * Cu / cl * (1 + ρ) ^ ε := by
      intro j
      have hint : Integrable (bβ β j) := Mo.b_int j
      rw [A.dBh_eq Mo.gamma_nonneg A.mem Mo.two_beta j hint D N k]
      have hmeas := (GM.dbeta_meas_even A j (bβ := bβ) (β := β)).1
      have hdi : Integrable (dbeta bβ β j) := by
        refine ((integrable_bracket hs').const_mul (Kd j)).mono' hmeas.aestronglyMeasurable
          (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs]; exact hKd j ω
      have hup := hCu N (hN.trans (min_le_right _ _)) (dbeta bβ β j) (Kd j) hdi (hKd j) (freqPt D.L k)
        (Mo.norm_freq_le hk)
      change |gridB (dbeta bβ β j) D.χ (D.h N) (D.t N) (freqPt D.L k) / Bh D bβ N β 0 k| ≤ _
      rw [abs_div, abs_of_pos hB0p, div_le_iff₀ hB0p]
      have hsplit : (1 + r) ^ (-s') = (1 + r) ^ ε * (1 + r) ^ (-(2 * β)) := by
        rw [← Real.rpow_add (by positivity)]; simp only [s']; ring_nf
      have hρε : (1 + r) ^ ε ≤ (1 + ρ) ^ ε := Real.rpow_le_rpow (by positivity) (by linarith) hε.le
      have hKd' := hKd0 j
      calc |gridB (dbeta bβ β j) D.χ (D.h N) (D.t N) (freqPt D.L k)| ≤ Kd j * Cu * (1 + r) ^ (-s') := hup
        _ = Kd j * Cu / cl * (1 + r) ^ ε * (cl * (1 + r) ^ (-(2 * β))) := by rw [hsplit]; field_simp
        _ ≤ Kd j * Cu / cl * (1 + ρ) ^ ε * Bh D bβ N β 0 k := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hρε (by positivity)) hB0 (by positivity)
              (by positivity)
    have hlam : |lamh D bβ N μ β k| ≤ (∑ j, |μ j| * (Kd j * Cu / cl)) * (1 + ρ) ^ ε := by
      unfold lamh
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [mul_div_assoc, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hrat j) (abs_nonneg _)
    have hlr : |Real.log r| ≤ |Real.log D.K₀| + |Real.log ρ| := by
      have h1 : Real.log D.K₀ ≤ Real.log r := Real.log_le_log hK0 hrK
      have h2 : Real.log r ≤ Real.log ρ := Real.log_le_log hr0 hρr.le
      rw [abs_le]; constructor
      · linarith [neg_abs_le (Real.log D.K₀), abs_nonneg (Real.log ρ)]
      · linarith [le_abs_self (Real.log ρ), abs_nonneg (Real.log D.K₀)]
    have hLc : |Lc (eβ β 0) (ℓ β 0) β (D.h N • freqPt D.L k)| ≤ |CL| := by
      refine (hCL _ ⟨?_, ?_⟩).trans (le_abs_self _)
      · show D.h N • freqPt D.L k ∈ closedBall (0 : Freq d) (D.c * π)
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hh.le]
        have : r ≤ D.c * π / D.h N := Mo.norm_freq_le hk
        rw [le_div_iff₀ hh] at this; linarith
      · simp only [Set.mem_singleton_iff, smul_eq_zero, not_or]
        exact ⟨hh.ne', norm_pos_iff.1 hr0⟩
    unfold lamErr
    calc _ ≤ |lamh D bβ N μ β k| + |μ 0| * (2 * |Real.log r| + |Lc (eβ β 0) (ℓ β 0) β (D.h N • freqPt D.L k)|) := by
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (le_of_eq ?_)) (abs_nonneg _)
          rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      _ ≤ (∑ j, |μ j| * (Kd j * Cu / cl)) * (1 + ρ) ^ ε +
          |μ 0| * (2 * (|Real.log D.K₀| + |Real.log ρ|) + |CL|) := by gcongr
      _ = Cs := rfl
      _ ≤ Cs + Cb := by linarith

/-- **Conclusion (2) of `Thm5b'`** (the second conjunct of `Thm5b`, under the hypotheses of `Thm5b'`):
`D^e_{N,ββ} ∼ μ_0² ½ (L/2πh)^d ∫_{|u| ≤ cπ} {2 log(|u|/cπ) - L_c(u)}² du`. -/
theorem thm5b'_diag (R : RegC2 bβ eβ f lo hi) (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) :
    Tendsto (fun N => gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) /
        (μ 0 ^ 2 * (1 / 2) * (D.L / (2 * π * D.h N)) ^ d *
          ∫ u in closedBall (0 : Freq d) (D.c * π),
            (2 * Real.log (‖u‖ / (D.c * π)) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2)) atTop (𝓝 1) :=
  thm5b_diag_of_gridlambda_o Mo A (GM.lamErr_small Mo A R) (GM.lamErr_log Mo A R)

end Microergodic.C5b

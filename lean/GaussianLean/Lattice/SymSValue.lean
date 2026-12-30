import GaussianLean.Lattice.SymSCentred
import GaussianLean.Lattice.FoldingEuclid

/-!
# `lem:symS`, value bound on all of `ℝ^d`

`symS_value`: the value half of `symS_logScore` holds at every `ω` (also on the dual lattice `Λ_h^*`), since it
only uses `foldS` (no differentiability): if `c(1+|η|_∞)^{-s} ≤ f ≤ C(1+|η|_∞)^{-s}` (`s > d`) and
`|ℓ_h| ≤ A w_γ Λ_h^k`, then one `K` gives `|(ℓ_h f)_h / f_h| ≤ K m_γ Λ̄_h^k` for all `0 < h ≤ 1` and all `ω`.
`symS_beta_value` (`k = 1`, `ℓ_h = κ_h`) and `symS_theta_value` (`k = 0`) are the two cases of `lem:symS`.
-/

namespace GaussianLean

open Real

variable {d : ℕ}

/-- **`lem:symS`, value bound everywhere** (see the module docstring). -/
theorem symS_value {f : (Fin d → ℝ) → ℝ} {ℓ : ℝ → (Fin d → ℝ) → ℝ} {A γ c C s : ℝ} (k : ℕ) (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s)
    (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hℓb : ∀ h, 0 < h → h ≤ 1 → ∀ η, |ℓ h η| ≤ A * wEnv γ η * lamH h η ^ k) :
    ∃ K, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ ω,
      |foldSum h (fun η => ℓ h η * f η) ω / foldSum h f ω| ≤ K * mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k := by
  set ε := (s - d) / (k + 1)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hkε : (d : ℝ) < s - (k * ε + 0) := by
    have : (k : ℝ) * ε < s - d := by
      simp only [ε]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  set K1 := foldGenConst c C s (k * ε + 0) ((1 + Real.log (1 + 2 * π) + 1 / ε) ^ k *
    Real.exp (0 * (1 + Real.log (1 + 2 * π)) + 0)) d
  have hf0 : ∀ η, 0 ≤ f η := fun η => le_trans (by positivity) (hlo η)
  have hC : 0 ≤ C := by have := (hf0 0).trans (hhi 0); simp at this; linarith
  have hK1 : 0 ≤ K1 := by
    have : 0 ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(s - (k * ε + 0))) := tsum_nonneg fun q => by positivity
    have hX : 0 ≤ 1 + Real.log (1 + 2 * π) + 1 / ε := by
      have := Real.log_nonneg (show (1:ℝ) ≤ 1 + 2 * π by linarith [pi_pos]); have : 0 ≤ 1 / ε := by positivity
      linarith
    simp only [K1, foldGenConst]
    exact mul_nonneg (mul_nonneg (pow_nonneg hX k) (Real.exp_pos _).le)
      (add_nonneg zero_le_one (div_nonneg (mul_nonneg (by positivity) this) hc.le))
  refine ⟨K1 * A, mul_nonneg hK1 hA, fun h hh hh1 ω => ?_⟩
  obtain ⟨-, hvb⟩ := foldS (g := fun η => ℓ h η * f η) (e := 0) (e₀ := 0) (K := 0) (γ := γ) (A := A) (ε := ε)
    k hc hlo hhi hγ le_rfl le_rfl hε le_rfl hA hkε hh hh1 (by simp) (fun η => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 η), zero_mul, Real.exp_zero, mul_one]
      exact mul_le_mul_of_nonneg_right (hℓb h hh hh1 η) (hf0 η)) ω
  have hpos := foldSum_pos hc hlo hhi hs hh ω
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have e : foldSum h (fun η => ℓ h η * f η) ω = ∑' q : Fin d → ℤ, ℓ h (ω + (2 * π / h) • intVec q) *
      f (ω + (2 * π / h) • intVec q) := rfl
  rw [e, ← Real.norm_eq_abs]
  refine hvb.trans (le_of_eq ?_)
  ring

/-- **`lem:symS` for `s_j`, value bound everywhere**: `|∂_{θ_j} log f| ≤ A w_γ` gives `|s_j| ≤ K m_γ`. -/
theorem symS_theta_value {f b : (Fin d → ℝ) → ℝ} {A γ c C s : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s)
    (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hbb : ∀ η, |b η| ≤ A * wEnv γ η) :
    ∃ K, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ ω,
      |foldSum h (fun η => b η * f η) ω / foldSum h f ω| ≤ K * mEnv h γ ω := by
  obtain ⟨K, hK, hb⟩ := symS_value (ℓ := fun _ => b) 0 hc hlo hhi hs hA hγ (fun _ _ _ η => by simpa using hbb η)
  exact ⟨K, hK, fun h hh hh1 ω => by simpa using hb h hh hh1 ω⟩

/-- **`lem:symS` for `s_β`, value bound everywhere**: `|b + 2log(1+|η|)| ≤ C_b` gives `|s_β| ≤ KΛ̄_h`,
`s_β = ((b + 2log(1/h))f)_h / f_h`. -/
theorem symS_beta_value {f b : (Fin d → ℝ) → ℝ} {Cb c C s : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s)
    (hCb : 0 ≤ Cb) (hbb : ∀ η, |b η + 2 * Real.log (1 + ‖η‖)| ≤ Cb) :
    ∃ K, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ ω,
      |foldSum h (fun η => (b η + 2 * Real.log (1 / h)) * f η) ω / foldSum h f ω| ≤
        K * LambdaBar h (dualLattice h) ω := by
  obtain ⟨K, hK, hv⟩ := symS_value (ℓ := fun h η => b η + 2 * Real.log (1 / h)) (A := Cb + 2) (γ := 0) 1 hc hlo hhi
    hs (by linarith) le_rfl (fun h hh _ η => by rw [wEnv_zero', mul_one, pow_one]; exact abs_kappa_le hh hCb (hbb η))
  refine ⟨K, hK, fun h hh hh1 ω => ?_⟩
  have := hv h hh hh1 ω
  rwa [mEnv_zero', mul_one, pow_one] at this

end GaussianLean

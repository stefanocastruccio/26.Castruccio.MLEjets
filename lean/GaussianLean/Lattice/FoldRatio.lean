import GaussianLean.Lattice.SymSValue

/-!
# `lem:foldS`, ratio form with a log-perturbed density (`lem:pc-symb`(b))

`foldRatio_bound`: if `c(1+|η|_∞)^{-s} ≤ f ≤ C(1+|η|_∞)^{-s}`, `F > 0` with `|log(F/f)| ≤ C₀ + eΛ_h`
(`0 ≤ e ≤ e₀`, `e log(1/h) ≤ K`) and `|G| ≤ A w_γ Λ_h^k F`, then `|G_h/f_h| ≤ K' A e^{C₀} m_γ Λ̄_h^k`, one `K'` for all
`0 < h ≤ 1`, `e`, `A`, `γ`, `C₀`, `F`, `G` and `k ≤ k_max` (`s - (k_maxε + e₀) > d`). This is the folding step of
`lem:pc-symb`(b): the ratio `F^c(·;ϑ^c)/f` carries the factor `(h(1+|ω|))^{-2(β-β₀)}`, i.e. `e = 2|β-β₀|`.
-/

namespace GaussianLean

open Real

variable {d : ℕ}

lemma foldGenConst_nonneg {c C s a CW : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hCW : 0 ≤ CW) :
    0 ≤ foldGenConst c C s a CW d := by
  unfold foldGenConst
  have hT : 0 ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(s - a)) := tsum_nonneg fun q => by positivity
  have h1 : 0 ≤ C * π ^ (-s) * (1 + π) ^ s * 3 ^ a := by
    have := pi_pos
    exact mul_nonneg (mul_nonneg (mul_nonneg hC (rpow_nonneg this.le _)) (rpow_nonneg (by linarith) _))
      (rpow_nonneg (by norm_num) _)
  exact mul_nonneg hCW (add_nonneg zero_le_one (div_nonneg (mul_nonneg h1 hT) hc.le))

/-- **Folded ratio bound with a log-perturbed density** (see the module docstring). -/
theorem foldRatio_bound {f : (Fin d → ℝ) → ℝ} {c C s ε e₀ K : ℝ} (kmax : ℕ) (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hε : 0 < ε) (he₀ : 0 ≤ e₀) (hK : 0 ≤ K) (has : (d : ℝ) < s - (kmax * ε + e₀)) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ k ≤ kmax, ∀ h, 0 < h → h ≤ 1 → ∀ e, 0 ≤ e → e ≤ e₀ → e * Real.log (1 / h) ≤ K →
      ∀ (A γ C₀ : ℝ), 0 ≤ A → 0 ≤ γ → ∀ (F G : (Fin d → ℝ) → ℝ), (∀ η, 0 < F η) →
      (∀ η, |Real.log (F η / f η)| ≤ C₀ + e * lamH h η) →
      (∀ η, |G η| ≤ A * wEnv γ η * lamH h η ^ k * F η) → ∀ ω,
      |foldSum h G ω / foldSum h f ω| ≤
        K' * (A * Real.exp C₀) * (mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k) := by
  have hf0 : ∀ η, 0 < f η := fun η => lt_of_lt_of_le (by positivity) (hlo η)
  have hC : 0 ≤ C := by
    have := (hf0 0).le.trans (hhi 0); simp at this; linarith
  set Kk : ℕ → ℝ := fun k => foldGenConst c C s (k * ε + e₀) ((1 + Real.log (1 + 2 * π) + 1 / ε) ^ k *
    Real.exp (e₀ * (1 + Real.log (1 + 2 * π)) + K)) d with hKk
  have hX : 0 ≤ 1 + Real.log (1 + 2 * π) + 1 / ε := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 1 + 2 * π by linarith [pi_pos]); have : 0 ≤ 1 / ε := by positivity
    linarith
  have hKk0 : ∀ k, 0 ≤ Kk k := fun k =>
    foldGenConst_nonneg hc hC (mul_nonneg (pow_nonneg hX k) (Real.exp_pos _).le)
  refine ⟨∑ k ∈ Finset.range (kmax + 1), Kk k, Finset.sum_nonneg fun k _ => hKk0 k,
    fun k hk h hh hh1 e he hee heK A γ C₀ hA hγ F G hF hlog hG ω => ?_⟩
  have hkK : Kk k ≤ ∑ k ∈ Finset.range (kmax + 1), Kk k :=
    Finset.single_le_sum (fun k _ => hKk0 k) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have hask : (d : ℝ) < s - (k * ε + e₀) := by
    have : (k : ℝ) * ε ≤ kmax * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hε.le
    linarith
  have hs : (d : ℝ) < s := by have : 0 ≤ (k : ℝ) * ε := by positivity
                              linarith
  have hA' : 0 ≤ A * Real.exp C₀ := mul_nonneg hA (Real.exp_pos _).le
  obtain ⟨-, hvb⟩ := foldS (g := G) (e := e) (e₀ := e₀) (K := K) (γ := γ) (A := A * Real.exp C₀) (ε := ε)
    k hc hlo hhi hγ he hee hε hK hA' hask hh hh1 heK (fun η => by
      rw [Real.norm_eq_abs]
      have hM : 0 ≤ wEnv γ η * lamH h η ^ k :=
        mul_nonneg (wEnv_nonneg _ _) (pow_nonneg (zero_le_one.trans (one_le_lamH h η)) k)
      have := foldS_hyp_of_logRatio (hF η) (hf0 η) hM hA (hlog η)
        ((hG η).trans_eq (by ring))
      exact this.trans_eq (by ring)) ω
  have hpos := foldSum_pos hc hlo hhi hs hh ω
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have e1 : foldSum h G ω = ∑' q : Fin d → ℤ, G (ω + (2 * π / h) • intVec q) := rfl
  rw [e1, ← Real.norm_eq_abs]
  refine hvb.trans ?_
  have hm := mEnv_nonneg h γ ω
  have hL := pow_nonneg (zero_le_one.trans (one_le_LambdaBar h (dualLattice h) ω)) k
  have : 0 ≤ A * Real.exp C₀ * mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k * foldSum h f ω := by positivity
  calc Kk k * (A * Real.exp C₀) * mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k * foldSum h f ω
      = Kk k * (A * Real.exp C₀ * mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k * foldSum h f ω) := by ring
    _ ≤ (∑ k ∈ Finset.range (kmax + 1), Kk k) *
        (A * Real.exp C₀ * mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k * foldSum h f ω) :=
        mul_le_mul_of_nonneg_right hkK this
    _ = _ := by ring

end GaussianLean

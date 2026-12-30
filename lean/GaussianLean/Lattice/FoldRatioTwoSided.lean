import GaussianLean.Lattice.FoldRatio

/-!
# Two-sided folded ratio with a log-perturbed density

`foldRatio_two_sided`: if `c(1+|η|_∞)^{-s} ≤ f ≤ C(1+|η|_∞)^{-s}`, `F > 0` with `|log(F/f)| ≤ C₀ + eΛ_h`
(`0 ≤ e ≤ e₀`, `e log(1/h) ≤ K`, `s - e₀ > d`), then `c' ≤ F_h/f_h ≤ C'` on `ℝ^d`, with `0 < c' ≤ C'` independent of
`0 < h ≤ 1`, `e` and `F`. Upper bound: `foldRatio_bound` with `G = F`; lower bound: the central alias of `F_h`
(`|ω'| ≤ π/h`, where `eΛ_h(ω') ≤ e₀(1+log(1+π)) + K`) against `f_h ≤ C₁ m_s` (`fold_one`).
-/

namespace GaussianLean

open Real

variable {d : ℕ}

lemma foldOneConst_pos {C s : ℝ} (hC : 0 < C) : 0 < foldOneConst C s d := by
  unfold foldOneConst
  have : 0 ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-s) := tsum_nonneg fun q => rpow_nonneg (norm_nonneg _) _
  have := pi_pos
  have : 0 ≤ C * π ^ (-s) * (1 + π) ^ s * ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-s) := by positivity
  linarith

/-- **Two-sided folded ratio bound with a log-perturbed density** (see the module docstring). -/
theorem foldRatio_two_sided {f : (Fin d → ℝ) → ℝ} {c C s e₀ K : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (he₀ : 0 ≤ e₀) (hK : 0 ≤ K) (has : (d : ℝ) < s - e₀) (C₀ : ℝ) :
    ∃ c' C' : ℝ, 0 < c' ∧ c' ≤ C' ∧ ∀ h, 0 < h → h ≤ 1 → ∀ e, 0 ≤ e → e ≤ e₀ → e * Real.log (1 / h) ≤ K →
      ∀ F : (Fin d → ℝ) → ℝ, (∀ η, 0 < F η) → (∀ η, |Real.log (F η / f η)| ≤ C₀ + e * lamH h η) → ∀ ω,
      c' ≤ foldSum h F ω / foldSum h f ω ∧ foldSum h F ω / foldSum h f ω ≤ C' := by
  have hf0 : ∀ η, 0 < f η := fun η => lt_of_lt_of_le (by positivity) (hlo η)
  have hCpos : 0 < C := by
    have := (hf0 0).trans_le (hhi 0); simp at this; linarith
  have hs : (d : ℝ) < s := by linarith
  have has' : (d : ℝ) < s - (((0 : ℕ) : ℝ) * 1 + e₀) := by simpa using has
  obtain ⟨K', hK', hR⟩ := foldRatio_bound (ε := 1) 0 hc hlo hhi one_pos he₀ hK has'
  set K₁ := foldOneConst C s d
  have hK₁ : 0 < K₁ := foldOneConst_pos hCpos
  set c' := Real.exp (-(C₀ + e₀ * (1 + Real.log (1 + π)) + K)) * c / K₁
  have hc' : 0 < c' := by positivity
  refine ⟨c', max c' (K' * (1 * Real.exp C₀)), hc', le_max_left _ _,
    fun h hh hh1 e he hee heK F hF hlog ω => ?_⟩
  have hpos := foldSum_pos hc hlo hhi hs hh ω
  constructor
  · -- lower bound via the central alias
    obtain ⟨p, hp⟩ := exists_rep_cell hh ω
    set ω' := ω - (2 * π / h) • intVec p
    have e' : ω = ω' + (2 * π / h) • intVec p := by simp [ω']
    have hFω : foldSum h F ω = foldSum h F ω' := by rw [e', foldSum_periodic]
    have hFle : ∀ η, ‖F η‖ ≤ Real.exp C₀ * wEnv 0 η * lamH h η ^ 0 * Real.exp (e * lamH h η) * f η :=
      fun η => by
        rw [Real.norm_eq_abs]
        have hw : wEnv 0 η * lamH h η ^ 0 = 1 := by simp [wEnv]
        have := foldS_hyp_of_logRatio (x := |F η|) (hF η) (hf0 η) (M := wEnv 0 η * lamH h η ^ 0)
          (by rw [hw]; exact zero_le_one) zero_le_one (hlog η) (by rw [hw, abs_of_pos (hF η)]; ring_nf; rfl)
        have hw0 : wEnv 0 η = 1 := by simp [wEnv]
        rw [hw] at this; rw [hw0, pow_zero]; linarith
    obtain ⟨hsum, -⟩ := foldS (g := F) (e := e) (e₀ := e₀) (K := K) (γ := 0) (A := Real.exp C₀) (ε := 1)
      0 hc hlo hhi le_rfl he hee one_pos hK (Real.exp_pos _).le (by simpa using has) hh hh1 heK hFle ω'
    have hsum' : Summable fun q : Fin d → ℤ => F (ω' + (2 * π / h) • intVec q) := hsum.of_norm
    have hcent : F ω' ≤ foldSum h F ω' := by
      have := hsum'.le_tsum 0 (fun j _ => (hF _).le)
      simpa [foldSum] using this
    -- `F(ω') ≥ f(ω') e^{-(C₀ + eΛ_h(ω'))}`
    have hω' : ‖ω'‖ ≤ π / h := hp
    have hL := lamH_le_cell hh hh1 hω'
    have hlogpos : 0 ≤ Real.log (1 + π) := Real.log_nonneg (by linarith [pi_pos])
    have heL : e * lamH h ω' ≤ e₀ * (1 + Real.log (1 + π)) + K := by
      calc e * lamH h ω' ≤ e * (1 + Real.log (1 + π) + Real.log (1 / h)) := by gcongr
        _ = e * (1 + Real.log (1 + π)) + e * Real.log (1 / h) := by ring
        _ ≤ e₀ * (1 + Real.log (1 + π)) + K := by gcongr
    have hratio : Real.exp (-(C₀ + e₀ * (1 + Real.log (1 + π)) + K)) ≤ F ω' / f ω' := by
      have h1 := (abs_le.1 (hlog ω')).1
      rw [← Real.exp_log (div_pos (hF ω') (hf0 ω'))]
      exact Real.exp_le_exp.2 (by linarith)
    have hFlo : Real.exp (-(C₀ + e₀ * (1 + Real.log (1 + π)) + K)) * f ω' ≤ F ω' := by
      rwa [le_div_iff₀ (hf0 ω')] at hratio
    -- `f(ω') ≥ c m_s(ω) ≥ (c/C₁) f_h(ω)`
    have hm : mEnv h s ω = wEnv s ω' := mEnv_eq_wEnv_rep hh ω p hp
    have hfm : c * mEnv h s ω ≤ f ω' := by rw [hm]; exact hlo ω'
    have hup := (fold_one hc hlo hhi hs hh hh1 ω).2
    have hmpos := mEnv_pos h s ω
    rw [le_div_iff₀ hpos]
    have hX := Real.exp_pos (-(C₀ + e₀ * (1 + Real.log (1 + π)) + K))
    calc c' * foldSum h f ω ≤ c' * (K₁ * mEnv h s ω) := by gcongr
      _ = Real.exp (-(C₀ + e₀ * (1 + Real.log (1 + π)) + K)) * (c * mEnv h s ω) := by
          simp only [c']; field_simp
      _ ≤ Real.exp (-(C₀ + e₀ * (1 + Real.log (1 + π)) + K)) * f ω' := by gcongr
      _ ≤ F ω' := hFlo
      _ ≤ foldSum h F ω' := hcent
      _ = foldSum h F ω := hFω.symm
  · have := hR 0 le_rfl h hh hh1 e he hee heK 1 0 C₀ zero_le_one le_rfl F F hF hlog
      (fun η => by simp [wEnv, abs_of_pos (hF η)]) ω
    have hm0 : mEnv h 0 ω = 1 := by simp [mEnv]
    rw [hm0, pow_zero, mul_one, mul_one] at this
    exact (le_abs_self _).trans (this.trans (le_max_right _ _))

end GaussianLean

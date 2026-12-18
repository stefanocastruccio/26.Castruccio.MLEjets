import GaussianLean.Lattice.FoldingGeneral

/-!
# `lem:symS`: folded score symbols from log-score bounds, uniformly in `h`

`symS_logScore`: let `c(1+|η|_∞)^{-s} ≤ f ≤ C(1+|η|_∞)^{-s}` (`s > d`), `f` differentiable off the origin with
`‖∇f‖ ≤ Bw₁f`, and let `ℓ_h` (a log-score, possibly depending on `h`) be differentiable off the origin with
`|ℓ_h| ≤ A w_γ Λ_h^k`, `‖∇ℓ_h‖ ≤ A w_γ w₁ Λ_h^k`. Then there is one `K` such that for every `0 < h ≤ 1` and
`ω ∉ Λ_h^*` the folded symbol `s = (ℓ_h f)_h / f_h` satisfies `|s| ≤ K m_γ Λ̄_h^k` and `‖∇s‖ ≤ K m_γ Λ̄_h^k m₁`.

* `k = 0`, `ℓ = ∂_{θ_j} log f`, `γ = γ_j`: `|s_j| ≤ Cm_{γ_j}`, `|∇s_j| ≤ Cm_{γ_j}m₁`;
* `k = 1`, `γ = 0`, `ℓ_h = κ_h = b + 2log(1/h)` (`b = ∂_β log f`): `|s_β| ≤ CΛ̄_h`, `|∇s_β| ≤ CΛ̄_hm₁`
  (`symS_beta`), from `|b + 2log(1+|η|)| ≤ C_b` and `‖∇b‖ ≤ C_b w₁` via `abs_kappa_le` (`|κ_h| ≤ (C_b+2)Λ_h`).
-/

namespace GaussianLean

open Real

variable {d : ℕ}

/-- `|b + 2log(1/h)| ≤ (C_b + 2) Λ_h(η)` if `|b + 2log(1+|η|)| ≤ C_b` (`h > 0`, `C_b ≥ 0`). -/
lemma abs_kappa_le {b Cb h : ℝ} (hh : 0 < h) (hCb : 0 ≤ Cb) {η : Fin d → ℝ}
    (hb : |b + 2 * Real.log (1 + ‖η‖)| ≤ Cb) : |b + 2 * Real.log (1 / h)| ≤ (Cb + 2) * lamH h η := by
  have e : b + 2 * Real.log (1 / h) = (b + 2 * Real.log (1 + ‖η‖)) - 2 * Real.log (h * (1 + ‖η‖)) := by
    rw [Real.log_mul hh.ne' (by positivity), one_div, Real.log_inv]; ring
  have hl := one_le_lamH h η
  unfold lamH at hl ⊢
  rw [e]
  calc |(b + 2 * Real.log (1 + ‖η‖)) - 2 * Real.log (h * (1 + ‖η‖))|
      ≤ |b + 2 * Real.log (1 + ‖η‖)| + |2 * Real.log (h * (1 + ‖η‖))| := abs_sub _ _
    _ ≤ Cb + 2 * |Real.log (h * (1 + ‖η‖))| := by rw [abs_mul, abs_two]; linarith
    _ ≤ (Cb + 2) * (1 + |Real.log (h * (1 + ‖η‖))|) := by nlinarith [abs_nonneg (Real.log (h * (1 + ‖η‖)))]

/-- **`lem:symS`, log-score form, uniform in `h`** (see the module docstring). -/
theorem symS_logScore {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {ℓ : ℝ → (Fin d → ℝ) → ℝ} {ℓ' : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {A B γ c C s : ℝ} (k : ℕ) (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η)
    (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s) (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (hf : ∀ η, η ≠ 0 → HasFDerivAt f (f' η) η) (hf' : ∀ η, η ≠ 0 → ‖f' η‖ ≤ B * wEnv 1 η * f η)
    (hℓ : ∀ h, 0 < h → h ≤ 1 → ∀ η, η ≠ 0 → HasFDerivAt (ℓ h) (ℓ' h η) η)
    (hℓb : ∀ h, 0 < h → h ≤ 1 → ∀ η, |ℓ h η| ≤ A * wEnv γ η * lamH h η ^ k)
    (hℓ'b : ∀ h, 0 < h → h ≤ 1 → ∀ η, η ≠ 0 → ‖ℓ' h η‖ ≤ A * wEnv γ η * wEnv 1 η * lamH h η ^ k) :
    ∃ K, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ ω, ω ∉ dualLattice h →
      |foldSum h (fun η => ℓ h η * f η) ω / foldSum h f ω| ≤
        K * mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k ∧
      ∃ L : (Fin d → ℝ) →L[ℝ] ℝ,
        HasFDerivAt (fun y => foldSum h (fun η => ℓ h η * f η) y / foldSum h f y) L ω ∧
        ‖L‖ ≤ K * mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k * mEnv h 1 ω := by
  set ε := (s - d) / (k + 1)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hkε : (d : ℝ) < s - k * ε := by
    have : (k : ℝ) * ε < s - d := by
      simp only [ε]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  set A' := A * (1 + B)
  have hA' : 0 ≤ A' := by positivity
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
  have hmx : 0 ≤ max B 1 := le_trans zero_le_one (le_max_right _ _)
  refine ⟨A' * K1 * (1 + max B 1), by positivity, fun h hh hh1 ω hω => ?_⟩
  have hpk : ∀ η : Fin d → ℝ, 0 ≤ lamH h η ^ k := fun η => pow_nonneg (by linarith [one_le_lamH h η]) k
  obtain ⟨hv, L, hL, hLb⟩ := symS_general (f := f) (g := fun η => ℓ h η * f η)
    (f' := f') (g' := fun η => if η = 0 then 0 else ℓ h η • f' η + f η • ℓ' h η) (A := A') (γ := γ) (ε := ε)
    k hc hlo hhi hε hkε hh hh1 hA' hB hγ hf hf'
    (fun η hη => by simp only [hη, ↓reduceIte]; exact (hℓ h hh hh1 η hη).mul (hf η hη))
    (fun η => by
      rw [abs_mul, abs_of_nonneg (hf0 η)]
      have h1 := hℓb h hh hh1 η
      have : A * wEnv γ η * lamH h η ^ k ≤ A' * wEnv γ η * lamH h η ^ k := by
        have := wEnv_nonneg γ η; have := hpk η
        simp only [A']; gcongr; nlinarith
      exact mul_le_mul_of_nonneg_right (h1.trans this) (hf0 η))
    (fun η => by
      by_cases hη : η = 0
      · simp only [hη, ↓reduceIte, norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA' (wEnv_nonneg _ _)) (wEnv_nonneg _ _)) (hpk 0))
          (hf0 0)
      · simp only [hη, ↓reduceIte]
        have h1 := hℓb h hh hh1 η
        have h2 := hℓ'b h hh hh1 η hη
        have h3 := hf' η hη
        have hw := wEnv_nonneg γ η; have hw1 := wEnv_nonneg 1 η; have hp := hpk η; have hf := hf0 η
        calc ‖ℓ h η • f' η + f η • ℓ' h η‖ ≤ |ℓ h η| * ‖f' η‖ + f η * ‖ℓ' h η‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf]
          _ ≤ (A * wEnv γ η * lamH h η ^ k) * (B * wEnv 1 η * f η) +
                f η * (A * wEnv γ η * wEnv 1 η * lamH h η ^ k) := by gcongr
          _ = A' * wEnv γ η * wEnv 1 η * lamH h η ^ k * f η := by simp only [A']; ring) hω
  have hm := mEnv_nonneg h γ ω
  have hm1 := mEnv_nonneg h 1 ω
  have hLB : 0 ≤ LambdaBar h (dualLattice h) ω ^ k :=
    pow_nonneg (le_trans zero_le_one (one_le_LambdaBar h _ ω)) k
  refine ⟨hv.trans ?_, L, hL, hLb.trans_eq (by ring)⟩
  have : A' * K1 ≤ A' * K1 * (1 + max B 1) := by
    have := mul_nonneg hA' hK1; nlinarith
  have := mul_nonneg hm hLB
  calc A' * K1 * mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k
      = (A' * K1) * (mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k) := by ring
    _ ≤ (A' * K1 * (1 + max B 1)) * (mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k) := by gcongr
    _ = _ := by ring

lemma wEnv_zero' (η : Fin d → ℝ) : wEnv 0 η = 1 := by simp [wEnv]

lemma mEnv_zero' (h : ℝ) (ω : Fin d → ℝ) : mEnv h 0 ω = 1 := by simp [mEnv]

/-- **`lem:symS` for `s_j`**: `|∂_{θ_j} log f| ≤ A w_γ`, `‖∇∂_{θ_j} log f‖ ≤ A w_γ w₁` give, uniformly in `0 < h ≤ 1`,
`|s_j| ≤ K m_γ` and `‖∇s_j‖ ≤ K m_γ m₁` off `Λ_h^*`, `s_j = (∂_{θ_j} f)_h / f_h`. -/
theorem symS_theta {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {b : (Fin d → ℝ) → ℝ} {b' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {A B γ c C s : ℝ} (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η)
    (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s) (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (hf : ∀ η, η ≠ 0 → HasFDerivAt f (f' η) η) (hf' : ∀ η, η ≠ 0 → ‖f' η‖ ≤ B * wEnv 1 η * f η)
    (hb : ∀ η, η ≠ 0 → HasFDerivAt b (b' η) η) (hbb : ∀ η, |b η| ≤ A * wEnv γ η)
    (hb'b : ∀ η, η ≠ 0 → ‖b' η‖ ≤ A * wEnv γ η * wEnv 1 η) :
    ∃ K, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ ω, ω ∉ dualLattice h →
      |foldSum h (fun η => b η * f η) ω / foldSum h f ω| ≤ K * mEnv h γ ω ∧
      ∃ L : (Fin d → ℝ) →L[ℝ] ℝ,
        HasFDerivAt (fun y => foldSum h (fun η => b η * f η) y / foldSum h f y) L ω ∧
        ‖L‖ ≤ K * mEnv h γ ω * mEnv h 1 ω := by
  obtain ⟨K, hK, hb⟩ := symS_logScore (ℓ := fun _ => b) (ℓ' := fun _ => b') 0 hc hlo hhi hs hA hB hγ hf hf'
    (fun _ _ _ η hη => hb η hη) (fun _ _ _ η => by simpa using hbb η)
    (fun _ _ _ η hη => by simpa using hb'b η hη)
  exact ⟨K, hK, fun h hh hh1 ω hω => by simpa using hb h hh hh1 ω hω⟩

/-- **`lem:symS` for `s_β`**: with `b = ∂_β log f`, `|b + 2log(1+|η|)| ≤ C_b` and `‖∇b‖ ≤ C_b w₁`
(Assumption F(i), (iii)), the centred score `κ_h = b + 2log(1/h)` gives, uniformly in `0 < h ≤ 1`,
`|s_β| ≤ KΛ̄_h` and `‖∇s_β‖ ≤ KΛ̄_h m₁` off `Λ_h^*`, `s_β = (κ_h f)_h / f_h`. -/
theorem symS_beta {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {b : (Fin d → ℝ) → ℝ} {b' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {B Cb c C s : ℝ} (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η)
    (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s) (hB : 0 ≤ B) (hCb : 0 ≤ Cb)
    (hf : ∀ η, η ≠ 0 → HasFDerivAt f (f' η) η) (hf' : ∀ η, η ≠ 0 → ‖f' η‖ ≤ B * wEnv 1 η * f η)
    (hb : ∀ η, η ≠ 0 → HasFDerivAt b (b' η) η) (hbb : ∀ η, |b η + 2 * Real.log (1 + ‖η‖)| ≤ Cb)
    (hb'b : ∀ η, η ≠ 0 → ‖b' η‖ ≤ Cb * wEnv 1 η) :
    ∃ K, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ ω, ω ∉ dualLattice h →
      |foldSum h (fun η => (b η + 2 * Real.log (1 / h)) * f η) ω / foldSum h f ω| ≤
        K * LambdaBar h (dualLattice h) ω ∧
      ∃ L : (Fin d → ℝ) →L[ℝ] ℝ,
        HasFDerivAt (fun y => foldSum h (fun η => (b η + 2 * Real.log (1 / h)) * f η) y / foldSum h f y) L ω ∧
        ‖L‖ ≤ K * LambdaBar h (dualLattice h) ω * mEnv h 1 ω := by
  obtain ⟨K, hK, hmain⟩ := symS_logScore (ℓ := fun h η => b η + 2 * Real.log (1 / h)) (ℓ' := fun _ => b')
    (A := Cb + 2) (γ := 0) 1 hc hlo hhi hs (by linarith) hB le_rfl hf hf'
    (fun _ _ _ η hη => (hb η hη).add_const _)
    (fun h hh _ η => by rw [wEnv_zero', mul_one, pow_one]; exact abs_kappa_le hh hCb (hbb η))
    (fun h _ _ η hη => by
      rw [wEnv_zero', mul_one, pow_one]
      have := one_le_lamH h η
      calc ‖b' η‖ ≤ Cb * wEnv 1 η := hb'b η hη
        _ ≤ (Cb + 2) * wEnv 1 η * lamH h η := by
          have h1 : Cb * wEnv 1 η ≤ Cb * wEnv 1 η * lamH h η :=
            le_mul_of_one_le_right (mul_nonneg hCb (wEnv_nonneg 1 η)) this
          have h2 : Cb * wEnv 1 η * lamH h η ≤ (Cb + 2) * wEnv 1 η * lamH h η :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (wEnv_nonneg 1 η)) (by linarith)
          linarith)
  refine ⟨K, hK, fun h hh hh1 ω hω => ?_⟩
  obtain ⟨h1, L, hL, hLb⟩ := hmain h hh hh1 ω hω
  rw [mEnv_zero', mul_one, pow_one] at h1 hLb
  exact ⟨h1, L, hL, hLb⟩

end GaussianLean

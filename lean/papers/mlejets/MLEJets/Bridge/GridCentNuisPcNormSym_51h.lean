import MLEJets.Bridge.GridCentNuisPaperK0_K51d

/-!
# `lem:pc-norm`, pointwise part: the centred folded scores at `η*` and at `η₀`

Paper: `supp/part3.tex`, `lem:pc-norm` (l.586–593), whose proof uses `thm:nuislan`(a):
`Δ_h{Ĩ_h(η*) - Ĩ_h(η₀)}Δ_h → 0`. Here the Whittle-information half of that display is reduced to a pointwise bound
on the centred folded scores `s_a(η) = (∂_{A_he_a}f_{ϑ₀,η})_h / (f_{ϑ₀,η})_h` (`centSym (L η)`):

* `fold_ell_bound`: `lem:foldS` with a constant independent of the amplitude and of the weight exponent:
  `|(ℓf)_h| ≤ K A m_γ Λ̄_h^k f_h` whenever `|ℓ| ≤ A w_γ Λ_h^k` (and the aliases are summable).
* `fold_quot_sub_le`: for `f` with the two-sided power bounds, `|Δ| ≤ B w_{γ'}`, `|p_i| ≤ A w_{γ_a}Λ_h^k` and
  `|p₁-p₀| ≤ A w_{γ_a+γ'}Λ_h^k`: `|(e^Δp₁f)_h/(e^Δf)_h - (p₀f)_h/f_h| ≤ K m_{γ_a+γ'}Λ̄_h^k`.
* `AssHS.abs_pd_centLin_sub_le_w`: Assumption H(i) gives `|∂_{A_he_a}L_η - ∂_{A_he_a}L_{η₀}| ≤ C_N‖η-η₀‖
  w_{γ_a+γ'}Λ_h^{k_a}` (keeping the factor `w_{γ'}`, which `AssHS.abs_pd_centLin_sub_le` drops).
* **`AssHS.centSym_sub_le`**: `|s_a(η) - s_a(η₀)| ≤ K M^h_a m_{γ'}` for `η ∈ H`, all `0 < h ≤ 1`, all `ω`.

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

/-- `lem:foldS` with `e = 0`: one constant `K` (depending on `c, C, s, k, d` only) with
`|(ℓf)_h| ≤ K A m_γ Λ̄_h^k f_h` whenever `|ℓ| ≤ A w_γ Λ_h^k`; the aliases of `ℓf` are summable. -/
lemma fold_ell_bound {f : (Fin d → ℝ) → ℝ} {c C s : ℝ} (k : ℕ) (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s) :
    ∃ K, 0 ≤ K ∧ ∀ (ℓ : (Fin d → ℝ) → ℝ) (A γ h : ℝ), 0 ≤ A → 0 ≤ γ → 0 < h → h ≤ 1 →
      (∀ η, |ℓ η| ≤ A * GaussianLean.wEnv γ η * lamH h η ^ k) → ∀ ω,
      Summable (fun q : Fin d → ℤ => ℓ (ω + (2 * π / h) • intVec q) * f (ω + (2 * π / h) • intVec q)) ∧
      |foldSum h (fun η => ℓ η * f η) ω| ≤
        K * A * mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k * foldSum h f ω := by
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
  refine ⟨K1, hK1, fun ℓ A γ h hA hγ hh hh1 hℓb ω => ?_⟩
  obtain ⟨hsum, hvb⟩ := foldS (g := fun η => ℓ η * f η) (e := 0) (e₀ := 0) (K := 0) (γ := γ) (A := A) (ε := ε)
    k hc hlo hhi hγ le_rfl le_rfl hε le_rfl hA hkε hh hh1 (by simp) (fun η => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 η), zero_mul, Real.exp_zero, mul_one]
      exact mul_le_mul_of_nonneg_right (hℓb η) (hf0 η)) ω
  refine ⟨hsum.of_norm, ?_⟩
  have e : foldSum h (fun η => ℓ η * f η) ω = ∑' q : Fin d → ℤ, ℓ (ω + (2 * π / h) • intVec q) *
      f (ω + (2 * π / h) • intVec q) := rfl
  rw [e, ← Real.norm_eq_abs]
  refine hvb.trans (le_of_eq ?_)
  ring

lemma abs_exp_sub_one_le_mul_51h (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  · rw [abs_of_nonpos hx, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 hx])]
    have h1 := Real.add_one_le_exp x
    have h2 := mul_le_mul_of_nonneg_left (Real.one_le_exp (show 0 ≤ -x by linarith)) (show 0 ≤ -x by linarith)
    nlinarith

/-- `|e^x - 1| ≤ e^B|x|` for `|x| ≤ B`. -/
lemma abs_exp_sub_one_le_of_abs_le {x B : ℝ} (hx : |x| ≤ B) : |Real.exp x - 1| ≤ Real.exp B * |x| := by
  have h1 := abs_exp_sub_one_le_mul_51h x
  have h2 : Real.exp |x| ≤ Real.exp B := Real.exp_le_exp.2 hx
  calc |Real.exp x - 1| ≤ |x| * Real.exp |x| := h1
    _ ≤ |x| * Real.exp B := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = _ := by ring

/-- **The quotient of folded sums under a perturbation of the density** (see the module docstring). -/
theorem fold_quot_sub_le {f : (Fin d → ℝ) → ℝ} {c C s : ℝ} (k : ℕ) (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s)
    {γa γ' A B : ℝ} (hγa : 0 ≤ γa) (hγ' : 0 ≤ γ') (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ K, 0 ≤ K ∧ ∀ (Δ : (Fin d → ℝ) → ℝ) (p0 p1 : ℝ → (Fin d → ℝ) → ℝ),
      (∀ η, |Δ η| ≤ B * GaussianLean.wEnv γ' η) →
      (∀ h, 0 < h → h ≤ 1 → ∀ η, |p0 h η| ≤ A * GaussianLean.wEnv γa η * lamH h η ^ k) →
      (∀ h, 0 < h → h ≤ 1 → ∀ η, |p1 h η| ≤ A * GaussianLean.wEnv γa η * lamH h η ^ k) →
      (∀ h, 0 < h → h ≤ 1 → ∀ η, |p1 h η - p0 h η| ≤ A * GaussianLean.wEnv (γa + γ') η * lamH h η ^ k) →
      ∀ h, 0 < h → h ≤ 1 → ∀ ω,
        |foldSum h (fun η => (Real.exp (Δ η) * p1 h η) * f η) ω / foldSum h (fun η => Real.exp (Δ η) * f η) ω -
          foldSum h (fun η => p0 h η * f η) ω / foldSum h f ω| ≤
        K * mEnv h (γa + γ') ω * LambdaBar h (dualLattice h) ω ^ k := by
  obtain ⟨Kk, hKk, hfk⟩ := fold_ell_bound k hc hlo hhi hs
  obtain ⟨K0, hK0, hf0'⟩ := fold_ell_bound 0 hc hlo hhi hs
  have hf0 : ∀ η, 0 ≤ f η := fun η => le_trans (by positivity) (hlo η)
  set eB := Real.exp B
  have heB : 0 < eB := Real.exp_pos _
  set A1 := eB * B * A + A
  have hA1 : 0 ≤ A1 := by positivity
  refine ⟨eB * (Kk * A1 + Kk * A * (K0 * (eB * B))), by positivity, ?_⟩
  intro Δ p0 p1 hΔ hp0 hp1 hp10 h hh hh1 ω
  have hw' : ∀ η : Fin d → ℝ, 0 ≤ GaussianLean.wEnv γ' η := fun η => GaussianLean.wEnv_nonneg _ _
  have hw'1 : ∀ η : Fin d → ℝ, GaussianLean.wEnv γ' η ≤ 1 := fun η => by
    unfold GaussianLean.wEnv
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg η]) (by linarith)
  have hΔB : ∀ η, |Δ η| ≤ B := fun η => (hΔ η).trans (mul_le_of_le_one_right hB (hw'1 η))
  have hl1 : ∀ η : Fin d → ℝ, 1 ≤ lamH h η := fun η => one_le_lamH h η
  have hFpos : 0 < foldSum h f ω := foldSum_pos hc hlo hhi hs hh ω
  set F := foldSum h f ω
  -- the four folded sums, as `ℓ f`
  -- (1) `f` itself
  obtain ⟨hsF, -⟩ := hfk (fun _ => 1) 1 0 h zero_le_one le_rfl hh hh1 (fun η => by
    rw [abs_one, GaussianLean.wEnv_zero', mul_one, one_mul]; exact one_le_pow₀ (hl1 η)) ω
  -- (2) `e^Δ f`
  obtain ⟨hsG, -⟩ := hfk (fun η => Real.exp (Δ η)) eB 0 h heB.le le_rfl hh hh1 (fun η => by
    rw [abs_of_pos (Real.exp_pos _), GaussianLean.wEnv_zero', mul_one]
    exact (Real.exp_le_exp.2 ((le_abs_self _).trans (hΔB η))).trans
      (le_mul_of_one_le_right heB.le (one_le_pow₀ (hl1 η)))) ω
  -- (3) `(e^Δ - 1) f`
  obtain ⟨-, hbU⟩ := hf0' (fun η => Real.exp (Δ η) - 1) (eB * B) γ' h (by positivity) hγ' hh hh1 (fun η => by
    rw [pow_zero, mul_one]
    calc |Real.exp (Δ η) - 1| ≤ eB * |Δ η| := abs_exp_sub_one_le_of_abs_le (hΔB η)
      _ ≤ eB * (B * GaussianLean.wEnv γ' η) := mul_le_mul_of_nonneg_left (hΔ η) heB.le
      _ = _ := by ring) ω
  -- (4) `p₀ f`
  obtain ⟨hsN0, hbN0⟩ := hfk (p0 h) A γa h hA hγa hh hh1 (hp0 h hh hh1) ω
  -- (5) `(e^Δp₁ - p₀) f`
  obtain ⟨-, hbT⟩ := hfk (fun η => Real.exp (Δ η) * p1 h η - p0 h η) A1 (γa + γ') h hA1 (by linarith) hh hh1
    (fun η => by
      have e1 : Real.exp (Δ η) * p1 h η - p0 h η = (Real.exp (Δ η) - 1) * p1 h η + (p1 h η - p0 h η) := by ring
      rw [e1]
      have a1 : |Real.exp (Δ η) - 1| ≤ eB * (B * GaussianLean.wEnv γ' η) :=
        (abs_exp_sub_one_le_of_abs_le (hΔB η)).trans (mul_le_mul_of_nonneg_left (hΔ η) heB.le)
      have a2 := hp1 h hh hh1 η
      have a3 := hp10 h hh hh1 η
      have hwa := GaussianLean.wEnv_nonneg γa η
      have hlk : 0 ≤ lamH h η ^ k := pow_nonneg (le_trans zero_le_one (hl1 η)) _
      have hb0 : 0 ≤ eB * (B * GaussianLean.wEnv γ' η) := by have := hw' η; positivity
      rw [GaussianLean.wEnv_add] at a3 ⊢
      calc |(Real.exp (Δ η) - 1) * p1 h η + (p1 h η - p0 h η)|
          ≤ |Real.exp (Δ η) - 1| * |p1 h η| + |p1 h η - p0 h η| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ eB * (B * GaussianLean.wEnv γ' η) * (A * GaussianLean.wEnv γa η * lamH h η ^ k) +
            A * (GaussianLean.wEnv γa η * GaussianLean.wEnv γ' η) * lamH h η ^ k := by
            gcongr
        _ = A1 * (GaussianLean.wEnv γa η * GaussianLean.wEnv γ' η) * lamH h η ^ k := by ring) ω
  -- linearity of the folded sums
  have hsG' : Summable fun q : Fin d → ℤ => Real.exp (Δ (ω + (2 * π / h) • intVec q)) *
      f (ω + (2 * π / h) • intVec q) := hsG
  have hsF' : Summable fun q : Fin d → ℤ => f (ω + (2 * π / h) • intVec q) := by simpa using hsF
  have eU : foldSum h (fun η => (Real.exp (Δ η) - 1) * f η) ω = foldSum h (fun η => Real.exp (Δ η) * f η) ω - F := by
    show (∑' q : Fin d → ℤ, (Real.exp (Δ (ω + (2 * π / h) • intVec q)) - 1) * f (ω + (2 * π / h) • intVec q)) =
      (∑' q : Fin d → ℤ, Real.exp (Δ (ω + (2 * π / h) • intVec q)) * f (ω + (2 * π / h) • intVec q)) -
      ∑' q : Fin d → ℤ, f (ω + (2 * π / h) • intVec q)
    rw [← hsG'.tsum_sub hsF']
    congr 1; funext q; ring
  -- the numerator at `η`: `(e^Δp₁f)_h = (p₀f)_h + ((e^Δp₁-p₀)f)_h`
  have hsT : Summable fun q : Fin d → ℤ => (Real.exp (Δ (ω + (2 * π / h) • intVec q)) *
      p1 h (ω + (2 * π / h) • intVec q) - p0 h (ω + (2 * π / h) • intVec q)) * f (ω + (2 * π / h) • intVec q) := by
    obtain ⟨hs5, -⟩ := hfk (fun η => Real.exp (Δ η) * p1 h η - p0 h η) A1 (γa + γ') h hA1 (by linarith) hh hh1
      (fun η => by
        have e1 : Real.exp (Δ η) * p1 h η - p0 h η = (Real.exp (Δ η) - 1) * p1 h η + (p1 h η - p0 h η) := by ring
        rw [e1]
        have a1 : |Real.exp (Δ η) - 1| ≤ eB * (B * GaussianLean.wEnv γ' η) :=
          (abs_exp_sub_one_le_of_abs_le (hΔB η)).trans (mul_le_mul_of_nonneg_left (hΔ η) heB.le)
        have a2 := hp1 h hh hh1 η
        have a3 := hp10 h hh hh1 η
        have hwa := GaussianLean.wEnv_nonneg γa η
        have hlk : 0 ≤ lamH h η ^ k := pow_nonneg (le_trans zero_le_one (hl1 η)) _
        have hb0 : 0 ≤ eB * (B * GaussianLean.wEnv γ' η) := by have := hw' η; positivity
        rw [GaussianLean.wEnv_add] at a3 ⊢
        calc |(Real.exp (Δ η) - 1) * p1 h η + (p1 h η - p0 h η)|
            ≤ |Real.exp (Δ η) - 1| * |p1 h η| + |p1 h η - p0 h η| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ eB * (B * GaussianLean.wEnv γ' η) * (A * GaussianLean.wEnv γa η * lamH h η ^ k) +
              A * (GaussianLean.wEnv γa η * GaussianLean.wEnv γ' η) * lamH h η ^ k := by
              gcongr
          _ = A1 * (GaussianLean.wEnv γa η * GaussianLean.wEnv γ' η) * lamH h η ^ k := by ring) ω
    exact hs5
  have eN1 : foldSum h (fun η => (Real.exp (Δ η) * p1 h η) * f η) ω =
      foldSum h (fun η => p0 h η * f η) ω + foldSum h (fun η => (Real.exp (Δ η) * p1 h η - p0 h η) * f η) ω := by
    show (∑' q : Fin d → ℤ, (Real.exp (Δ (ω + (2 * π / h) • intVec q)) * p1 h (ω + (2 * π / h) • intVec q)) *
        f (ω + (2 * π / h) • intVec q)) = (∑' q : Fin d → ℤ, p0 h (ω + (2 * π / h) • intVec q) *
        f (ω + (2 * π / h) • intVec q)) + ∑' q : Fin d → ℤ, (Real.exp (Δ (ω + (2 * π / h) • intVec q)) *
          p1 h (ω + (2 * π / h) • intVec q) - p0 h (ω + (2 * π / h) • intVec q)) * f (ω + (2 * π / h) • intVec q)
    rw [← hsN0.tsum_add hsT]
    congr 1; funext q; ring
  -- lower bound `(e^Δf)_h ≥ e^{-B}f_h`
  have hGlo : Real.exp (-B) * F ≤ foldSum h (fun η => Real.exp (Δ η) * f η) ω := by
    show Real.exp (-B) * ∑' q : Fin d → ℤ, f (ω + (2 * π / h) • intVec q) ≤
      ∑' q : Fin d → ℤ, Real.exp (Δ (ω + (2 * π / h) • intVec q)) * f (ω + (2 * π / h) • intVec q)
    rw [← tsum_mul_left]
    have hlow : ∀ η, -B ≤ Δ η := fun η => by
      have := neg_abs_le (Δ η); have := hΔB η; linarith
    refine Summable.tsum_le_tsum (fun q => mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (hlow _)) (hf0 _)) (hsF'.mul_left _) hsG'
  set G := foldSum h (fun η => Real.exp (Δ η) * f η) ω
  set N0 := foldSum h (fun η => p0 h η * f η) ω
  set T := foldSum h (fun η => (Real.exp (Δ η) * p1 h η - p0 h η) * f η) ω
  set U := foldSum h (fun η => (Real.exp (Δ η) - 1) * f η) ω
  have hGpos : 0 < G := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hFpos) hGlo
  rw [eN1]
  -- `(N₀+T)/G - N₀/F = (T - (N₀/F)U)/G`
  have hkey : (N0 + T) / G - N0 / F = (T - N0 / F * U) / G := by
    rw [eU]; field_simp; ring
  rw [hkey, abs_div, abs_of_pos hGpos, div_le_iff₀ hGpos]
  set mk := LambdaBar h (dualLattice h) ω ^ k
  have hmk : 0 ≤ mk := pow_nonneg (le_trans zero_le_one (one_le_LambdaBar _ _ _)) _
  have hma := mEnv_nonneg (d := d) h γa ω
  have hm' := mEnv_nonneg (d := d) h γ' ω
  have hT : |T| ≤ Kk * A1 * mEnv h (γa + γ') ω * mk * F := hbT
  have hN0F : |N0 / F| ≤ Kk * A * mEnv h γa ω * mk := by
    rw [abs_div, abs_of_pos hFpos, div_le_iff₀ hFpos]; exact hbN0
  have hU : |U| ≤ K0 * (eB * B) * mEnv h γ' ω * 1 * F := by simpa using hbU
  have hGF : F ≤ eB * G := by
    have : Real.exp (-B) * eB = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left hGlo heB.le]
  calc |T - N0 / F * U| ≤ |T| + |N0 / F| * |U| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ Kk * A1 * mEnv h (γa + γ') ω * mk * F +
        (Kk * A * mEnv h γa ω * mk) * (K0 * (eB * B) * mEnv h γ' ω * 1 * F) := by
        gcongr
    _ = (Kk * A1 + Kk * A * (K0 * (eB * B))) * (mEnv h (γa + γ') ω * mk) * F := by
        rw [mEnv_add]; ring
    _ ≤ (Kk * A1 + Kk * A * (K0 * (eB * B))) * (mEnv h (γa + γ') ω * mk) * (eB * G) := by
        gcongr
        exact mul_nonneg (by positivity) (mul_nonneg (mEnv_nonneg _ _ _) hmk)
    _ = eB * (Kk * A1 + Kk * A * (K0 * (eB * B))) * mEnv h (γa + γ') ω * mk * G := by ring

section nuis

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

lemma AssHS.γ'_nonneg_51h (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) : 0 ≤ γ' := by
  have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  linarith

/-- Assumption H(i): `|L_η - L_{η₀}| ≤ C_N‖η-η₀‖w_{γ'}` on `U`. -/
lemma AssHS.abs_L_sub_le_51h (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) {x : Jet p} (hx : x ∈ U)
    {e : P3Vec r} (he : e ∈ H) (ω : Fin d → ℝ) :
    |L e x ω - L η0 x ω| ≤ CN * ‖e - η0‖ * GaussianLean.wEnv γ' ω := by
  have hmvt := hH.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun e' => L e' x ω)
    (f' := fun e' => dηL e' x ω) (C := CN * Partials19b.wEnv γ' ω)
    (fun e' he' => (hH.hasDeriv_L x hx e' he' ω).hasFDerivWithinAt)
    (fun e' he' => hH.bd_L x hx e' he' ω) (hH.H_sub hH.η0_mem) (hH.H_sub he)
  rw [Real.norm_eq_abs] at hmvt
  have hw := wEnvE_le_wEnv hH.γ'_nonneg_51h ω
  have hCN := hH.CN_nonneg
  calc |L e x ω - L η0 x ω| ≤ CN * Partials19b.wEnv γ' ω * ‖e - η0‖ := hmvt
    _ ≤ CN * GaussianLean.wEnv γ' ω * ‖e - η0‖ := by gcongr
    _ = _ := by ring

/-- **The centred raw scores at `η` and `η₀` differ by `C_N‖η-η₀‖w_{γ_a+γ'}Λ_h^{k_a}`** (Assumption H(i), keeping
the factor `w_{γ'}`). -/
lemma AssHS.abs_pd_centLin_sub_le_w (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (h : ℝ) {y : Jet p} (hy : y ∈ U) {η : P3Vec r} (hη : η ∈ H) (a : Fin (p + 2)) (ω : Fin d → ℝ) :
    |pd (L η) y (centLin h (EuclideanSpace.single a 1)) ω -
        pd (L η0) y (centLin h (EuclideanSpace.single a 1)) ω| ≤
      CN * ‖η - η0‖ * (GaussianLean.wEnv (cgam γ a + γ') ω * lamH h ω ^ ck a) := by
  have hd : ∀ e ∈ H, DifferentiableAt ℝ (fun z => L e z ω) y := fun e he =>
    (((hH.F e he).smooth ω).contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hη0 := hH.η0_mem
  have hCN := hH.CN_nonneg
  have hγ' := hH.γ'_nonneg_51h
  have hl := one_le_lamH h ω
  have hwE := wEnvE_le_wEnv hγ' ω
  have hw0 := GaussianLean.wEnv_nonneg γ' ω
  have hD0 : 0 ≤ ‖η - η0‖ := norm_nonneg _
  induction a using Fin.cases with
  | zero =>
    rw [pd_centLin_tau (hd η hη) (hH.logScale η hη), pd_centLin_tau (hd η0 hη0) (hH.logScale η0 hη0),
      sub_self, abs_zero]
    have := GaussianLean.wEnv_nonneg (cgam γ 0 + γ') ω
    positivity
  | succ b =>
    induction b using Fin.lastCases with
    | last =>
      rw [pd_centLin_beta (hd η hη) (hH.logScale η hη), pd_centLin_beta (hd η0 hη0) (hH.logScale η0 hη0),
        add_sub_add_right_eq_sub, cgam_beta, ck_beta, zero_add, pow_one]
      have hB : ∀ e ∈ H', ‖dηpd e y eBe ω‖ ≤ CN * GaussianLean.wEnv γ' ω := fun e he =>
        (hH.bd_be y hy e he ω).trans (mul_le_mul_of_nonneg_left hwE hCN)
      have := hH.abs_pd_sub_le hy (hH.H_sub hη) (hH.H_sub hη0) eBe ω hB
      calc _ ≤ CN * GaussianLean.wEnv γ' ω * ‖η - η0‖ := this
        _ ≤ CN * GaussianLean.wEnv γ' ω * ‖η - η0‖ * lamH h ω := le_mul_of_one_le_right (by positivity) hl
        _ = _ := by ring
    | cast j =>
      rw [pd_centLin_theta (hd η hη) (hH.logScale η hη), pd_centLin_theta (hd η0 hη0) (hH.logScale η0 hη0),
        cgam_theta, ck_theta, pow_zero, mul_one]
      have hγj : 0 ≤ γ j := ((hH.F η0 hη0).order j).1
      have hB : ∀ e ∈ H', ‖dηpd e y (eTh j) ω‖ ≤ CN * GaussianLean.wEnv (γ j + γ') ω := fun e he => by
        refine (hH.bd_th y hy e he j ω).trans (mul_le_mul_of_nonneg_left ?_ hCN)
        rw [GaussianLean.wEnv_add, mul_comm]
        exact mul_le_mul (wEnvE_le_wEnv hγj ω) hwE (Partials19b.wEnv_nonneg _ _)
          (GaussianLean.wEnv_nonneg _ _)
      have := hH.abs_pd_sub_le hy (hH.H_sub hη) (hH.H_sub hη0) (eTh j) ω hB
      calc _ ≤ CN * GaussianLean.wEnv (γ j + γ') ω * ‖η - η0‖ := this
        _ = _ := by ring

/-- **`lem:pc-norm`, pointwise**: `|s_a(η) - s_a(η₀)| ≤ KM^h_am_{γ'}` for `η ∈ H`, `0 < h ≤ 1`, all `ω`, all `a`
(`s_a(η) = centSym (L η) x₀ h a`, the centred folded score of `ϑ ↦ f_{ϑ,η}` at `ϑ₀`). -/
theorem AssHS.centSym_sub_le (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    {ηs : P3Vec r} (hηs : ηs ∈ H) :
    ∃ K, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ a ω,
      |centSym (L ηs) x₀ h a ω - centSym (L η0) x₀ h a ω| ≤ K * centEnv γ h a ω * mEnv h γ' ω := by
  have hE := hH.E η0 hH.η0_mem
  have hF := hH.F η0 hH.η0_mem
  obtain ⟨c, C, hc, hC, hb⟩ := assE_sup hE
  have hs : (d : ℝ) < 2 * x₀.2.2 := by linarith [hE.decay]
  obtain ⟨A, hA, hpd⟩ := hH.abs_pd_centLin_le_unif hU
  have hγ' := hH.γ'_nonneg_51h
  have hCN := hH.CN_nonneg
  set D := ‖ηs - η0‖
  have hD : 0 ≤ D := norm_nonneg _
  set A' := A + CN * D
  have hA' : 0 ≤ A' := by positivity
  have hγ : ∀ j, 0 ≤ γ j := fun j => (hF.order j).1
  have hfold : ∀ a : Fin (p + 2), ∃ K, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ ω,
      |centSym (L ηs) x₀ h a ω - centSym (L η0) x₀ h a ω| ≤
        K * mEnv h (cgam γ a + γ') ω * LambdaBar h (dualLattice h) ω ^ ck a := by
    intro a
    obtain ⟨K, hK, hq⟩ := fold_quot_sub_le (f := fun η => Real.exp (L η0 x₀ η)) (ck a) hc (fun η => (hb η).1)
      (fun η => (hb η).2) hs (cgam_nonneg hγ a) hγ' hA' (mul_nonneg hCN hD)
    refine ⟨K, hK, fun h hh hh1 ω => ?_⟩
    have hq' := hq (fun η => L ηs x₀ η - L η0 x₀ η)
      (fun h η => pd (L η0) x₀ (centLin h (EuclideanSpace.single a 1)) η)
      (fun h η => pd (L ηs) x₀ (centLin h (EuclideanSpace.single a 1)) η)
      (fun η => hH.abs_L_sub_le_51h hx₀ hηs η)
      (fun h hh _ η => (hpd h hh x₀ hx₀ η0 hH.η0_mem a η).trans (by
        have := GaussianLean.wEnv_nonneg (cgam γ a) η
        have := pow_nonneg (le_trans zero_le_one (one_le_lamH h η)) (ck a)
        gcongr; linarith [mul_nonneg hCN hD]))
      (fun h hh _ η => (hpd h hh x₀ hx₀ ηs hηs a η).trans (by
        have := GaussianLean.wEnv_nonneg (cgam γ a) η
        have := pow_nonneg (le_trans zero_le_one (one_le_lamH h η)) (ck a)
        gcongr; linarith [mul_nonneg hCN hD]))
      (fun h hh _ η => (hH.abs_pd_centLin_sub_le_w hU h hx₀ hηs a η).trans (by
        have := GaussianLean.wEnv_nonneg (cgam γ a + γ') η
        have := pow_nonneg (le_trans zero_le_one (one_le_lamH h η)) (ck a)
        rw [← mul_assoc]
        gcongr; linarith))
      h hh hh1 ω
    have e1 : centSym (L ηs) x₀ h a ω = foldSum h (fun η => (Real.exp (L ηs x₀ η - L η0 x₀ η) *
        pd (L ηs) x₀ (centLin h (EuclideanSpace.single a 1)) η) * Real.exp (L η0 x₀ η)) ω /
        foldSum h (fun η => Real.exp (L ηs x₀ η - L η0 x₀ η) * Real.exp (L η0 x₀ η)) ω := by
      unfold centSym
      congr 1
      · congr 1; funext η
        rw [show Real.exp (L ηs x₀ η) = Real.exp (L ηs x₀ η - L η0 x₀ η) * Real.exp (L η0 x₀ η) by
          rw [← Real.exp_add, sub_add_cancel]]
        ring
      · congr 1; funext η; rw [← Real.exp_add, sub_add_cancel]
    have e0 : centSym (L η0) x₀ h a ω = foldSum h (fun η => pd (L η0) x₀ (centLin h (EuclideanSpace.single a 1)) η *
        Real.exp (L η0 x₀ η)) ω / foldSum h (fun η => Real.exp (L η0 x₀ η)) ω := by
      unfold centSym
      congr 1; congr 1; funext η; ring
    rw [e1, e0]
    exact hq'
  choose K hK hKb using hfold
  refine ⟨∑ a, K a, Finset.sum_nonneg fun a _ => hK a, fun h hh hh1 a ω => ?_⟩
  refine (hKb a h hh hh1 ω).trans ?_
  rw [mEnv_add, centEnv_eq]
  have h1 := mEnv_nonneg (d := d) h (cgam γ a) ω
  have h2 := mEnv_nonneg (d := d) h γ' ω
  have h3 := pow_nonneg (le_trans zero_le_one (one_le_LambdaBar h (dualLattice (d := d) h) ω)) (ck a)
  have hle : K a ≤ ∑ a, K a := Finset.single_le_sum (fun a _ => hK a) (Finset.mem_univ a)
  calc K a * (mEnv h (cgam γ a) ω * mEnv h γ' ω) * LambdaBar h (dualLattice h) ω ^ ck a
      = K a * (mEnv h (cgam γ a) ω * LambdaBar h (dualLattice h) ω ^ ck a) * mEnv h γ' ω := by ring
    _ ≤ _ := by gcongr

end nuis

end MLEJets.Bridge

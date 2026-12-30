import GaussianLean.Lattice.FoldingGeneral

/-!
# Part 3, grids: `lem:pc-symb`(a) and `lem:pc-env` in concrete form

The named hypotheses `HypPcEnv`, `HypGlobalVerif` of `MLEJets.Skeleton.Part3` are implications between the opaque
atoms of `P3Grid` (`AssAB`, `AssC1`, `envSys`, `symb`, ...), so they cannot be proved as stated.  This file proves
their analytic content for the concrete objects of `sec:pc-verify`:

* `pcSymb_known`: `lem:pc-symb`(a) at a point `ω ∉ Λ_h^*`, from `lem:fold`(1)–(2) (`fold_one`, `fold_two_global`):
  `f_{θ,h} ≤ (C₁/c') f_{θ',h}`, `|g_h| ≤ A(C₁/c') m_γ f_{θ',h}`, `|∇g_h| ≤ A(C₁/c') m_γ m_1 f_{θ',h}` for any `g`
  (`∂_jf_θ`, `∂_j∂_kf_θ` with `γ = γ_j + γ_k`, `f_θ` itself with `γ = 0`) with the pointwise bounds of (B1)–(B2);
* `GridEnvSys`: the envelope-system conditions (e1)–(e4) on the cube `C_h = [-π/h, π/h]^d` (sup norm);
* `pc_env`: **`lem:pc-env`**: for `0 ≤ γ ≤ A`, `d ≥ 1`, `hₙ → 0`, `Δₙ > 0` with `Δₙ²∫_{C_h} m_γ² ≤ C`
  (first part of Assumption C) and `∫_{C_h} m_γ² → ∞`, `(m_γ, Δₙ)` is an envelope system with growth exponent `A`.
-/

namespace MLEJets

open Real MeasureTheory Filter Topology GaussianLean

variable {d : ℕ}

/-! ## `lem:pc-symb`(a) -/

/-- **`lem:pc-symb`(a)** at `ω ∉ Λ_h^*` (`0 < h ≤ 1`): if `f, f'` (densities at `θ, θ'`) satisfy
`c(1+|η|)^{-s} ≤ f ≤ C(1+|η|)^{-s}` (resp. with `c', C'`), `s > d`, and `g` has `|g| ≤ A w_γ f`,
`|∇g| ≤ A w_γ w_1 f`, then with `C₁ = foldOneConst C s d`: `f_h ≤ (C₁/c') f'_h`, `g_h` is differentiable with
`|g_h| ≤ A(C₁/c') m_γ f'_h` and `|∇g_h| ≤ A(C₁/c') m_γ m_1 f'_h`. -/
theorem pcSymb_known {f f' g : (Fin d → ℝ) → ℝ} {g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {c C c' C' A γ s h : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hlo' : ∀ η, c' * (1 + ‖η‖) ^ (-s) ≤ f' η) (hhi' : ∀ η, f' η ≤ C' * (1 + ‖η‖) ^ (-s))
    (hs : (d : ℝ) < s) (hγ : 0 ≤ γ) (hh : 0 < h) (hh1 : h ≤ 1) (hA : 0 ≤ A)
    (hg : ∀ η, η ≠ 0 → HasFDerivAt g (g' η) η)
    (hgf : ∀ η, |g η| ≤ A * wEnv γ η * f η)
    (hg'f : ∀ η, η ≠ 0 → ‖g' η‖ ≤ A * wEnv γ η * wEnv 1 η * f η)
    {ω : Fin d → ℝ} (hω : ω ∉ dualLattice h) :
    foldSum h f ω ≤ foldOneConst C s d / c' * foldSum h f' ω ∧
    HasFDerivAt (foldSum h g) (∑' q : Fin d → ℤ, g' (ω + (2 * π / h) • intVec q)) ω ∧
    |foldSum h g ω| ≤ A * (foldOneConst C s d / c') * mEnv h γ ω * foldSum h f' ω ∧
    ‖∑' q : Fin d → ℤ, g' (ω + (2 * π / h) • intVec q)‖ ≤
      A * (foldOneConst C s d / c') * mEnv h γ ω * mEnv h 1 ω * foldSum h f' ω := by
  have hf0 : ∀ η, 0 ≤ f η := fun η => le_trans (by positivity) (hlo η)
  have hC : 0 ≤ C := by have := (hf0 0).trans (hhi 0); simp at this; linarith
  obtain ⟨-, hu⟩ := fold_one hc hlo hhi hs hh hh1 ω
  obtain ⟨hl', -⟩ := fold_one hc' hlo' hhi' hs hh hh1 ω
  have hm := mEnv_nonneg h s ω
  have hK0 : 0 ≤ foldOneConst C s d := by
    have hF0 : 0 ≤ foldSum h f ω := tsum_nonneg fun q => hf0 _
    have hmp := mEnv_pos h s ω
    by_contra hneg; push Not at hneg; nlinarith
  have hcmp : foldSum h f ω ≤ foldOneConst C s d / c' * foldSum h f' ω := by
    calc foldSum h f ω ≤ foldOneConst C s d * mEnv h s ω := hu
      _ = foldOneConst C s d / c' * (c' * mEnv h s ω) := by field_simp
      _ ≤ foldOneConst C s d / c' * foldSum h f' ω := by gcongr
  obtain ⟨hd, hv, hgr⟩ := fold_two_global hs hγ hh hA hC hf0 hhi hg hgf hg'f hω
  have hmγ := mEnv_nonneg h γ ω
  have hm1 := mEnv_nonneg h 1 ω
  refine ⟨hcmp, hd, ?_, ?_⟩
  · calc |foldSum h g ω| ≤ A * mEnv h γ ω * foldSum h f ω := hv
      _ ≤ A * mEnv h γ ω * (foldOneConst C s d / c' * foldSum h f' ω) := by gcongr
      _ = _ := by ring
  · calc _ ≤ A * mEnv h γ ω * mEnv h 1 ω * foldSum h f ω := hgr
      _ ≤ A * mEnv h γ ω * mEnv h 1 ω * (foldOneConst C s d / c' * foldSum h f' ω) := by gcongr
      _ = _ := by ring

/-! ## Envelope systems on the cube `C_h` -/

/-- The cube `C_h^δ = [-(1-δ)π/h, (1-δ)π/h]^d` (`C_h = C_h^0`). -/
noncomputable def gridCube (h δ : ℝ) : Set (Fin d → ℝ) :=
  Set.Icc (fun _ => -((1 - δ) * π / h)) (fun _ => (1 - δ) * π / h)

lemma mem_gridCube {h δ : ℝ} (hr : 0 ≤ (1 - δ) * π / h) {ω : Fin d → ℝ} :
    ω ∈ gridCube h δ ↔ ‖ω‖ ≤ (1 - δ) * π / h := by
  rw [pi_norm_le_iff_of_nonneg hr]
  simp only [gridCube, Set.mem_Icc, Pi.le_def, Real.norm_eq_abs, abs_le]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

lemma volume_gridCube {h δ : ℝ} (hr : 0 ≤ (1 - δ) * π / h) :
    (volume (gridCube (d := d) h δ)).toReal = (2 * ((1 - δ) * π / h)) ^ d := by
  rw [gridCube, Real.volume_Icc_pi]
  simp [Finset.prod_const, two_mul, ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ _ + _)]

/-- **Envelope system** (e1)–(e4) of `sec:pc-verify` for a family `(M_n, Δ_n)` at mesh `h_n`, growth exponent `A`
(`|ω|` the sup norm; on `C_h` it is the distance to `Λ_h^*`, and `m_1 = mEnv h 1`). The sup in (e3) is stated
as a uniform bound. -/
structure GridEnvSys (h : ℕ → ℝ) (M : ℕ → (Fin d → ℝ) → ℝ) (Δ : ℕ → ℝ) (A : ℝ) : Prop where
  e1 : ∃ C, ∀ n ω ξ, M n (ω + ξ) ≤ C * (1 + ‖ξ‖) ^ A * M n ω
  e2 : ∃ C, ∀ n, Δ n ^ 2 * ∫ ω in gridCube (h n) 0, M n ω ^ 2 ≤ C
  e3a : Tendsto (fun n => Δ n ^ 2 * ∫ ω in gridCube (h n) 0, M n ω ^ 2 * mEnv (h n) 1 ω ^ 2) atTop (𝓝 0)
  e3b : ∀ ε > 0, ∀ᶠ n in atTop, ∀ ω, Δ n * M n ω ≤ ε
  e4 : ∃ C, ∀ δ, 0 < δ → δ ≤ 1 / 2 → ∀ n, ∀ ω ∈ gridCube (h n) 0 \ gridCube (h n) δ,
    Δ n * M n ω ≤ C * h n ^ ((d : ℝ) / 2)

lemma continuous_mEnv (h γ : ℝ) : Continuous (mEnv (d := d) h γ) := by
  unfold mEnv
  exact (continuous_const.add (Metric.continuous_infDist_pt _)).rpow_const fun ω =>
    Or.inl (by
      have := Metric.infDist_nonneg (x := ω) (s := dualLattice (d := d) h)
      show 1 + Metric.infDist ω (dualLattice h) ≠ 0; linarith)

lemma integrableOn_gridCube {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) (h δ : ℝ) :
    IntegrableOn g (gridCube h δ) := hg.integrableOn_Icc

/-- Abstract form of the (e3) splitting: `a_n → 0`, `a_n I_n ≤ C`, `K_n ≤ V(R) + I_n/(1+R)²` for all `R > 0`
give `a_n K_n → 0`. -/
lemma tendsto_mul_of_split {a K I : ℕ → ℝ} {C : ℝ} (V : ℝ → ℝ) (ha : Tendsto a atTop (𝓝 0))
    (ha0 : ∀ n, 0 ≤ a n) (hK0 : ∀ n, 0 ≤ K n) (hI : ∀ n, a n * I n ≤ C)
    (hsplit : ∀ R, 0 < R → ∀ n, K n ≤ V R + I n / (1 + R) ^ 2) :
    Tendsto (fun n => a n * K n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R := 2 * (|C| + 1) / ε
  have hR : 0 < R := by positivity
  have hRR : 0 < (1 + R) ^ 2 := by positivity
  have hCR : C / (1 + R) ^ 2 < ε / 2 := by
    rw [div_lt_iff₀ hRR]
    have : R ≤ (1 + R) ^ 2 := by nlinarith
    have h1 : ε / 2 * R = |C| + 1 := by simp only [R]; field_simp
    nlinarith [le_abs_self C, mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ ε / 2)]
  have hV : Tendsto (fun n => a n * |V R|) atTop (𝓝 0) := by simpa using ha.mul_const |V R|
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hV (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (ha0 n) (abs_nonneg _))] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (ha0 n) (hK0 n))]
  have h2 : a n * K n ≤ a n * |V R| + a n * I n / (1 + R) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (hsplit R hR n) (ha0 n)
    have h3 : a n * V R ≤ a n * |V R| := mul_le_mul_of_nonneg_left (le_abs_self _) (ha0 n)
    rw [mul_add, mul_div_assoc'] at this; linarith
  have h4 : a n * I n / (1 + R) ^ 2 ≤ C / (1 + R) ^ 2 := div_le_div_of_nonneg_right (hI n) hRR.le
  linarith

lemma gridCube_measurable (h δ : ℝ) : MeasurableSet (gridCube (d := d) h δ) := measurableSet_Icc

lemma volume_gridCube_ne_top (h δ : ℝ) : volume (gridCube (d := d) h δ) ≠ ⊤ :=
  (isCompact_Icc).measure_lt_top.ne

/-- On `C_h`, `m_γ = (1+|ω|)^{-γ}`. -/
lemma mEnv_eq_on_cube {h γ : ℝ} (hh : 0 < h) {ω : Fin d → ℝ} (hω : ω ∈ gridCube h 0) :
    mEnv h γ ω = (1 + ‖ω‖) ^ (-γ) := by
  have hr : 0 ≤ (1 - 0) * π / h := by have := pi_pos; positivity
  have := (mem_gridCube hr).1 hω
  rw [mEnv_eq_wEnv hh (by simpa using this), wEnv]

/-- (e3) splitting: `∫_{C_h} m_γ² m_1² ≤ (2R)^d + ∫_{C_h} m_γ² / (1+R)²`. -/
lemma integral_split_m1 {h γ R : ℝ} (hh : 0 < h) (hγ : 0 ≤ γ) (hR : 0 < R) :
    ∫ ω in gridCube (d := d) h 0, mEnv h γ ω ^ 2 * mEnv h 1 ω ^ 2 ≤
      (2 * R) ^ d + (∫ ω in gridCube (d := d) h 0, mEnv h γ ω ^ 2) / (1 + R) ^ 2 := by
  set B : Set (Fin d → ℝ) := Metric.closedBall 0 R
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hcont : Continuous fun ω => mEnv (d := d) h γ ω ^ 2 := (continuous_mEnv h γ).pow 2
  have hint1 : IntegrableOn (fun ω => mEnv (d := d) h γ ω ^ 2 * mEnv h 1 ω ^ 2) (gridCube h 0) :=
    integrableOn_gridCube (hcont.mul ((continuous_mEnv h 1).pow 2)) h 0
  have hint2 : IntegrableOn (fun ω => mEnv (d := d) h γ ω ^ 2) (gridCube h 0) :=
    integrableOn_gridCube hcont h 0
  have hind : IntegrableOn (B.indicator fun _ => (1 : ℝ)) (gridCube (d := d) h 0) :=
    (integrableOn_gridCube continuous_const h 0).indicator hBm
  have hpt : ∀ ω ∈ gridCube (d := d) h 0, mEnv h γ ω ^ 2 * mEnv h 1 ω ^ 2 ≤
      B.indicator (fun _ => (1 : ℝ)) ω + mEnv h γ ω ^ 2 / (1 + R) ^ 2 := by
    intro ω hωc
    have hg0 := mEnv_nonneg (d := d) h γ ω
    have hg1 := mEnv_le_one (d := d) (h := h) hγ ω
    have h10 := mEnv_nonneg (d := d) h 1 ω
    have h11 := mEnv_le_one (d := d) (h := h) zero_le_one ω
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      have : mEnv h γ ω ^ 2 * mEnv h 1 ω ^ 2 ≤ 1 := by
        have a1 : mEnv h γ ω ^ 2 ≤ 1 := by nlinarith
        have a2 : mEnv h 1 ω ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have : 0 ≤ mEnv h γ ω ^ 2 / (1 + R) ^ 2 := by positivity
      linarith
    · rw [Set.indicator_of_notMem hω, zero_add]
      have hωR : R < ‖ω‖ := by simpa [B] using hω
      have hm1 : mEnv h 1 ω ≤ (1 + R)⁻¹ := by
        rw [mEnv_eq_on_cube hh hωc, rpow_neg_one]
        exact inv_anti₀ (by positivity) (by linarith)
      have hR1 : 0 < 1 + R := by linarith
      have : mEnv h 1 ω ^ 2 ≤ ((1 + R) ^ 2)⁻¹ := by
        rw [← inv_pow]; exact pow_le_pow_left₀ h10 hm1 2
      calc mEnv h γ ω ^ 2 * mEnv h 1 ω ^ 2 ≤ mEnv h γ ω ^ 2 * ((1 + R) ^ 2)⁻¹ := by gcongr
        _ = _ := by rw [div_eq_mul_inv]
  calc ∫ ω in gridCube h 0, mEnv h γ ω ^ 2 * mEnv h 1 ω ^ 2
      ≤ ∫ ω in gridCube h 0, (B.indicator (fun _ => (1 : ℝ)) ω + mEnv h γ ω ^ 2 / (1 + R) ^ 2) :=
        setIntegral_mono_on hint1 (hind.add (hint2.div_const _)) (gridCube_measurable h 0) hpt
    _ = (∫ ω in gridCube h 0, B.indicator (fun _ => (1 : ℝ)) ω) +
          (∫ ω in gridCube h 0, mEnv h γ ω ^ 2) / (1 + R) ^ 2 := by
        rw [integral_add hind (hint2.div_const _), integral_div]
    _ ≤ (2 * R) ^ d + (∫ ω in gridCube h 0, mEnv h γ ω ^ 2) / (1 + R) ^ 2 := by
        gcongr
        rw [setIntegral_indicator hBm, setIntegral_const, smul_eq_mul, mul_one]
        calc volume.real (gridCube h 0 ∩ B) ≤ volume.real B :=
              measureReal_mono Set.inter_subset_right (by
                rw [Real.volume_pi_closedBall _ hR.le]; exact ENNReal.ofReal_ne_top)
          _ = (2 * R) ^ d := by
              rw [measureReal_def, Real.volume_pi_closedBall _ hR.le, Fintype.card_fin,
                ENNReal.toReal_ofReal (by positivity)]

lemma gridCube_subset {h δ : ℝ} (hh : 0 < h) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    gridCube (d := d) h δ ⊆ gridCube h 0 := by
  have hp := pi_pos
  intro ω hω
  have h1 : 0 ≤ (1 - δ) * π / h := div_nonneg (mul_nonneg (by linarith) hp.le) hh.le
  have h0 : 0 ≤ (1 - 0) * π / h := by positivity
  rw [mem_gridCube h1] at hω; rw [mem_gridCube h0]
  have : (1 - δ) * π / h ≤ (1 - 0) * π / h := by gcongr <;> linarith
  linarith

/-- Lower bound used in (e4): `∫_{C_h} m_γ² ≥ (h^γ/(1+π)^γ)² (π/h)^d` (`d ≥ 1`, `0 < h ≤ 1`, `γ ≥ 0`),
from the part `C_h \ C_h^{1/2}` of `C_h`. -/
lemma integral_mEnv_sq_lower {h γ : ℝ} (hd : 1 ≤ d) (hh : 0 < h) (hh1 : h ≤ 1) (hγ : 0 ≤ γ) :
    (h ^ γ / (1 + π) ^ γ) ^ 2 * (π / h) ^ d ≤ ∫ ω in gridCube (d := d) h 0, mEnv h γ ω ^ 2 := by
  have hp := pi_pos
  set c := (h ^ γ / (1 + π) ^ γ) ^ 2
  have hsub := gridCube_subset (d := d) hh (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  have hcont : Continuous fun ω => mEnv (d := d) h γ ω ^ 2 := (continuous_mEnv h γ).pow 2
  have hint := integrableOn_gridCube hcont h 0
  have hr0 : 0 ≤ (1 - 0) * π / h := by positivity
  have hr12 : 0 ≤ (1 - 1 / 2) * π / h := by positivity
  have hlow : ∀ ω ∈ gridCube (d := d) h 0 \ gridCube h (1 / 2), c ≤ mEnv h γ ω ^ 2 := by
    intro ω hω
    have hn := (mem_gridCube hr0).1 hω.1
    rw [mEnv_eq_on_cube hh hω.1]
    have hb : 1 + ‖ω‖ ≤ (1 + π) / h := by
      rw [le_div_iff₀ hh]
      have : ‖ω‖ * h ≤ π := by
        have := mul_le_mul_of_nonneg_right hn hh.le
        rwa [sub_zero, one_mul, div_mul_cancel₀ _ hh.ne'] at this
      nlinarith
    have : h ^ γ / (1 + π) ^ γ ≤ (1 + ‖ω‖) ^ (-γ) := by
      have e : h ^ γ / (1 + π) ^ γ = ((1 + π) / h) ^ (-γ) := by
        rw [rpow_neg (by positivity), div_rpow (by positivity) hh.le, inv_div]
      rw [e]; exact rpow_le_rpow_of_nonpos (by positivity) hb (by linarith)
    exact pow_le_pow_left₀ (by positivity) this 2
  have hvol : (π / h) ^ d ≤ volume.real (gridCube (d := d) h 0 \ gridCube h (1 / 2)) := by
    rw [measureReal_sdiff hsub (gridCube_measurable h _) (volume_gridCube_ne_top h 0), measureReal_def,
      measureReal_def, volume_gridCube hr0, volume_gridCube hr12]
    have e1 : 2 * ((1 - 0) * π / h) = 2 * (π / h) := by ring
    have e2 : 2 * ((1 - 1 / 2) * π / h) = π / h := by ring
    rw [e1, e2, mul_pow]
    have : (2:ℝ) ≤ 2 ^ d := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
    have : 0 ≤ (π / h) ^ d := by positivity
    nlinarith
  calc c * (π / h) ^ d ≤ c * volume.real (gridCube (d := d) h 0 \ gridCube h (1 / 2)) := by
        gcongr
    _ ≤ ∫ ω in gridCube (d := d) h 0 \ gridCube h (1 / 2), mEnv h γ ω ^ 2 :=
        setIntegral_ge_of_const_le_real ((gridCube_measurable h 0).diff (gridCube_measurable h _))
          (measure_ne_top_of_subset Set.sdiff_subset (volume_gridCube_ne_top h 0)) hlow
          (hint.mono_set Set.sdiff_subset)
    _ ≤ ∫ ω in gridCube (d := d) h 0, mEnv h γ ω ^ 2 :=
        setIntegral_mono_set hint (ae_of_all _ fun ω => sq_nonneg _)
          (Eventually.of_forall fun ω hω => hω.1)

/-- (e4) pointwise: on `C_h \ C_h^δ` (`0 < δ ≤ 1/2`), `m_γ ≤ (2h/π)^γ`. -/
lemma mEnv_le_outer {h γ δ : ℝ} (hh : 0 < h) (hγ : 0 ≤ γ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    {ω : Fin d → ℝ} (hω : ω ∈ gridCube h 0 \ gridCube h δ) : mEnv h γ ω ≤ (2 * h / π) ^ γ := by
  have hp := pi_pos
  have hrδ : 0 ≤ (1 - δ) * π / h := div_nonneg (mul_nonneg (by linarith) hp.le) hh.le
  have hn : (1 - δ) * π / h < ‖ω‖ := by
    by_contra hc; push Not at hc; exact hω.2 ((mem_gridCube hrδ).2 hc)
  have hb : π / (2 * h) ≤ 1 + ‖ω‖ := by
    have : π / (2 * h) ≤ (1 - δ) * π / h := by
      rw [div_le_div_iff₀ (by positivity) hh]; nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - 2 * δ) (mul_pos hp hh).le]
    linarith
  rw [mEnv_eq_on_cube hh hω.1]
  calc (1 + ‖ω‖) ^ (-γ) ≤ (π / (2 * h)) ^ (-γ) :=
        rpow_le_rpow_of_nonpos (by positivity) hb (by linarith)
    _ = (2 * h / π) ^ γ := by rw [rpow_neg (by positivity), ← inv_rpow (by positivity), inv_div]

/-- **`lem:pc-env`** (concrete form): let `d ≥ 1`, `0 ≤ γ ≤ A`, `0 < hₙ ≤ 1`, `Δₙ > 0`, with
`Δₙ² ∫_{C_h} m_γ² ≤ C` (first part of Assumption C, as `Δₙ = J_{h,jj}^{-1/2}`) and `∫_{C_h} m_γ² → ∞`
(`J_{h,jj} ≥ c∫m_γ² → ∞`). Then `(m_γ, Δₙ)` is an envelope system with growth exponent `A`. -/
theorem pc_env (hd : 1 ≤ d) {h Δ : ℕ → ℝ} {γ A C : ℝ} (hγ : 0 ≤ γ) (hγA : γ ≤ A)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hΔ : ∀ n, 0 < Δ n)
    (hC : ∀ n, Δ n ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) γ ω ^ 2 ≤ C)
    (hI : Tendsto (fun n => ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) γ ω ^ 2) atTop atTop) :
    GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) γ) Δ A := by
  have hp := pi_pos
  set I : ℕ → ℝ := fun n => ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) γ ω ^ 2
  set L : ℕ → ℝ := fun n => (h n ^ γ / (1 + π) ^ γ) ^ 2 * (π / h n) ^ d
  have hL0 : ∀ n, 0 < L n := fun n => by have := hh n; positivity
  have hIL : ∀ n, L n ≤ I n := fun n => integral_mEnv_sq_lower hd (hh n) (hh1 n) hγ
  have hI0 : ∀ n, 0 < I n := fun n => (hL0 n).trans_le (hIL n)
  have hC0 : 0 ≤ C := le_trans (by have := hΔ 0; have := hI0 0; positivity) (hC 0)
  have hΔ2 : ∀ n, Δ n ^ 2 ≤ C / I n := fun n => by rw [le_div_iff₀ (hI0 n)]; exact hC n
  have hΔ2t : Tendsto (fun n => Δ n ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => sq_nonneg _) hΔ2 (tendsto_const_nhds.div_atTop hI)
  have hΔt : Tendsto Δ atTop (𝓝 0) := by
    have := hΔ2t.sqrt
    simp only [Real.sqrt_zero] at this
    refine this.congr fun n => ?_
    exact Real.sqrt_sq (hΔ n).le
  refine ⟨⟨1, fun n ω ξ => ?_⟩, ⟨C, hC⟩, ?_, ?_, ?_⟩
  · obtain ⟨-, hs⟩ := mEnv_shift (h := h n) hγ ω ξ
    have hm := mEnv_nonneg (h n) γ ω
    calc mEnv (h n) γ (ω + ξ) ≤ (1 + ‖ξ‖) ^ γ * mEnv (h n) γ ω := hs
      _ ≤ 1 * (1 + ‖ξ‖) ^ A * mEnv (h n) γ ω := by
        rw [one_mul]; gcongr
        · linarith [norm_nonneg ξ]
  · refine tendsto_mul_of_split (I := I) (C := C) (fun R => (2 * R) ^ d) hΔ2t (fun n => sq_nonneg _)
      (fun n => setIntegral_nonneg (gridCube_measurable _ _) fun ω _ => by
        have := mEnv_nonneg (d := d) (h n) γ ω; have := mEnv_nonneg (d := d) (h n) 1 ω; positivity)
      hC (fun R hR n => integral_split_m1 (hh n) hγ hR)
  · intro ε hε
    filter_upwards [(Metric.tendsto_atTop.1 hΔt ε hε).elim fun N hN =>
      (eventually_ge_atTop N).mono fun n hn => hN n hn] with n hn ω
    rw [Real.dist_eq, sub_zero, abs_of_pos (hΔ n)] at hn
    have h1 := mEnv_le_one (d := d) (h := h n) hγ ω
    have h0 := mEnv_nonneg (d := d) (h n) γ ω
    nlinarith [hΔ n]
  · set P := (1 + π) ^ γ
    set Q := (2 / π) ^ γ
    have hP : 0 < P := by positivity
    have hQ : 0 ≤ Q := by positivity
    refine ⟨Real.sqrt (C * P ^ 2 * Q ^ 2 / π ^ d), fun δ hδ0 hδ n ω hω => ?_⟩
    have hn := hh n
    have hm := mEnv_le_outer hn hγ hδ0 hδ hω
    have hm0 := mEnv_nonneg (d := d) (h n) γ ω
    have hQe : (2 * h n / π) ^ γ = Q * h n ^ γ := by
      rw [show 2 * h n / π = 2 / π * h n by ring, mul_rpow (by positivity) hn.le]
    rw [hQe] at hm
    have hx : 0 < h n ^ γ := by positivity
    have hsq : (Δ n * mEnv (h n) γ ω) ^ 2 ≤ C * P ^ 2 * Q ^ 2 / π ^ d * h n ^ d := by
      have a1 : Δ n ^ 2 ≤ C / L n := (hΔ2 n).trans (div_le_div_of_nonneg_left hC0 (hL0 n) (hIL n))
      have a2 : mEnv (h n) γ ω ^ 2 ≤ (Q * h n ^ γ) ^ 2 := pow_le_pow_left₀ hm0 hm 2
      calc (Δ n * mEnv (h n) γ ω) ^ 2 = Δ n ^ 2 * mEnv (h n) γ ω ^ 2 := by ring
        _ ≤ C / L n * (Q * h n ^ γ) ^ 2 := by gcongr
        _ = C * P ^ 2 * Q ^ 2 / π ^ d * h n ^ d := by
          simp only [L, P, div_pow]; field_simp
          try ring
    have hpos : 0 ≤ Δ n * mEnv (h n) γ ω := mul_nonneg (hΔ n).le hm0
    calc Δ n * mEnv (h n) γ ω = Real.sqrt ((Δ n * mEnv (h n) γ ω) ^ 2) := (Real.sqrt_sq hpos).symm
      _ ≤ Real.sqrt (C * P ^ 2 * Q ^ 2 / π ^ d * h n ^ d) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (C * P ^ 2 * Q ^ 2 / π ^ d) * h n ^ ((d : ℝ) / 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (h n ^ d), ← Real.rpow_natCast (h n) d,
          ← rpow_mul hn.le]
        ring_nf

end MLEJets

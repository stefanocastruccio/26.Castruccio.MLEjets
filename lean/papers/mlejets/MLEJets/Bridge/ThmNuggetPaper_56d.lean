import MLEJets.Bridge.NuggetLaw_56d
import MLEJets.Bridge.PropNl_53x

/-!
# `thm:nugget` (measurement error on grids), for the paper's family

Paper: `supp/part2.tex` l.12–26. `thm_nugget_paper_56d` (all clauses), `matern_nugget_56d` (non-vacuity).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK Metric
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel ProbabilityTheory

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "V" => (Fin d → ℝ)

/-- **The grid design** `G_h = hℤ^d ∩ D` along meshes `h_n → 0`, `0 < h_n ≤ 1`: `K n` points `x n j = h_n m_n(j)`, `m_n` a bijection onto
`{k ∈ ℤ^d : h_nk ∈ D}`; `D` bounded, measurable, `|∂D| = 0`, `|D̄| > 0`. -/
structure GridDesign_56d (Dd : Set E) (h : ℕ → ℝ) (K : ℕ → ℕ) (m : ∀ n, Fin (K n) → Fin d → ℤ) (x : ∀ n, Fin (K n) → E) : Prop where
  pos : ∀ n, 0 < h n
  le_one : ∀ n, h n ≤ 1
  tendsto : Tendsto h atTop (𝓝 0)
  inj : ∀ n, Function.Injective (m n)
  x_eq : ∀ n, x n = fun j => h n • zE (m n j)
  grid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k
  meas : MeasurableSet Dd
  bdd : Bornology.IsBounded Dd
  frontier : volume (frontier Dd) = 0
  vol : 0 < (volume (closure Dd)).toReal

namespace P1ScoreLocal'

variable (P : P1ScoreLocal' q (P2Vec r) d)

/-- The spectral density at the truth, on `ℝ^d`. -/
def f0L_56d (v : V) : ℝ := Real.exp (P.ℓ P.θ0 P.η0 (WithLp.toLp 2 v))

/-- `∂_af` at the truth, on `ℝ^d`. -/
def g0L_56d (a : Fin q) (v : V) : ℝ := P.Dℓ P.θ0 P.η0 (WithLp.toLp 2 v) (Pi.single a 1) * P.f0L_56d v

/-- `Ĩ^ε_h = |D|/(2(2π)^d)∫_{C_h}ssᵀ`, `s_a = (∂_af)_h/g_h`, `s_ε = (h/2π)^d/g_h`, `g_h = f_h + σ_ε²(h/2π)^d`. -/
def whittle_56d (Dd : Set E) (σ h : ℝ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := whitN_56d Dd P.f0L_56d P.g0L_56d σ h

/-- `Δ_h = diag(Ĩ^ε_h)^{-1/2}`. -/
def whittleΔ_56d (Dd : Set E) (σ h : ℝ) (a : Fin (q + 1)) : ℝ := (P.whittle_56d Dd σ h a a) ^ (-(1 : ℝ) / 2)

/-- **Assumption `ass:C` for `Ĩ^ε_h`**, with the envelopes `m_aφ_h` for the jet coordinates (for the constant envelope of the noise
variance the first part holds automatically): `∫_{C_h}(m_aφ_h)² ≤ CĨ^ε_{h,aa}`, and `Δ_hĨ^ε_hΔ_h → Γ`, positive definite. -/
structure AssCNoise_56d (Dd : Set E) (σ : ℝ) (h N : ℕ → ℝ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) : Prop where
  growth : ∃ C : ℝ, ∀ n (j : Fin q), ∫ ω in gridCube (d := d) (h n) 0, (mEnv (h n) (P.γ j) ω * phi_56d P.s (N n) (h n) ω) ^ 2 ≤
    C * P.whittle_56d Dd σ (h n) (Fin.castSucc j) (Fin.castSucc j)
  posDef : Γ.PosDef
  lim : Tendsto (fun n => P3norm (P.whittleΔ_56d Dd σ (h n)) (P.whittle_56d Dd σ (h n))) atTop (𝓝 Γ)

/-- **`thm:nugget`** (`supp/part2.tex` l.12). `P`: the family (Assumption A at the truth, (B1) near the truth in log-score form),
`GradB2_56d`: (B2) at the truth, `γ_a ≤ d/2`; `σ = σ_ε² > 0`; grid data `Y(t) + ε_t`, `t ∈ G_h`; `N_h ≍ h^{-d/(2β)}` (`s = 2β`);
`ass:C` for `Ĩ^ε_h`. With `Δ_h = diag(Ĩ^ε_h)^{-1/2}` and `I_h` (`rawInfo_53x`) the Fisher information about `(ϑ, σ_ε²)`:

1. `Δ_h(I_h − Ĩ^ε_h)Δ_h → 0`;
2. the model for `(ϑ, σ_ε²)` is locally asymptotically normal at the norming `Δ_h` with the limit `Γ` of `Δ_hĨ^ε_hΔ_h`;
3. (a) `γ_j < d/2`: `Ĩ^ε_{h,jj} ≍ N_h^{d−2γ_j}` (for the leading coefficient `γ_τ = 0`: `≍ N_h^d`);
4. (a) `N_h^d ≍ n^{d/(2β)}`;
5. (a) `γ_j = d/2`: `Ĩ^ε_{h,jj} ∼ |D|/(2(2π)^d)∫_{1≤|ω|≤N_h}s_j²`, and `≍ log N_h`;
6. (a) `Ĩ^ε_{h,εε} ∼ n/(2σ_ε⁴)`;
7. (b) `(Δ_hĨ^ε_hΔ_h)_{εa} → 0` for every jet coordinate `a`. -/
theorem thm_nugget_paper_56d (hd : 1 ≤ d)
    (hB : GradB2_56d (P.ℓ P.θ0 P.η0) (fun a ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) P.γ) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {Dd : Set E} {h : ℕ → ℝ} {K : ℕ → ℕ} {m : ∀ n, Fin (K n) → Fin d → ℤ} {x : ∀ n, Fin (K n) → E}
    (G : GridDesign_56d Dd h K m x) {N : ℕ → ℝ} {c₁ c₂ : ℝ} (hN : NoiseFreq_56d d P.s h N c₁ c₂)
    {Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hC : P.AssCNoise_56d Dd σ h N Γ) :
    let J := fun n => P.whittle_56d Dd σ (h n)
    let Δ := fun n => P.whittleΔ_56d Dd σ (h n)
    Tendsto (fun n => P3norm (Δ n) (P.rawInfo_53x K x σ n - J n)) atTop (𝓝 0) ∧
    P.NoisyLAN_56d K x σ Δ Γ ∧
    (∀ j, 2 * P.γ j < d → ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ n, c * N n ^ ((d : ℝ) - 2 * P.γ j) ≤ J n (Fin.castSucc j) (Fin.castSucc j) ∧
      J n (Fin.castSucc j) (Fin.castSucc j) ≤ C * N n ^ ((d : ℝ) - 2 * P.γ j)) ∧
    (∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n in atTop, c * (K n : ℝ) ^ ((d : ℝ) / P.s) ≤ N n ^ (d : ℝ) ∧ N n ^ (d : ℝ) ≤ C * (K n : ℝ) ^ ((d : ℝ) / P.s)) ∧
    (∀ j, 2 * P.γ j = d →
      Tendsto (fun n => J n (Fin.castSucc j) (Fin.castSucc j) / ((volume (closure Dd)).toReal / (2 * (2 * π) ^ d) *
        ∫ ω in {ω : V | 1 ≤ ‖(WithLp.toLp 2 ω : E)‖ ∧ ‖(WithLp.toLp 2 ω : E)‖ ≤ N n},
          symN_56d P.f0L_56d P.g0L_56d σ (h n) (Fin.castSucc j) ω ^ 2)) atTop (𝓝 1) ∧
      ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n in atTop, c * Real.log (N n) ≤ J n (Fin.castSucc j) (Fin.castSucc j) ∧
        J n (Fin.castSucc j) (Fin.castSucc j) ≤ C * Real.log (N n)) ∧
    Tendsto (fun n => J n (Fin.last q) (Fin.last q) / ((K n : ℝ) / (2 * σ ^ 2))) atTop (𝓝 1) ∧
    ∀ j : Fin q, Tendsto (fun n => P3norm (Δ n) (J n) (Fin.last q) (Fin.castSucc j)) atTop (𝓝 0) := by
  intro J Δ
  obtain ⟨D⟩ := P.exists_ext_53x
  have hR : (0 : ℝ) < 1 := one_pos
  set Q := P1ScoreLocal.RetData.extend D 1 hR with hQ
  have ef : Q.f0R = P.f0L_56d := funext fun v => congrArg Real.exp (ext_ell0_53x P D hR (WithLp.toLp 2 v))
  have eg : Q.g0R = P.g0L_56d := funext fun a => funext fun v => by
    show Q.sc a (WithLp.toLp 2 v) * Q.f0R v = _
    rw [ef]; exact congrArg (· * P.f0L_56d v) (ext_Dell0_53x P D hR (WithLp.toLp 2 v) a)
  have hB' : GradB2_56d (Q.ℓ Q.θ0 Q.η0) Q.sc Q.γ := by
    have e1 : Q.ℓ Q.θ0 Q.η0 = P.ℓ P.θ0 P.η0 := funext fun ω => ext_ell0_53x P D hR ω
    have e2 : Q.sc = fun a ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := funext fun a => funext fun ω => ext_Dell0_53x P D hR ω a
    rw [e1, e2]; exact hB
  obtain ⟨hgr, hΓp, hΓ⟩ := hC
  have hgr' : ∃ C : ℝ, ∀ n (j : Fin q), ∫ ω in gridCube (d := d) (h n) 0, (mEnv (h n) (Q.γ j) ω * phi_56d Q.s (N n) (h n) ω) ^ 2 ≤
      C * whitN_56d Dd Q.f0R Q.g0R σ (h n) (Fin.castSucc j) (Fin.castSucc j) := by rw [ef, eg]; exact hgr
  have hN' : NoiseFreq_56d d Q.s h N c₁ c₂ := hN
  have hI := Q.nugget_info_56d hB' hd hγd hσ G.pos G.le_one G.tendsto hN' K x m G.inj G.x_eq G.meas G.bdd G.vol G.frontier G.grid hgr'
  have hnz := Q.nugget_noise_56d hB' hd hγd hσ G.pos G.le_one G.tendsto hN' K x m G.inj G.x_eq G.meas G.bdd G.vol G.frontier G.grid hgr'
  have horder := fun j => Q.nugget_order_56d hB' hd hσ G.pos G.le_one hN' G.vol hgr' (j := j)
  have hbd := fun j => Q.nugget_boundary_56d hB' hd hσ G.pos G.le_one G.tendsto hN' G.vol hgr' (j := j)
  have hdec := fun j => Q.nugget_decouple_56d hB' hd hσ G.pos G.le_one G.tendsto hN' G.vol hgr' hI.1 hI.2.2.1 j (hγd j)
  rw [ef, eg] at hI hnz
  simp only [ef, eg] at horder hbd hdec
  obtain ⟨hpos, hΔ0, ⟨Cε, hε⟩, hinfo⟩ := hI
  obtain ⟨hn1, hnE, hnJ⟩ := hnz
  have hri : Q.rawInfo K x σ = P.rawInfo_53x K x σ := rawInfo_ext_53x P K x σ D hR
  have hinfo' : Tendsto (fun n => P3norm (Δ n) (P.rawInfo_53x K x σ n - J n)) atTop (𝓝 0) := by rw [← hri]; exact hinfo
  have hKt := card_grid_56d hd G.pos G.tendsto G.bdd G.vol G.frontier G.grid
  have hs0 : 0 < P.s := lt_of_le_of_lt (Nat.cast_nonneg d) P.s_gt
  have hΔpos : ∀ n a, 0 < Δ n a := fun n a => rpow_pos_of_pos (hpos n a) _
  refine ⟨hinfo', ?_, fun j hj => horder j hj, ?_, fun j hj => hbd j hj, hn1, hdec⟩
  · refine P.noisyLAN_of_56d K x σ D hR hσ hd G.bdd (fun n j => by rw [G.x_eq n]; exact (G.grid n _).2 ⟨j, rfl⟩)
      (hKt.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) Δ hΔpos hΔ0 hnJ hnE hΓp ?_
    exact P3_Gamma_tendsto Δ (fun n => P.rawInfo_53x K x σ n) J Γ hinfo' hΓ
  · -- `N_h^d ≍ n^{d/s}`: `Δ_ε²n ≤ C`, `Δ_ε² ≤ Ch^d` both ways through `Ĩ_{εε} ≍ n` and `Ĩ_{εε} ≍ h^{-d}`
    have hc₁ := hN.c₁_pos
    have hc₂ := hN.c₂_pos P.s_gt G.pos G.le_one
    obtain ⟨Kb, hKb, hS, hSm, hSe0, hSe⟩ := Q.symN_env_56d hB' hσ G.pos G.le_one hN'
    rw [ef, eg] at hS hSm hSe0 hSe
    have hΔsq : ∀ n, Δ n (Fin.last q) ^ 2 = (J n (Fin.last q) (Fin.last q))⁻¹ := fun n => by
      have h0 : 0 < P.whittle_56d Dd σ (h n) (Fin.last q) (Fin.last q) := hpos n _
      simp only [Δ, whittleΔ_56d]
      rw [← rpow_natCast, ← rpow_mul h0.le, show (-(1:ℝ) / 2 * ((2:ℕ):ℝ)) = -1 by norm_num, rpow_neg_one]
    have hJε0 : ∀ n, 0 < J n (Fin.last q) (Fin.last q) := fun n => hpos n _
    set Cp := max Cε 1
    have hCp : 0 < Cp := lt_of_lt_of_le one_pos (le_max_right _ _)
    have h1 : ∀ n, (h n ^ d)⁻¹ ≤ Cp * J n (Fin.last q) (Fin.last q) := fun n => by
      have hhd := pow_pos (G.pos n) d
      have h2 : (J n (Fin.last q) (Fin.last q))⁻¹ ≤ Cp * h n ^ d := by
        rw [← hΔsq]; exact (hε n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hhd.le)
      rw [inv_le_iff_one_le_mul₀ (hJε0 n)] at h2
      rw [inv_le_iff_one_le_mul₀ hhd]; linarith
    set cD := (volume (closure Dd)).toReal / (2 * π) ^ d / 2
    have hcD0 : 0 < cD := by have := G.vol; positivity
    set Cu := cD * ((σ⁻¹) ^ 2 * (2 * π) ^ d)
    have hCu : 0 < Cu := by positivity
    have h5 : ∀ n, J n (Fin.last q) (Fin.last q) ≤ Cu * (h n ^ d)⁻¹ := fun n => by
      have hn := G.pos n
      have hv : volume.real (gridCube (d := d) (h n) 0) = (2 * π / h n) ^ d := by
        rw [measureReal_def, volume_gridCube (by simp; positivity)]; congr 1; ring
      have h6 : ∫ ω in gridCube (d := d) (h n) 0, symN_56d P.f0L_56d P.g0L_56d σ (h n) (Fin.last q) ω *
          symN_56d P.f0L_56d P.g0L_56d σ (h n) (Fin.last q) ω ≤ ∫ ω in gridCube (d := d) (h n) 0, (σ⁻¹) ^ 2 :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_self_nonneg _) (integrableOn_const (volume_gridCube_ne_top _ _))
          (Eventually.of_forall fun ω => by
            show _ ≤ (σ⁻¹) ^ 2
            rw [sq]; exact mul_le_mul (hSe n ω) (hSe n ω) (hSe0 n ω).le (inv_pos.2 hσ).le)
      refine (mul_le_mul_of_nonneg_left h6 hcD0.le).trans (le_of_eq ?_)
      rw [setIntegral_const, hv, smul_eq_mul, div_pow]; simp only [Cu]; ring
    -- `c n ≤ N^s ≤ C n`
    have hKN : ∀ᶠ n in atTop, (K n : ℝ) ≤ 4 * σ ^ 2 * Cu / c₁ * N n ^ P.s ∧ N n ^ P.s ≤ c₂ * Cp / σ ^ 2 * K n := by
      filter_upwards [hn1.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), hn1.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        hKt.eventually_gt_atTop 0] with n a1 a2 a3
      have hhd := pow_pos (G.pos n) d
      have hσ2 : 0 < 2 * σ ^ 2 := by positivity
      rw [lt_div_iff₀ (by positivity)] at a1
      rw [div_lt_iff₀ (by positivity)] at a2
      have b1 : (K n : ℝ) ≤ 4 * σ ^ 2 * J n (Fin.last q) (Fin.last q) := by
        have e : (1 : ℝ) / 2 * ((K n : ℝ) / (2 * σ ^ 2)) = K n / (4 * σ ^ 2) := by field_simp; ring
        rw [e, div_lt_iff₀ (by positivity)] at a1
        have : (K n : ℝ) < J n (Fin.last q) (Fin.last q) * (4 * σ ^ 2) := a1
        linarith
      have b2 : J n (Fin.last q) (Fin.last q) ≤ K n / σ ^ 2 := by
        have e : 2 * ((K n : ℝ) / (2 * σ ^ 2)) = K n / σ ^ 2 := by field_simp
        rw [e] at a2; exact a2.le
      have b3 : (h n ^ d)⁻¹ ≤ N n ^ P.s / c₁ := by
        rw [inv_eq_one_div, div_le_div_iff₀ hhd hc₁, one_mul]; exact hN.lo n
      have b4 : N n ^ P.s ≤ c₂ * (h n ^ d)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hhd]; exact hN.hi n
      constructor
      · calc (K n : ℝ) ≤ 4 * σ ^ 2 * (Cu * (N n ^ P.s / c₁)) := b1.trans (mul_le_mul_of_nonneg_left ((h5 n).trans
              (mul_le_mul_of_nonneg_left b3 hCu.le)) (by positivity))
          _ = _ := by ring
      · calc N n ^ P.s ≤ c₂ * (Cp * (K n / σ ^ 2)) := b4.trans (mul_le_mul_of_nonneg_left ((h1 n).trans
              (mul_le_mul_of_nonneg_left b2 hCp.le)) hc₂.le)
          _ = _ := by ring
    set A1 := 4 * σ ^ 2 * Cu / c₁
    have hA1 : 0 < A1 := by positivity
    set A2 := c₂ * Cp / σ ^ 2
    have hA2 : 0 < A2 := by positivity
    have hds : 0 ≤ (d : ℝ) / P.s := by positivity
    refine ⟨(A1 ^ ((d : ℝ) / P.s))⁻¹, by positivity, A2 ^ ((d : ℝ) / P.s), hKN.mono fun n hn => ?_⟩
    have hNp := hN.pos n
    have e : (N n ^ P.s) ^ ((d : ℝ) / P.s) = N n ^ (d : ℝ) := by
      rw [← rpow_mul hNp.le]; congr 1; field_simp
    constructor
    · rw [inv_mul_le_iff₀ (by positivity), ← e, ← mul_rpow hA1.le (by positivity)]
      exact rpow_le_rpow (Nat.cast_nonneg _) hn.1 hds
    · rw [← e, ← mul_rpow hA2.le (Nat.cast_nonneg _)]
      exact rpow_le_rpow (by positivity) hn.2 hds

end P1ScoreLocal'

/-! ### Non-vacuity -/

/-- The grid `hℤ^d ∩ D` of a bounded set can be enumerated. -/
lemma exists_grid_56d {Dd : Set E} (hD : Bornology.IsBounded Dd) (hDm : MeasurableSet Dd) (hDf : volume (frontier Dd) = 0)
    (hDv : 0 < (volume (closure Dd)).toReal) : ∃ (K : ℕ → ℕ) (m : ∀ n, Fin (K n) → Fin d → ℤ),
      GridDesign_56d Dd (fun n => 1 / ((n : ℝ) + 1)) K m (fun n j => (1 / ((n : ℝ) + 1)) • zE (m n j)) := by
  have hh : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hfin : ∀ n : ℕ, {k : Fin d → ℤ | (1 / ((n : ℝ) + 1)) • zE k ∈ Dd}.Finite := fun n => by
    obtain ⟨R, hR⟩ := hD.subset_closedBall (0 : E)
    set B : ℤ := ⌈|R| * ((n : ℝ) + 1)⌉
    refine (Set.finite_Icc (fun _ : Fin d => -B) (fun _ => B)).subset fun k hk => ?_
    have hx := hR hk
    rw [mem_closedBall, dist_zero_right] at hx
    have hi : ∀ i, |(k i : ℝ)| ≤ |R| * ((n : ℝ) + 1) := fun i => by
      have h1 := (PiLp.norm_apply_le ((1 / ((n : ℝ) + 1)) • zE k : E) i).trans (hx.trans (le_abs_self R))
      have e : ((1 / ((n : ℝ) + 1)) • zE k : E) i = (k i : ℝ) / ((n : ℝ) + 1) := by
        simp [zE, zvec]; ring
      rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), div_le_iff₀ (by positivity)] at h1
      exact h1
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h1 := (abs_le.1 (hi i)).1
      have h2 : (-(B : ℝ)) ≤ (k i : ℝ) := by have := Int.le_ceil (|R| * ((n : ℝ) + 1)); linarith
      exact_mod_cast h2
    · have h1 := (abs_le.1 (hi i)).2
      have h2 : (k i : ℝ) ≤ (B : ℝ) := h1.trans (Int.le_ceil _)
      exact_mod_cast h2
  refine ⟨fun n => (hfin n).toFinset.card, fun n j => ((hfin n).toFinset.equivFin.symm j).1, ⟨hh, fun n => ?_,
    tendsto_one_div_add_atTop_nhds_zero_nat, fun n => Subtype.val_injective.comp (Equiv.injective _), fun n => rfl, fun n k => ?_, hDm, hD, hDf, hDv⟩⟩
  · rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · constructor
    · intro hk
      exact ⟨(hfin n).toFinset.equivFin ⟨k, (hfin n).mem_toFinset.2 hk⟩, by simp⟩
    · rintro ⟨j, rfl⟩
      exact (hfin n).mem_toFinset.1 ((hfin n).toFinset.equivFin.symm j).2

/-- `f_h/g_h ≥ cφ_h`. -/
lemma rho_ge_56d {f : V → ℝ} {c C s σ c₂ : ℝ} (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η)
    (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s) (hσ : 0 < σ) (hc₂ : 0 < c₂) :
    ∃ k > (0 : ℝ), ∀ h N : ℝ, 0 < h → h ≤ 1 → 0 < N → N ^ s * h ^ d ≤ c₂ → ∀ ω,
      k * phi_56d s N h ω ≤ foldSum h f ω / gh_56d f σ h ω := by
  set B := σ * c₂ / (2 * π) ^ d
  have hB : 0 < B := by positivity
  refine ⟨c / (c + B), by positivity, fun h N hh hh1 hN hNh ω => ?_⟩
  obtain ⟨h1, -⟩ := fold_one hc hlo hhi hs hh hh1 ω
  have hm := mEnv_pos (d := d) h s ω
  have hf : 0 < foldSum h f ω := lt_of_lt_of_le (by positivity) h1
  have hk := kap_pos_56d (d := d) hh
  have hNs : 0 < N ^ s := by positivity
  have hg : 0 < gh_56d f σ h ω := by unfold gh_56d; positivity
  have hp0 := phi_nonneg_56d (s := s) (h := h) hN.le ω
  have hp1 := phi_le_one_56d s N h ω
  have hp2 : phi_56d s N h ω ≤ N ^ s * mEnv h s ω := min_le_right _ _
  -- `φκσ ≤ B m`
  have h2 : phi_56d s N h ω * (σ * kap_56d d h) ≤ B * mEnv h s ω := by
    calc _ ≤ N ^ s * mEnv h s ω * (σ * kap_56d d h) := mul_le_mul_of_nonneg_right hp2 (by positivity)
      _ = σ * mEnv h s ω / (2 * π) ^ d * (N ^ s * h ^ d) := by simp only [kap_56d, div_pow]; ring
      _ ≤ σ * mEnv h s ω / (2 * π) ^ d * c₂ := mul_le_mul_of_nonneg_left hNh (by positivity)
      _ = _ := by simp only [B]; ring
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hg]
  unfold gh_56d
  have h3 : phi_56d s N h ω * foldSum h f ω ≤ foldSum h f ω := mul_le_of_le_one_left hf.le hp1
  have h4 : c * (phi_56d s N h ω * (σ * kap_56d d h)) ≤ B * foldSum h f ω :=
    calc _ ≤ c * (B * mEnv h s ω) := mul_le_mul_of_nonneg_left h2 hc.le
      _ = B * (c * mEnv h s ω) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hB.le
  nlinarith [mul_le_mul_of_nonneg_left h3 hc.le]

open NoisyScaleR52v in
set_option maxHeartbeats 1000000 in
/-- **`thm:nugget` is not vacuous**: the Matérn family with known smoothness (`d ≤ 3`, any `s = 2β > d`) on the grids of mesh
`1/(n+1)` in the unit cube satisfies every hypothesis, with `Γ = I`. -/
theorem matern_nugget_56d (s : ℝ) (hs : (d : ℝ) < s) (hd4 : (d : ℝ) < 4) (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ) :
    ∃ (K : ℕ → ℕ) (m : ∀ n, Fin (K n) → Fin d → ℤ) (x : ∀ n, Fin (K n) → E) (N : ℕ → ℝ),
      GradB2_56d ((maternNoisyLocal_52v (d := d) s hs hd4).ℓ (maternNoisyLocal_52v (d := d) s hs hd4).θ0 (maternNoisyLocal_52v (d := d) s hs hd4).η0)
        (fun a ω => (maternNoisyLocal_52v (d := d) s hs hd4).Dℓ (maternNoisyLocal_52v (d := d) s hs hd4).θ0
          (maternNoisyLocal_52v (d := d) s hs hd4).η0 ω (Pi.single a 1)) (maternNoisyLocal_52v (d := d) s hs hd4).γ ∧
      GridDesign_56d (Part1Lower.unitCube d) (fun n => 1 / ((n : ℝ) + 1)) K m x ∧ NoiseFreq_56d d s (fun n => 1 / ((n : ℝ) + 1)) N 1 1 ∧
      (maternNoisyLocal_52v (d := d) s hs hd4).AssCNoise_56d (Part1Lower.unitCube d) σ (fun n => 1 / ((n : ℝ) + 1)) N 1 ∧
      (maternNoisyLocal_52v (d := d) s hs hd4).NoisyLAN_56d K x σ
        (fun n => (maternNoisyLocal_52v (d := d) s hs hd4).whittleΔ_56d (Part1Lower.unitCube d) σ (1 / ((n : ℝ) + 1))) 1 := by
  set P := maternNoisyLocal_52v (d := d) s hs hd4 with hP
  have hsc : ∀ ω b, P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) = 1 := fun ω b => maternNoisy_score_52v s hs hd4 P.θ0 P.η0 ω b
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hPs : P.s = s := rfl
  have hγ : ∀ j, P.γ j = 0 := fun _ => rfl
  have hvol : 0 < (volume (closure (Part1Lower.unitCube d))).toReal := by rw [Part1Lower.unitCube_volume]; exact one_pos
  have hfr : volume (frontier (Part1Lower.unitCube d)) = 0 := Part1Lower.unitCube_convex.addHaar_frontier volume
  obtain ⟨K, m, G⟩ := exists_grid_56d Part1Lower.unitCube_bounded Part1Lower.unitCube_closed.measurableSet hfr hvol
  set h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hh : ∀ n, 0 < h n := G.pos
  set N : ℕ → ℝ := fun n => (h n ^ d)⁻¹ ^ (1 / s)
  have hNs : ∀ n, N n ^ s * h n ^ d = 1 := fun n => by
    have hhd := pow_pos (hh n) d
    simp only [N]
    rw [← rpow_mul (by positivity), one_div_mul_cancel hs0.ne', rpow_one, inv_mul_cancel₀ hhd.ne']
  have hNf : NoiseFreq_56d d s h N 1 1 := ⟨one_pos, fun n => by have := pow_pos (hh n) d; positivity, fun n => (hNs n).ge, fun n => (hNs n).le⟩
  have hB : GradB2_56d (P.ℓ P.θ0 P.η0) (fun a ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) P.γ := by
    have hder : ∀ ω : E, HasFDerivAt (P.ℓ P.θ0 P.η0) (-((s / 2) • ((Real.exp (P.η0 0) + ‖ω‖ ^ 2)⁻¹ • (2 • innerSL ℝ ω)))) ω := fun ω => by
      have h1 : HasFDerivAt (fun ω : E => Real.exp (P.η0 0) + ‖ω‖ ^ 2) (2 • innerSL ℝ ω) ω :=
        (hasStrictFDerivAt_norm_sq ω).hasFDerivAt.const_add _
      exact ((h1.log (mpos_52v P.η0 ω).ne').const_mul (s / 2)).const_sub _
    have e0 : Real.exp (P.η0 0) = 1 := by
      have : P.η0 = 0 := rfl
      rw [this]; simp
    refine ⟨fun ω => (hder ω).differentiableAt, fun a => by simp only [hsc]; exact differentiable_const _, 2 * s, fun ω => ?_, fun a ω => ?_⟩
    · rw [(hder ω).fderiv, norm_neg, norm_smul, norm_smul, e0]
      have hn := norm_nonneg ω
      have h2 : ‖(2 • innerSL ℝ ω : E →L[ℝ] ℝ)‖ ≤ 2 * ‖ω‖ := by
        rw [two_nsmul, two_mul]
        exact (norm_add_le _ _).trans (add_le_add (innerSL_apply_norm (𝕜 := ℝ) ω).le (innerSL_apply_norm (𝕜 := ℝ) ω).le)
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ s / 2), Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ω‖ ^ 2)⁻¹)]
      calc s / 2 * ((1 + ‖ω‖ ^ 2)⁻¹ * ‖(2 • innerSL ℝ ω : E →L[ℝ] ℝ)‖) ≤ s / 2 * ((1 + ‖ω‖ ^ 2)⁻¹ * (2 * ‖ω‖)) := by gcongr
        _ ≤ 2 * s * (1 + ‖ω‖)⁻¹ := by
            rw [← div_eq_mul_inv, ← div_eq_inv_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_nonneg hs0.le (sq_nonneg (1 - ‖ω‖)), mul_nonneg hs0.le hn, mul_nonneg hs0.le (sq_nonneg ‖ω‖)]
    · have : (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) = fun _ => 1 := funext fun ω => hsc ω a
      rw [this]; simp only [fderiv_fun_const, Pi.zero_apply, norm_zero]; positivity
  -- the family through an extension, for the general statements
  obtain ⟨D⟩ := P.exists_ext_53x
  have hR : (0 : ℝ) < 1 := one_pos
  set Q := P1ScoreLocal.RetData.extend D 1 hR
  have ef : Q.f0R = P.f0L_56d := funext fun v => congrArg Real.exp (P1ScoreLocal'.ext_ell0_53x P D hR (WithLp.toLp 2 v))
  have eg : Q.g0R = P.g0L_56d := funext fun a => funext fun v => by
    show Q.sc a (WithLp.toLp 2 v) * Q.f0R v = _
    rw [ef]; exact congrArg (· * P.f0L_56d v) (P1ScoreLocal'.ext_Dell0_53x P D hR (WithLp.toLp 2 v) a)
  have egf : ∀ j, P.g0L_56d j = P.f0L_56d := fun j => funext fun v => by
    show P.Dℓ P.θ0 P.η0 (WithLp.toLp 2 v) (Pi.single j 1) * P.f0L_56d v = _
    rw [hsc, one_mul]
  have hB' : GradB2_56d (Q.ℓ Q.θ0 Q.η0) Q.sc Q.γ := by
    have e1 : Q.ℓ Q.θ0 Q.η0 = P.ℓ P.θ0 P.η0 := funext fun ω => P1ScoreLocal'.ext_ell0_53x P D hR ω
    have e2 : Q.sc = fun a ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := funext fun a => funext fun ω => P1ScoreLocal'.ext_Dell0_53x P D hR ω a
    rw [e1, e2]; exact hB
  have hNf' : NoiseFreq_56d d Q.s h N 1 1 := hNf
  -- the growth part of `ass:C`
  have hgr : ∃ C : ℝ, ∀ n (j : Fin 1), ∫ ω in gridCube (d := d) (h n) 0, (mEnv (h n) (P.γ j) ω * phi_56d P.s (N n) (h n) ω) ^ 2 ≤
      C * P.whittle_56d (Part1Lower.unitCube d) σ (h n) (Fin.castSucc j) (Fin.castSucc j) := by
    obtain ⟨k, hk, hρ⟩ := rho_ge_56d (f := P.f0L_56d) (c₂ := 1) (by exact Q.c0sup_pos) (by rw [← ef]; exact Q.f0R_lo_sup)
      (by rw [← ef]; exact Q.f0R_hi_sup) Q.s_gt hσ one_pos
    obtain ⟨Kb, hKb, hS, hSm, -, -⟩ := Q.symN_env_56d hB' hσ hh G.le_one hNf'
    set cD := (volume (closure (Part1Lower.unitCube d))).toReal / (2 * π) ^ d / 2
    have hcD : 0 < cD := by positivity
    refine ⟨(k ^ 2 * cD)⁻¹, fun n j => ?_⟩
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    show _ ≤ cD * ∫ ω in gridCube (d := d) (h n) 0, symN_56d P.f0L_56d P.g0L_56d σ (h n) (Fin.castSucc j) ω *
      symN_56d P.f0L_56d P.g0L_56d σ (h n) (Fin.castSucc j) ω
    rw [mul_comm, mul_comm (k ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hcD.le
    rw [← integral_const_mul]
    have hbd : ∀ ω, |symN_56d P.f0L_56d P.g0L_56d σ (h n) (Fin.castSucc j) ω| ≤ Kb := fun ω => by
      have h1 := hS n (Fin.castSucc j) ω
      rw [ef, eg, envN_jet_56d] at h1
      exact h1.trans (mul_le_of_le_one_right hKb (mul_le_one₀ (mEnv_le_one (Q.γ_nonneg j) ω)
        (phi_nonneg_56d (hNf.pos n).le _) (phi_le_one_56d _ _ _ _)))
    have hme : Measurable (symN_56d P.f0L_56d P.g0L_56d σ (h n) (Fin.castSucc j)) := by rw [← ef, ← eg]; exact hSm n _
    have hL2 := memLp_two_gridCube_of_bound (hh := h n) hme hbd
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity) (hL2.integrable_mul hL2) (Eventually.of_forall fun ω => ?_)
    show k ^ 2 * (mEnv (h n) (P.γ j) ω * phi_56d P.s (N n) (h n) ω) ^ 2 ≤ _
    have e1 : symN_56d P.f0L_56d P.g0L_56d σ (h n) (Fin.castSucc j) ω = foldSum (h n) P.f0L_56d ω / gh_56d P.f0L_56d σ (h n) ω := by
      rw [symN_jet_56d, egf]
    have h2 := hρ (h n) (N n) (hh n) (G.le_one n) (hNf.pos n) (hNs n).le ω
    have h3 : mEnv (h n) (P.γ j) ω = 1 := by rw [hγ]; simp [mEnv]
    simp only [Pi.mul_apply]
    rw [e1, h3, one_mul, ← mul_pow, ← sq]
    exact pow_le_pow_left₀ (mul_nonneg hk.le (phi_nonneg_56d (hNf.pos n).le _)) h2 2
  have hgr' : ∃ C : ℝ, ∀ n (j : Fin 1), ∫ ω in gridCube (d := d) (h n) 0, (mEnv (h n) (Q.γ j) ω * phi_56d Q.s (N n) (h n) ω) ^ 2 ≤
      C * whitN_56d (Part1Lower.unitCube d) Q.f0R Q.g0R σ (h n) (Fin.castSucc j) (Fin.castSucc j) := by rw [ef, eg]; exact hgr
  have hγd : ∀ j, 2 * P.γ j ≤ d := fun j => by rw [hγ, mul_zero]; exact Nat.cast_nonneg d
  have hI := Q.nugget_info_56d hB' hd hγd hσ hh G.le_one G.tendsto hNf' K _ m G.inj G.x_eq G.meas G.bdd G.vol G.frontier G.grid hgr'
  have hdec := fun j => Q.nugget_decouple_56d hB' hd hσ hh G.le_one G.tendsto hNf' G.vol hgr' hI.1 hI.2.2.1 j (hγd j)
  have hpos := hI.1
  rw [ef, eg] at hpos
  simp only [ef, eg] at hdec
  set J := fun n => P.whittle_56d (Part1Lower.unitCube d) σ (h n)
  set Δ := fun n => P.whittleΔ_56d (Part1Lower.unitCube d) σ (h n)
  have hdiag : ∀ n a, P3norm (Δ n) (J n) a a = 1 := fun n a => by
    have h0 : 0 < J n a a := hpos n a
    have h1 : Δ n a ^ 2 = (J n a a)⁻¹ := by
      simp only [Δ, P1ScoreLocal'.whittleΔ_56d]
      rw [← rpow_natCast, ← rpow_mul h0.le, show (-(1:ℝ) / 2 * ((2:ℕ):ℝ)) = -1 by norm_num, rpow_neg_one]
    rw [P3norm_apply, mul_right_comm, ← sq, h1, inv_mul_cancel₀ h0.ne']
  have hsym : ∀ n a b, P3norm (Δ n) (J n) a b = P3norm (Δ n) (J n) b a := fun n a b => by
    have : J n a b = J n b a := by
      simp only [J, P1ScoreLocal'.whittle_56d, whitN_56d, of_apply]
      congr 1; congr 1; funext ω; ring
    rw [P3norm_apply, P3norm_apply, this]; ring
  have hlim : Tendsto (fun n => P3norm (Δ n) (J n)) atTop (𝓝 1) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    by_cases hab : a = b
    · subst hab
      simp only [hdiag, one_apply_eq]; exact tendsto_const_nhds
    · rw [one_apply_ne hab]
      have h01 : (a = Fin.last 1 ∧ b = Fin.castSucc 0) ∨ (a = Fin.castSucc 0 ∧ b = Fin.last 1) := by
        fin_cases a <;> fin_cases b <;> simp_all <;> decide
      rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdec 0
      · exact (hdec 0).congr fun n => (hsym n _ _).symm
  have hC : P.AssCNoise_56d (Part1Lower.unitCube d) σ h N 1 := ⟨hgr, PosDef.one, hlim⟩
  exact ⟨K, m, _, N, hB, G, hNf, hC, (P.thm_nugget_paper_56d hd hB hγd hσ G hNf hC).2.1⟩

end MLEJets.Bridge
end

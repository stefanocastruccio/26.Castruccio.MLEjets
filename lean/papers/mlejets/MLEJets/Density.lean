import GaussianLean.Traces.InverseBlocks
import GaussianLean.Matrices.RelativeQuad
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# `prop:densitycounter` and `prop:density`: designs with a density

Paper: `supp/part2.tex`, subsection *Designs with a density*: Proposition `prop:densitycounter` (weak convergence of
the design is not enough), Assumption `ass:nlequi`, Proposition `prop:density` (a)–(d), Lemmas `lem:pd-mono`,
`lem:pd-weights`, `lem:pd-gram`.

Library (class 1, `GaussianLean/Traces/InverseBlocks.lean`, `GaussianLean/Matrices/RelativeQuad.lean`):
`lem:pd-mono` is `GaussianLean.trace_inv_mul_inv_antitone`; the block step of `prop:densitycounter`
is `GaussianLean.trace_signal_frac_le_sum_submatrix` (`(Σ⁻¹)_{ii} ⪰ Σ_{ii}⁻¹`) and the rank step is
`GaussianLean.trace_signal_frac_le_card_of_factor`; the triangle step of (a) is `GaussianLean.trace_inv_sq_add_le`;
the operator-norm step of (c) is `GaussianLean.normalized_quad_le_of_rel`.

This file:
* `prop:densitycounter`: `P2_densitycounter_trace` (matrix part: `tr(Σ_fΣ⁻¹) ≤ tr(Σ_{f,11}Σ_{11}⁻¹) + m_n`),
  `P2_densitycounter_ratio` (`limsup I_{n,ττ}/J^ρ_{n,ττ} ≤ C_*θ`, `C_* = C²C'/(2c)`), `P2_densitycounter_zero`
  (`θ = 0`: `I/J → 0`), `P2_mn_ratio` (`m_n = O(n^{d/(4β)}) = o(N_n^d)`), `P2_densitycounter_entries`,
  `P2_prop_densitycounter` (normalized `(τ,τ)` entries `≤ -1` and `≤ -1/2` for `θ < 1/(2C_*)`).
* `prop:density`(a): `P2_density_upper`; (b): `P2_density_lower`, with the step `P2_density_whether`;
  (c): `P2_density_two_sided`, `P2_density_uniform_jet`, `P2_density_noise_entry`, `P2_prop_density_c`.
Named inputs are hypotheses of these theorems, each one displayed step of the paper (see the docstrings and
`COVERAGE_mlejets.md`). (d) (examples) is not formalized.
-/

namespace GaussianLean.Skeleton
noncomputable section
open Filter Topology Matrix

/-! ## `prop:densitycounter` -/

/-- **Matrix part of the upper bound of `prop:densitycounter`.** Observations split into block `0` (`D₁`) and
block `1` (`D₂`) by `σ`; the signal covariance of block `1` is `EKEᵀ` with `K ⪰ 0` of size `m_n` (`m_n` distinct
locations, `E` the incidence matrix). Then `tr(Σ_fΣ⁻¹) ≤ tr(Σ_{f,11}Σ_{11}⁻¹) + m_n`, `Σ = Σ_f + σ_ε²I`. -/
theorem P2_densitycounter_trace {n mloc : ℕ} {m : Fin 2 → ℕ} {F : Matrix (Fin n) (Fin n) ℝ} (hF : F.PosSemidef)
    {s : ℝ} (hs : 0 < s) (σ : (Σ i, Fin (m i)) ≃ Fin n) (E : Matrix (Fin (m 1)) (Fin mloc) ℝ)
    {K : Matrix (Fin mloc) (Fin mloc) ℝ} (hK : K.PosSemidef)
    (h2 : F.submatrix (fun k => σ ⟨1, k⟩) (fun k => σ ⟨1, k⟩) = E * K * Eᵀ) :
    (F * (F + s • 1)⁻¹).trace ≤
      (F.submatrix (fun k => σ ⟨0, k⟩) (fun k => σ ⟨0, k⟩) *
        (F.submatrix (fun k => σ ⟨0, k⟩) (fun k => σ ⟨0, k⟩) + s • 1)⁻¹).trace + mloc := by
  have h := GaussianLean.trace_signal_frac_le_sum_submatrix hF hs σ
  rw [Fin.sum_univ_two, h2] at h
  linarith [GaussianLean.trace_signal_frac_le_card_of_factor E hK hs]

/-- **`m_n = o(N_n^d)`**: `0 ≤ m_n ≤ C n^a` and `N_n^d = n^{2a}`, `a > 0` (here `a = d/(4β)`). -/
theorem P2_mn_ratio {mN Nd : ℕ → ℝ} {Cm a : ℝ} (ha : 0 < a) (hm0 : ∀ n, 0 ≤ mN n)
    (hmle : ∀ n, mN n ≤ Cm * (n : ℝ) ^ a) (hNd : ∀ n, Nd n = (n : ℝ) ^ (2 * a)) :
    Tendsto (fun n => mN n / Nd n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => Cm * (n : ℝ) ^ (-a)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop |>.const_mul Cm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with n
    rw [hNd]; exact div_nonneg (hm0 n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hNd, div_le_iff₀ (Real.rpow_pos_of_pos hn0 _)]
    calc mN n ≤ Cm * (n : ℝ) ^ a := hmle n
      _ = Cm * (n : ℝ) ^ (-a) * (n : ℝ) ^ (2 * a) := by
        rw [mul_assoc, ← Real.rpow_add hn0]; ring_nf

/-- **Upper bound of `prop:densitycounter`** (order of the terms): from
* `hI`: `I_{n,ττ} ≤ (C²/2)tr(Σ_fΣ⁻¹)` (`gd-lem:bessel`(a),(c) with `|s_τ| ≤ C`, `ass:nlnondeg`),
* `hT`: `tr(Σ_fΣ⁻¹) ≤ tr(Σ_{f,11}Σ_{11}⁻¹) + m_n` (`P2_densitycounter_trace`),
* `hT1`: `tr(Σ_{f,11}Σ_{11}⁻¹) ≤ C_θ + C'θN_n^d` (`gd-lem:bessel`(a), `eq:tr-noisyk` on `D₁`, `n₁ ≤ 2θn`),
* `hJ`: `J^ρ_{n,ττ} ≥ cN_n^d` (`φ₁ ≥ 1/2` on `|ω| ≤ c₀N_n`, `ass:nlnondeg`),
* `m_n/N_n^d → 0` (`P2_mn_ratio`), `N_n^d → ∞`,
it follows that `limsup I_{n,ττ}/J^ρ_{n,ττ} ≤ C_*θ`, `C_* = C²C'/(2c)`. -/
theorem P2_densitycounter_ratio {I J T T1 Nd mN : ℕ → ℝ} {Cs Cθ C' c θ : ℝ} (hc : 0 < c) (hθ : 0 ≤ θ)
    (hC' : 0 ≤ C') (hCθ : 0 ≤ Cθ) (hmN : ∀ n, 0 ≤ mN n)
    (hI : ∀ᶠ n in atTop, I n ≤ Cs ^ 2 / 2 * T n) (hT : ∀ᶠ n in atTop, T n ≤ T1 n + mN n)
    (hT1 : ∀ᶠ n in atTop, T1 n ≤ Cθ + C' * θ * Nd n) (hJ : ∀ᶠ n in atTop, c * Nd n ≤ J n)
    (hNd : Tendsto Nd atTop atTop) (hm : Tendsto (fun n => mN n / Nd n) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, I n / J n ≤ Cs ^ 2 * C' / (2 * c) * θ + ε := by
  intro ε hε
  have hf : Tendsto (fun n => Cs ^ 2 / (2 * c) * (Cθ / Nd n + mN n / Nd n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Cθ / Nd n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hNd
    simpa using (h1.add hm).const_mul (Cs ^ 2 / (2 * c))
  filter_upwards [hI, hT, hT1, hJ, hNd.eventually_gt_atTop 0, (tendsto_order.1 hf).2 ε hε] with n hIn hTn hT1n hJn hN hfn
  have hJpos : 0 < J n := lt_of_lt_of_le (mul_pos hc hN) hJn
  set X := Cs ^ 2 / 2 * (Cθ + C' * θ * Nd n + mN n)
  have hX0 : 0 ≤ X := by
    have := hmN n; have : 0 ≤ C' * θ * Nd n := by positivity
    positivity
  have hIX : I n ≤ X := by
    calc I n ≤ Cs ^ 2 / 2 * T n := hIn
      _ ≤ X := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  calc I n / J n ≤ X / J n := div_le_div_of_nonneg_right hIX hJpos.le
    _ ≤ X / (c * Nd n) := div_le_div_of_nonneg_left hX0 (mul_pos hc hN) hJn
    _ = Cs ^ 2 * C' / (2 * c) * θ + Cs ^ 2 / (2 * c) * (Cθ / Nd n + mN n / Nd n) := by
        simp only [X]; field_simp; ring
    _ ≤ Cs ^ 2 * C' / (2 * c) * θ + ε := by linarith

/-- **`θ = 0` in `prop:densitycounter`**: all observations stacked, `I_{n,ττ} = O(m_n) = o(J^ρ_{n,ττ})`. -/
theorem P2_densitycounter_zero {I J T T1 Nd mN : ℕ → ℝ} {Cs Cθ C' c : ℝ} (hc : 0 < c) (hC' : 0 ≤ C')
    (hCθ : 0 ≤ Cθ) (hmN : ∀ n, 0 ≤ mN n) (hI0 : ∀ᶠ n in atTop, 0 ≤ I n)
    (hI : ∀ᶠ n in atTop, I n ≤ Cs ^ 2 / 2 * T n) (hT : ∀ᶠ n in atTop, T n ≤ T1 n + mN n)
    (hT1 : ∀ᶠ n in atTop, T1 n ≤ Cθ + C' * 0 * Nd n) (hJ : ∀ᶠ n in atTop, c * Nd n ≤ J n)
    (hNd : Tendsto Nd atTop atTop) (hm : Tendsto (fun n => mN n / Nd n) atTop (𝓝 0)) :
    Tendsto (fun n => I n / J n) atTop (𝓝 0) := by
  have h := P2_densitycounter_ratio hc le_rfl hC' hCθ hmN hI hT hT1 hJ hNd hm
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [hI0, hJ, hNd.eventually_gt_atTop 0] with n h0 hJn hN
    exact lt_of_lt_of_le ha (div_nonneg h0 (le_trans (mul_pos hc hN).le hJn))
  · filter_upwards [h (a / 2) (by linarith)] with n hn
    linarith

/-- **The normalized entries**: if `0 < I`, `0 < J` and `I/J ≤ 1/2`, then the `(τ,τ)` entry `1 - J/I` of
`Δ_n(I_n - J^ρ_n)Δ_n` (`Δ_n = diag(I_n)^{-1/2}`) is `≤ -1` and the entry `I/J - 1` of `Δ(I_n - J^ρ_n)Δ`
(`Δ = diag(J^ρ_n)^{-1/2}`) is `≤ -1/2`. -/
theorem P2_densitycounter_entries {I J : ℝ} (hI : 0 < I) (hJ : 0 < J) (h : I / J ≤ 1 / 2) :
    1 - J / I ≤ -1 ∧ I / J - 1 ≤ -1 / 2 := by
  have hIJ : I ≤ J / 2 := by rw [div_le_iff₀ hJ] at h; linarith
  have h2 : 2 ≤ J / I := by rw [le_div_iff₀ hI]; linarith
  constructor <;> linarith

/-- **`prop:densitycounter`** (the limits and the entries): under the inputs of `P2_densitycounter_ratio`, with
`C_* = C²C'/(2c) > 0`, `θ < 1/(2C_*)` and `I_{n,ττ} > 0`, for all large `n` the `(τ,τ)` entry of
`Δ_n(I_n - J^ρ_n)Δ_n` is `≤ -1` and that of `Δ(I_n - J^ρ_n)Δ` is `≤ -1/2`; in particular
`Δ_n(I_n - J^ρ_n)Δ_n` does not tend to `0`. -/
theorem P2_prop_densitycounter {I J T T1 Nd mN : ℕ → ℝ} {Cs Cθ C' c θ : ℝ} (hc : 0 < c) (hθ : 0 ≤ θ)
    (hC' : 0 ≤ C') (hCθ : 0 ≤ Cθ) (hmN : ∀ n, 0 ≤ mN n) (hIpos : ∀ᶠ n in atTop, 0 < I n)
    (hI : ∀ᶠ n in atTop, I n ≤ Cs ^ 2 / 2 * T n) (hT : ∀ᶠ n in atTop, T n ≤ T1 n + mN n)
    (hT1 : ∀ᶠ n in atTop, T1 n ≤ Cθ + C' * θ * Nd n) (hJ : ∀ᶠ n in atTop, c * Nd n ≤ J n)
    (hNd : Tendsto Nd atTop atTop) (hm : Tendsto (fun n => mN n / Nd n) atTop (𝓝 0))
    (hsmall : Cs ^ 2 * C' / (2 * c) * θ < 1 / 2) :
    ∀ᶠ n in atTop, 1 - J n / I n ≤ -1 ∧ I n / J n - 1 ≤ -1 / 2 := by
  have h := P2_densitycounter_ratio hc hθ hC' hCθ hmN hI hT hT1 hJ hNd hm
    (1 / 2 - Cs ^ 2 * C' / (2 * c) * θ) (by linarith)
  filter_upwards [h, hIpos, hJ, hNd.eventually_gt_atTop 0] with n hn hIn hJn hN
  exact P2_densitycounter_entries hIn (lt_of_lt_of_le (mul_pos hc hN) hJn) (by linarith)

/-! ## `prop:density`(a): upper bound -/

/-- **`prop:density`(a)**, upper bound `vᵀIₙv ≤ (1+θ)vᵀJ^{(ϱ₊)}_nv` for all large `n`, uniformly in `v`.
Objects: `Σ = Σ_f + σ_ε²I` (`Sig n`), the split `M[s_vf] = M[s_lo f] + M[s_hi f]` at `|ω| = BN_n`
(`Mlo B n v`, `Mhi B n v`, symmetric), the smaller covariance `Σ' = Σ_f + Σ_e + (δ/2)σ_ε²I` (`Sig' δ A n`,
`Ω = AN_n`), `J n v = vᵀJ^{(ϱ₊)}_nv`. Named inputs (each one step of the paper's proof):
* `hrep`: `2vᵀIₙv = tr(Σ⁻¹MΣ⁻¹M)` (`lem:tr-rep`);
* `hSchur`: `Σ' ≻ 0` and `Σ ⪰ Σ'` for large `n` (Schur test with `ν_n(B(x,r)) ≤ (1+δ/4)ϱ₊n|B_{r+r_n}|`,
  `N_nr_n → 0`: `‖Σ_e‖_op ≤ (1-δ/2)σ_ε²`);
* `hlo`: `tr(Σ'⁻¹M_loΣ'⁻¹M_lo) ≤ C_{ρ₁}|v|² + 2(1+ε)(1-2δ)⁻²vᵀJ^{(ϱ₊)}_nv` for `A ≥ A₀(δ,ε,B)`
  (`lem:tr-rep`(a), `gd-lem:bessel`(b), `eq:tr-noisyk`, `gd-lem:christ` for `F = f + ψ_e`, `f/F ≤ φ_{ϱ₊}/(1-2δ)`);
* `hhi`: `tr(Σ⁻¹M_hiΣ⁻¹M_hi) ≤ (C_hB^{-κ} + o(1))vᵀJ^{(ϱ₊)}_nv`, `κ = 2β - d` (`gd-lem:bessel`(b), `eq:tr-noisyk`,
  with the lower bound `vᵀJv ≥ c∑v_a²b_a(N)²`);
* `hv`: `|v|² = o(vᵀJ^{(ϱ₊)}_nv)` uniformly (`b_a(N)² → ∞`).
The triangle step (`GaussianLean.trace_inv_sq_add_le`), `lem:pd-mono` (`GaussianLean.trace_inv_mul_inv_antitone`)
and the order of choices (`δ`, `ε`, then `B`, then `A`, then `n`) are proved. -/
theorem P2_density_upper {q : ℕ} {nobs : ℕ → ℕ} (Sig : ∀ n, Matrix (Fin (nobs n)) (Fin (nobs n)) ℝ)
    (Mlo Mhi : ℝ → ∀ n, (Fin q → ℝ) → Matrix (Fin (nobs n)) (Fin (nobs n)) ℝ)
    (Sig' : ℝ → ℝ → ∀ n, Matrix (Fin (nobs n)) (Fin (nobs n)) ℝ) (Iq J : ℕ → (Fin q → ℝ) → ℝ)
    (hSig : ∀ n, (Sig n).PosDef) (hslo : ∀ B n v, (Mlo B n v)ᵀ = Mlo B n v)
    (hshi : ∀ B n v, (Mhi B n v)ᵀ = Mhi B n v) (hJ0 : ∀ n v, 0 ≤ J n v)
    (hrep : ∀ B ≥ (1 : ℝ), ∀ n v, 2 * Iq n v = ((Sig n)⁻¹ * (Mlo B n v + Mhi B n v) * (Sig n)⁻¹ *
      (Mlo B n v + Mhi B n v)).trace)
    (hSchur : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ A ≥ (1 : ℝ), ∀ᶠ n in atTop,
      (Sig' δ A n).PosDef ∧ (Sig n - Sig' δ A n).PosSemidef)
    (hlo : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ ε > (0 : ℝ), ∀ B ≥ (1 : ℝ), ∃ A₀ ≥ (1 : ℝ), ∀ A ≥ A₀, ∃ C : ℝ,
      ∀ᶠ n in atTop, ∀ v, ((Sig' δ A n)⁻¹ * Mlo B n v * (Sig' δ A n)⁻¹ * Mlo B n v).trace ≤
        C * ∑ a, v a ^ 2 + 2 * (1 + ε) / (1 - 2 * δ) ^ 2 * J n v)
    {κ Ch : ℝ} (hκ : 0 < κ)
    (hhi : ∀ B ≥ (1 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ v,
      ((Sig n)⁻¹ * Mhi B n v * (Sig n)⁻¹ * Mhi B n v).trace ≤ (Ch * B ^ (-κ) + η) * J n v)
    (hv : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ v, ∑ a, v a ^ 2 ≤ η * J n v) :
    ∀ θ > (0 : ℝ), ∀ᶠ n in atTop, ∀ v, Iq n v ≤ (1 + θ) * J n v := by
  intro θ hθ
  -- choice of `δ = ε`
  set θ' := min θ 1
  have hθ'0 : 0 < θ' := lt_min hθ one_pos
  have hθ'θ : θ' ≤ θ := min_le_left _ _
  have hθ'1 : θ' ≤ 1 := min_le_right _ _
  set δ := θ' / 40
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 40 := by simp only [δ]; linarith
  have hδ4 : δ < 1 / 4 := by linarith
  have h12 : 0 < 1 - 2 * δ := by linarith
  have hkey : (1 + δ) * (2 * (1 + δ) / (1 - 2 * δ) ^ 2) ≤ 2 * (1 + θ / 2) := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hθδ : θ' = 40 * δ := by simp only [δ]; ring
    have : (1 + 20 * δ) * (1 - 2 * δ) ^ 2 ≤ (1 + θ / 2) * (1 - 2 * δ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith [mul_nonneg hδ0.le (by linarith : (0 : ℝ) ≤ 14 - 77 * δ), pow_pos hδ0 3]
  -- choice of `B`
  set cδ := 1 + δ⁻¹
  have hcδ : 0 < cδ := by positivity
  obtain ⟨B, hB1, hBsmall⟩ : ∃ B ≥ (1 : ℝ), cδ * |Ch| * B ^ (-κ) ≤ θ / 3 := by
    have ht : Tendsto (fun B : ℝ => cδ * |Ch| * B ^ (-κ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hκ).const_mul (cδ * |Ch|)
    obtain ⟨B, hB⟩ := ((ht.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < θ / 3))).and
      (eventually_ge_atTop 1)).exists
    exact ⟨B, hB.2, hB.1⟩
  obtain ⟨A₀, hA₀1, hA₀⟩ := hlo δ hδ0 hδ4 δ hδ0 B hB1
  obtain ⟨C, hC⟩ := hA₀ A₀ le_rfl
  set η := θ / (3 * cδ)
  have hη : 0 < η := by positivity
  set η₁ := θ / (3 * ((1 + δ) * |C| + 1))
  have hη₁ : 0 < η₁ := by positivity
  filter_upwards [hSchur δ hδ0 hδ4 A₀ hA₀1, hC, hhi B hB1 η hη, hv η₁ hη₁] with n hS hCn hhin hvn
  intro v
  have hJ := hJ0 n v
  set Tlo := ((Sig n)⁻¹ * Mlo B n v * (Sig n)⁻¹ * Mlo B n v).trace
  set Tlo' := ((Sig' δ A₀ n)⁻¹ * Mlo B n v * (Sig' δ A₀ n)⁻¹ * Mlo B n v).trace
  set Thi := ((Sig n)⁻¹ * Mhi B n v * (Sig n)⁻¹ * Mhi B n v).trace
  set V := ∑ a, v a ^ 2
  have hV : 0 ≤ V := Finset.sum_nonneg fun a _ => sq_nonneg _
  have htri : 2 * Iq n v ≤ (1 + δ) * Tlo + cδ * Thi := by
    rw [hrep B hB1 n v]; exact GaussianLean.trace_inv_sq_add_le (hSig n) (hslo B n v) (hshi B n v) hδ0
  have hmono : Tlo ≤ Tlo' := GaussianLean.trace_inv_mul_inv_antitone hS.1 hS.2 (hslo B n v)
  have hlo' := hCn v
  have hhi' := hhin v
  have hv' := hvn v
  -- the four pieces
  have p1 : (1 + δ) * (C * V) ≤ θ / 3 * J n v := by
    have h1 : (1 + δ) * (C * V) ≤ (1 + δ) * (|C| * V) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) hV) (by positivity)
    have h2 : (1 + δ) * (|C| * V) ≤ (1 + δ) * (|C| * (η₁ * J n v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv' (abs_nonneg C)) (by positivity)
    have h3 : (1 + δ) * (|C| * (η₁ * J n v)) ≤ θ / 3 * J n v := by
      have : (1 + δ) * |C| * η₁ ≤ θ / 3 := by
        simp only [η₁]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg C, mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + δ) (abs_nonneg C)]
      calc (1 + δ) * (|C| * (η₁ * J n v)) = ((1 + δ) * |C| * η₁) * J n v := by ring
        _ ≤ θ / 3 * J n v := mul_le_mul_of_nonneg_right this hJ
    linarith
  have p2 : (1 + δ) * (2 * (1 + δ) / (1 - 2 * δ) ^ 2 * J n v) ≤ 2 * (1 + θ / 2) * J n v := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hkey hJ
  have p3 : cδ * (Ch * B ^ (-κ) * J n v) ≤ θ / 3 * J n v := by
    have : cδ * (Ch * B ^ (-κ)) ≤ θ / 3 := by
      have hB0 : 0 ≤ B ^ (-κ) := Real.rpow_nonneg (by linarith) _
      calc cδ * (Ch * B ^ (-κ)) ≤ cδ * (|Ch| * B ^ (-κ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self Ch) hB0) hcδ.le
        _ = cδ * |Ch| * B ^ (-κ) := by ring
        _ ≤ θ / 3 := hBsmall
    calc cδ * (Ch * B ^ (-κ) * J n v) = (cδ * (Ch * B ^ (-κ))) * J n v := by ring
      _ ≤ θ / 3 * J n v := mul_le_mul_of_nonneg_right this hJ
  have p4 : cδ * (η * J n v) = θ / 3 * J n v := by
    simp only [η]; field_simp
  have hlo2 : (1 + δ) * Tlo ≤ (1 + δ) * (C * V + 2 * (1 + δ) / (1 - 2 * δ) ^ 2 * J n v) :=
    mul_le_mul_of_nonneg_left (hmono.trans hlo') (by positivity)
  have hhi2 : cδ * Thi ≤ cδ * (Ch * B ^ (-κ) * J n v + η * J n v) := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_left hhi' hcδ.le
  rw [mul_add] at hlo2 hhi2
  nlinarith

/-! ## `prop:density`(b): lower bound -/

/-- **The step "whether `Y ≥ 0` or `Y < 0`"** of the proof of (b): from `lem:lower` in the form
`2vᵀIₙv ≥ S/g` with `S = ϖ∑r²σ² ≥ 0`, the Gram bound `0 < g ≤ G` (`‖G_U‖_op ≤ Γ(1+η){1+o(1)}`) and the diagonal
bound `S ≥ Y`, it follows that `2vᵀIₙv ≥ Y/G`. -/
theorem P2_density_whether {Iv S Y g G : ℝ} (hS : 0 ≤ S) (hY : Y ≤ S) (hg : 0 < g) (hgG : g ≤ G)
    (hlow : S / g ≤ 2 * Iv) : Y / G ≤ 2 * Iv := by
  have hG : 0 < G := lt_of_lt_of_le hg hgG
  calc Y / G ≤ S / G := div_le_div_of_nonneg_right hY hG.le
    _ ≤ S / g := div_le_div_of_nonneg_left hS hg hgG
    _ ≤ 2 * Iv := hlow

/-- **`prop:density`(b)**, lower bound `vᵀIₙv ≥ (1-θ)vᵀJ^ρ_nv` for all large `n`, uniformly in `v`.
Named input `hdisp`: the displayed bound at the end of the paper's proof, for each `η ∈ (0,1/4)` (which fixes
`M`, `K₀`, `K₁`, `L`, `χ` and the constant `K = I₀η⁻¹C_{M,χ}`) and each `R`, with `τ_R → 0` and `o(1)` terms
`≤ ζ` for `ρ₀`, then `n`, large:
`vᵀIₙv ≥ {(1-η)²(1+η)⁻³(1-2η-ζ) - K(τ_R² + ζ) - ζ}vᵀJ^ρ_nv`. It collects `eq:pd-red` (reduction to cubes,
`|∂D| = 0`), `eq:pd-r` (`lem:pd-weights`, `lem:tv-close`, `gd-lem:taperc`), the Gram bound (`lem:pd-gram`,
`lem:pd-weights`), the diagonal bounds (`lem:tv-sum`(a)–(c)), `lem:lower` and `P2_density_whether`.
The choice `η`, then `R`, then `ζ` (i.e. `ρ₀`), then `n` is proved here. -/
theorem P2_density_lower {q : ℕ} (Iq J : ℕ → (Fin q → ℝ) → ℝ) (hJ0 : ∀ n v, 0 ≤ J n v)
    (hdisp : ∀ η : ℝ, 0 < η → η < 1 / 4 → ∃ K ≥ (0 : ℝ), ∃ τ : ℝ → ℝ, Tendsto τ atTop (𝓝 0) ∧
      ∀ R : ℝ, ∀ ζ > (0 : ℝ), ∀ᶠ n in atTop, ∀ v,
        ((1 - η) ^ 2 / (1 + η) ^ 3 * (1 - 2 * η - ζ) - K * (τ R ^ 2 + ζ) - ζ) * J n v ≤ Iq n v) :
    ∀ θ > (0 : ℝ), ∀ᶠ n in atTop, ∀ v, (1 - θ) * J n v ≤ Iq n v := by
  intro θ hθ
  set θ' := min θ 1
  have hθ'0 : 0 < θ' := lt_min hθ one_pos
  have hθ'θ : θ' ≤ θ := min_le_left _ _
  have hθ'1 : θ' ≤ 1 := min_le_right _ _
  set η := θ' / 16
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 16 := by simp only [η]; linarith
  set m0 := (1 - η) ^ 2 / (1 + η) ^ 3
  have hm0 : 0 ≤ m0 := by positivity
  have hm01 : m0 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg η]
  have hmain : 1 - θ / 2 ≤ m0 * (1 - 2 * η) := by
    simp only [m0]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hθη : θ' = 16 * η := by simp only [η]; ring
    have h1 : (1 - θ / 2) * (1 + η) ^ 3 ≤ (1 - 8 * η) * (1 + η) ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith [sq_nonneg η, mul_pos hη0 hη0, pow_pos hη0 3, pow_pos hη0 4]
  obtain ⟨K, hK0, τ, hτ, hb⟩ := hdisp η hη0 (by linarith)
  obtain ⟨R, hR⟩ : ∃ R, K * τ R ^ 2 ≤ θ / 6 := by
    have ht : Tendsto (fun R => K * τ R ^ 2) atTop (𝓝 0) := by
      simpa using (hτ.pow 2).const_mul K
    exact (ht.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < θ / 6))).exists
  set ζ := θ / (6 * (K + 2))
  have hζ : 0 < ζ := by positivity
  filter_upwards [hb R ζ hζ] with n hn v
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (hJ0 n v)) (hn v)
  have hζK : ζ * (m0 + K + 1) ≤ θ / 3 := by
    have : ζ * (K + 2) = θ / 6 := by simp only [ζ]; field_simp
    nlinarith
  nlinarith

/-! ## `prop:density`(c): consequences -/

/-- **`prop:density`(c), two-sided bound**: from (a) at `ϱ₊ = ρ₊` (its hypotheses follow from (E2) and
`N_nr_n → 0`) and (b), `(1-θ)J^ρ_n ≤ Iₙ ≤ (1+θ)J^{(ρ₊)}_n` on the jet block for all large `n`. -/
theorem P2_density_two_sided {q : ℕ} {Iq Jrho Jplus : ℕ → (Fin q → ℝ) → ℝ}
    (hup : ∀ θ > (0 : ℝ), ∀ᶠ n in atTop, ∀ v, Iq n v ≤ (1 + θ) * Jplus n v)
    (hlow : ∀ θ > (0 : ℝ), ∀ᶠ n in atTop, ∀ v, (1 - θ) * Jrho n v ≤ Iq n v) :
    ∀ θ > (0 : ℝ), ∀ᶠ n in atTop, ∀ v, (1 - θ) * Jrho n v ≤ Iq n v ∧ Iq n v ≤ (1 + θ) * Jplus n v := by
  intro θ hθ
  filter_upwards [hup θ hθ, hlow θ hθ] with n h1 h2 v
  exact ⟨h2 v, h1 v⟩

/-- **`prop:density`(c), uniform density, jet block**: if `ρ ≡ 1/|D|` (so `J^{(ρ₊)}_n = J^ρ_n`), the jet blocks
`Iₙ`, `J^ρ_n` (matrices, `J^ρ_n ⪰ 0`, `I_{n,aa} > 0`) satisfy, for every `θ > 0` and all large `n`,
`|wᵀΔ(Iₙ - J^ρ_n)Δw| ≤ θ|w|²` with `Δ = diag(Iₙ)^{-1/2}` (the paper's `‖Δ(Iₙ - J^ρ_n)Δ‖_op ≤ 2qθ`). -/
theorem P2_density_uniform_jet {q : ℕ} {Im Jm : ℕ → Matrix (Fin q) (Fin q) ℝ}
    (hJ : ∀ n, (Jm n).PosSemidef) (hIpos : ∀ᶠ n in atTop, ∀ a, 0 < Im n a a)
    (hup : ∀ θ > (0 : ℝ), ∀ᶠ n in atTop, ∀ v, v ⬝ᵥ (Im n *ᵥ v) ≤ (1 + θ) * (v ⬝ᵥ (Jm n *ᵥ v)))
    (hlow : ∀ θ > (0 : ℝ), ∀ᶠ n in atTop, ∀ v, (1 - θ) * (v ⬝ᵥ (Jm n *ᵥ v)) ≤ v ⬝ᵥ (Im n *ᵥ v)) :
    ∀ θ > (0 : ℝ), ∀ᶠ n in atTop, ∀ w : Fin q → ℝ,
      |w ⬝ᵥ ((diagonal (fun a => (Real.sqrt (Im n a a))⁻¹) * (Im n - Jm n) *
        diagonal (fun a => (Real.sqrt (Im n a a))⁻¹)) *ᵥ w)| ≤ θ * ∑ a, w a ^ 2 := by
  intro θ hθ
  set θ₀ := min (1 / 2) (θ / (2 * q + 1))
  have hθ₀ : 0 < θ₀ := lt_min (by norm_num) (by positivity)
  have hθ₀2 : θ₀ ≤ 1 / 2 := min_le_left _ _
  have hθ₀q : θ₀ ≤ θ / (2 * q + 1) := min_le_right _ _
  filter_upwards [hup θ₀ hθ₀, hlow θ₀ hθ₀, hIpos] with n h1 h2 hI w
  have hrel : ∀ v : Fin q → ℝ, |v ⬝ᵥ ((Im n - Jm n) *ᵥ v)| ≤ θ₀ * (v ⬝ᵥ (Jm n *ᵥ v)) := fun v => by
    rw [sub_mulVec, dotProduct_sub, abs_le]
    constructor <;> nlinarith [h1 v, h2 v]
  have h := GaussianLean.normalized_quad_le_of_rel (hJ n) hθ₀.le (by linarith) hrel hI w
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun a _ => sq_nonneg _))
  have h1θ : (1 - θ₀)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc θ₀ * (q * (1 - θ₀)⁻¹) ≤ θ₀ * (q * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1θ hq0) hθ₀.le
    _ = (2 * q) * θ₀ := by ring
    _ ≤ (2 * q + 1) * θ₀ := by nlinarith
    _ ≤ (2 * q + 1) * (θ / (2 * q + 1)) := mul_le_mul_of_nonneg_left hθ₀q (by positivity)
    _ = θ := by field_simp

/-- **`prop:density`(c), noise entry**: with `I_{n,εε}/(n/(2σ_ε⁴)) → 1` (`prop:nlnoise`), the `(ε,ε)` entry
`Δ²_{n,εε}(I_{n,εε} - n/(2σ_ε⁴)) = 1 - (n/(2σ_ε⁴))/I_{n,εε}` of `Δₙ(Iₙ - J̄ₙ)Δₙ` tends to `0`. -/
theorem P2_density_noise_entry {Iee a : ℕ → ℝ} (h : Tendsto (fun n => Iee n / a n) atTop (𝓝 1)) :
    Tendsto (fun n => 1 - a n / Iee n) atTop (𝓝 0) := by
  have h' : Tendsto (fun n => (Iee n / a n)⁻¹) atTop (𝓝 1) := by
    simpa using h.inv₀ one_ne_zero
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h'
  simpa [inv_div] using this

/-- **`prop:density`(c)** for `ρ ≡ 1/|D|`: `Δₙ(Iₙ - J̄ₙ)Δₙ → 0`, entry by entry of the block structure: the jet
block (`P2_density_uniform_jet`, from (a) and (b)), the noise entry (`P2_density_noise_entry`) and the cross
entries `Δ_{n,aa}Δ_{n,εε}I_{n,aε} → 0` (`J̄ₙ` has zero cross entries; input `hcross` from `prop:nlnoise`). -/
theorem P2_prop_density_c {q : ℕ} {Im Jm : ℕ → Matrix (Fin q) (Fin q) ℝ} {Iee nsig : ℕ → ℝ}
    {cross : ℕ → Fin q → ℝ}
    (hJ : ∀ n, (Jm n).PosSemidef) (hIpos : ∀ᶠ n in atTop, ∀ a, 0 < Im n a a)
    (hup : ∀ θ > (0 : ℝ), ∀ᶠ n in atTop, ∀ v, v ⬝ᵥ (Im n *ᵥ v) ≤ (1 + θ) * (v ⬝ᵥ (Jm n *ᵥ v)))
    (hlow : ∀ θ > (0 : ℝ), ∀ᶠ n in atTop, ∀ v, (1 - θ) * (v ⬝ᵥ (Jm n *ᵥ v)) ≤ v ⬝ᵥ (Im n *ᵥ v))
    (hnoise : Tendsto (fun n => Iee n / nsig n) atTop (𝓝 1))
    (hcross : ∀ a, Tendsto (fun n => cross n a) atTop (𝓝 0)) :
    (∀ θ > (0 : ℝ), ∀ᶠ n in atTop, ∀ w : Fin q → ℝ,
      |w ⬝ᵥ ((diagonal (fun a => (Real.sqrt (Im n a a))⁻¹) * (Im n - Jm n) *
        diagonal (fun a => (Real.sqrt (Im n a a))⁻¹)) *ᵥ w)| ≤ θ * ∑ a, w a ^ 2) ∧
    Tendsto (fun n => 1 - nsig n / Iee n) atTop (𝓝 0) ∧
    (∀ a, Tendsto (fun n => cross n a - 0) atTop (𝓝 0)) :=
  ⟨P2_density_uniform_jet hJ hIpos hup hlow, P2_density_noise_entry hnoise,
    fun a => by simpa using hcross a⟩

end
end GaussianLean.Skeleton

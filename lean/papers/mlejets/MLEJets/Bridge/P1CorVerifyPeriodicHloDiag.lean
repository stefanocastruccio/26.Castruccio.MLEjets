import MLEJets.Bridge.P1CorVerifyPeriodicHloAux

/-!
# `cor:verify`(b), periodic designs, part 71: the lower half on the diagonal, `h → 0`

Paper: `supp/part1.tex`, proof of `thm:gdperiodic` (l.465-486, *lower bound*), for the fixed score `g = ∂_cf₀`
(`gdPeriodicInfoConcl_of_diag_lower_fam` needs the lower half only on the diagonal). For every `ε > 0`, eventually
`(1 − ε)Ĩ^per_{h_n,cc} ≤ Iθ_{n,cc}`.

The proof takes the limits of the paper in the order: taper `χ` (`exists_taper_interior`, `0 ≤ χ ≤ 1`,
`∫χ² ≥ (1 − ε/8)|D̄|`, Fourier decay `N = 2d + s + 3`, so `N − r > d + s` with `r = d + 1`); the shrink factors
`c' = 1 − τ`, `c_s = 1 − τ/2`, and `η' = δ = ε' = τ` small (`α(τ) → 1`); the taper constant `η` small (`η → 0` in
`(L^d/Iχ + η)(1+η)²`, and against the relative-error constant); `ρ₀` (`taperCols_info_ge_cells_env_Y`); then `n → ∞`:
`h_n ≤ 1`, the geometry of the shrunken cell, `Ĩ^per_{cc} → ∞` (from `Δ_n → 0` and Assumption C),
the alias tail `h^{N−r}|K|/h^s → 0` (`tendsto_floor_ratio_ev`, `card_blocks_mul_pow_le`), `t = κ''/h → ∞`, and the
taper constants (`tendsto_const_integral_diag_var`).

Hypotheses taken from the paper:
* the design is the **full** periodic design `T_h = {h(x_r + λ)} ∩ D` (`supp/part1.tex` l.434): every pattern point in
  `int D` is a design point (`hfull`);
* Assumption C for `Ĩ^per` (`supp/part1.tex` l.444: `Ĩ^per_{h,jj} ≥ c∫_{C_{h,Λ}}m_j²`), here eventually in `n`;
* `Δ_{h,cc} = (Ĩ^per_{h,cc})^{-1/2} → 0` (`supp/part3.tex` l.60-62, consequence of Assumption C);
* `|∂D| = 0` (the domain is Jordan measurable, needed for the tapers filling `D`);
* `hslow` (ass:B (B1) for `f₀`) and `hsoscR` (ass:B (B2), `supp/part3.tex` l.40), as in `taperCols_info_ge_cells_env`.

* **`hlo_diag_fam`**: `(1 − ε)Ĩ^per_{cc} ≤ Iθ_{cc}` eventually;
* **`hlo_diag_fam_qbil`**: the form of the hypothesis `hlo` of `gdPeriodicInfoConcl_of_diag_lower_fam`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Periodic

open Filter Topology

/-- `T ≤ k/h_n` eventually when `h_n → 0⁺`, `k > 0`. -/
lemma ev_le_const_div {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) {k : ℝ} (hk : 0 < k)
    (T : ℝ) : ∀ᶠ n in atTop, T ≤ k / h n := by
  have hT1 : 0 < k / (|T| + 1) := by positivity
  filter_upwards [hh0.eventually (gt_mem_nhds hT1)] with n hn
  rw [le_div_iff₀ (hh n)]
  have h1 : h n * (|T| + 1) < k := by rwa [lt_div_iff₀ (by positivity)] at hn
  have h2 : T * h n ≤ |T| * h n := mul_le_mul_of_nonneg_right (le_abs_self T) (hh n).le
  nlinarith [hh n]

lemma mul3_le_mul3 {a a' b b' c c' : ℝ} (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (hc' : 0 ≤ c') : a' * b' * c' ≤ a * b * c := by
  have h1 := mul_le_mul ha hb hb' (ha'.trans ha)
  exact mul_le_mul h1 hc hc' (mul_nonneg (ha'.trans ha) (hb'.trans hb))

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Taper GaussianLean.Poisson
  MLEJets.Periodic MLEJets.Periodic.PerPattern Pointwise

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `Q_{Iθ}(e_c) = Iθ_{cc} = ½tr(Σ⁻¹Σ[∂_cf₀]Σ⁻¹Σ[∂_cf₀])` on a periodic design. -/
lemma Iθ_diag_eq_trace (Pat : PerPattern d p) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E)
    (hx : ∀ n, Function.Injective (x n)) (n : ℕ) {h : ℝ} (r : Fin (K n) → Fin p) (lam : Fin (K n) → Fin d → ℤ)
    (hxe : ∀ j, x n j = WithLp.toLp 2 (Pat.tpt h (r j) (lam j))) (c : Fin q) :
    P.Iθ K x hx n c c =
      ((specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E)) fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
        specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E)) (fun ω => P.g0R c (WithLp.ofLp ω)) *
        (specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E)) fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
        specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E))
          (fun ω => P.g0R c (WithLp.ofLp ω))).trace / 2 := by
  have H := P.qbil_Iθ_eq_trace Pat K x hx n r lam hxe (Pi.single c 1)
  rw [qbil_single] at H
  have hgv : P.gv (Pi.single c 1) = P.g0R c := funext (P.gv_single c)
  rw [hgv] at H
  exact H

/-- `Ĩ^per_{h,cc} = |D|/(2(2π)^d)∫_{C_{h,Λ}}tr𝔅_c²`. -/
lemma Iper_diag_eq_cell (Pat : PerPattern d p) (hD : Pat.Distinct) {vD h : ℝ} (hh : 0 < h) (c : Fin q) :
    Pat.Iper vD h P.f0R P.g0R c c =
      vD / (2 * (2 * π) ^ d) * ∫ ω in Pat.cell h, Pat.trI h P.f0R (P.g0R c) (P.g0R c) ω := by
  have H := P.qbil_Iper_eq_cell Pat hD (vD := vD) hh (Pi.single c 1)
  rw [qbil_single, Matrix.of_apply] at H
  have hgv : P.gv (Pi.single c 1) = P.g0R c := funext (P.gv_single c)
  rw [hgv] at H
  exact H

set_option maxHeartbeats 1600000 in
/-- **The lower half on the diagonal** (`supp/part1.tex` l.465-486): for the full periodic design, Assumption C for
`Ĩ^per` and `Δ_{h,cc} → 0`, for every `ε > 0`, eventually `(1 − ε)Ĩ^per_{h_n,cc} ≤ Iθ_{n,cc}`. -/
theorem hlo_diag_fam (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hD0 : 0 < (volume (closure Dd)).toReal)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (hsoscR : ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε * wN (P.γ a) ‖ξ‖)
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (c : Fin q)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, cA * ∫ ω in Pat.cell (h n), wN (P.γ c) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R c c)
    (hΔ : Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R c c ^ (-(1 : ℝ) / 2)) atTop
      (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      (1 - ε) * Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R c c ≤ P.Iθ K x hx n c c := by
  set vD := (volume (closure Dd)).toReal with hvD
  set I : ℕ → ℝ := fun n => Pat.Iper vD (h n) P.f0R P.g0R c c with hIdef
  set X : ℕ → ℝ := fun n => ∫ ω in Pat.cell (h n), Pat.trI (h n) P.f0R (P.g0R c) (P.g0R c) ω with hXdef
  set W : ℕ → ℝ := fun n => ∫ ω in Pat.cell (h n), wN (P.γ c) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 with hWdef
  obtain ⟨cA, hcA, hCev⟩ := hC
  have hk0 : 0 < 2 * (2 * π) ^ d := by positivity
  have hvD0 : vD ≠ 0 := hD0.ne'
  have hIX : ∀ n, I n = vD / (2 * (2 * π) ^ d) * X n := fun n => P.Iper_diag_eq_cell Pat hD (hh n) c
  have hIpos : ∀ᶠ n in atTop, 0 < I n := hCev.mono fun n hn =>
    lt_of_lt_of_le (mul_pos hcA (Pat.integral_cell_pos (hh n) (P.γ_nonneg c))) hn
  have hIinf : Tendsto I atTop atTop := tendsto_atTop_of_rpow_neg_half hIpos hΔ
  have hXinf : Tendsto X atTop atTop := by
    have := hIinf.atTop_mul_const (r := 2 * (2 * π) ^ d / vD) (by positivity)
    refine this.congr fun n => ?_
    rw [hIX n]; field_simp
  set w0 := vD / (2 * (2 * π) ^ d) / cA with hw0
  have hw00 : 0 ≤ w0 := by positivity
  have hWX : ∀ᶠ n in atTop, W n ≤ w0 * X n := hCev.mono fun n hn => by
    have : cA * W n ≤ vD / (2 * (2 * π) ^ d) * X n := by rw [← hIX n]; exact hn
    rw [hw0, div_mul_eq_mul_div, le_div_iff₀ hcA]; linarith
  have hIθ : ∀ n, P.Iθ K x hx n c c =
      ((specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)) : E))
          fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
        specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)) : E))
          (fun ω => P.g0R c (WithLp.ofLp ω)) *
        (specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)) : E))
          fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
        specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)) : E))
          (fun ω => P.g0R c (WithLp.ofLp ω))).trace / 2 := fun n =>
    P.Iθ_diag_eq_trace Pat K x hx n (r n) (lam n) (hxe n) c
  have key : ∀ ε, 0 < ε → ε < 1 → ∀ᶠ n in atTop, (1 - ε) * I n ≤ P.Iθ K x hx n c c := by
    intro ε hε hε1
    set e8 := 1 - ε / 8 with he8
    have he80 : 0 < e8 := by linarith
    -- the taper
    obtain ⟨χ, hχ, hts, hbd, hIχ⟩ :=
      GaussianLean.TaperChristoffel.exists_taper_interior hDb hfr (ε := vD * ε / 8) (by positivity)
    set Iχ := ∫ x, χ x ^ 2 with hIχdef
    have hIχe : e8 * vD ≤ Iχ := by rw [he8]; linarith
    have hIχpos : 0 < Iχ := lt_of_lt_of_le (mul_pos he80 hD0) hIχe
    have hne : ∃ x, χ x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have : Iχ = 0 := by simp [hIχdef, hcon]
      linarith
    obtain ⟨a, L, hL, hcube⟩ := GaussianLean.TaperChristoffel.exists_cube_of_isBounded
      (S := tsupport χ) (IsCompact.isBounded hχ.compact)
    have hsupp : Function.support χ ⊆ cube a L := (subset_tsupport χ).trans hcube
    have hB : ∀ x, |χ x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hbd x).1], (hbd x).2⟩
    set r0 : ℝ := d + 1 with hr0
    set Nn : ℝ := 2 * d + P.s + 3 with hNn
    have hs := P.s_gt
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hr : (d : ℝ) < r0 := by rw [hr0]; linarith
    have hrN : r0 ≤ Nn := by rw [hr0, hNn]; linarith
    have hN : (d : ℝ) < Nn := by linarith
    have hNr : (d : ℝ) + P.s < Nn - r0 := by rw [hr0, hNn]; linarith
    have hNr' : r0 < Nn := by linarith
    have hχc : Continuous χ := hχ.smooth.continuous
    have hcχ : Continuous (cplx χ) := Complex.continuous_ofReal.comp hχc
    have hg : Decay (cplx χ) Nn := decay_of_compact hcχ hχ.cplx.compact Nn
    obtain ⟨Cχ, hCχ, hF⟩ := hχ.cplx.rapidDecay Nn
    have hFc := hχ.cplx.continuous_angFT
    obtain ⟨C, hC0, Csh, hCsh0, κ, hκ, HY⟩ := P.taperCols_info_ge_cells_env_Y Pat hD hslow hsoscR c hχ hne a hL
      hsupp hB hr hrN hcχ hN hg hCχ hF hFc hχ.cplx.rapidDecay 1 zero_le_one
    -- the small parameter `τ` (`c' = 1 − τ`, `η' = δ = ε' = τ`)
    set γ := P.γ c with hγ
    set G4 : ℝ := p * (q * ((2 ^ γ) ^ 2 * w0)) with hG4
    have hgc : ContinuousAt (fun τ : ℝ => ((1 - Csh * τ * w0) / (1 + τ) ^ 2 - (τ ^ 2 + τ) * G4) / (1 + τ)) 0 := by
      fun_prop (disch := simp)
    have hev1 : ∀ᶠ τ in 𝓝 (0 : ℝ), e8 < ((1 - Csh * τ * w0) / (1 + τ) ^ 2 - (τ ^ 2 + τ) * G4) / (1 + τ) :=
      hgc.eventually (lt_mem_nhds (by norm_num [he8]; linarith))
    obtain ⟨τ, hτg, hτpos, hτhalf⟩ : ∃ τ, e8 < ((1 - Csh * τ * w0) / (1 + τ) ^ 2 - (τ ^ 2 + τ) * G4) / (1 + τ) ∧
        0 < τ ∧ τ < 1 / 2 := by
      have h2 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo 0 (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
      obtain ⟨τ, h1, h3⟩ := ((hev1.filter_mono nhdsWithin_le_nhds).and h2).exists
      exact ⟨τ, h1, h3.1, h3.2⟩
    set α := ((1 - Csh * τ * w0) / (1 + τ) ^ 2 - (τ ^ 2 + τ) * G4) / (1 + τ) with hα
    have hα0 : 0 < α := lt_trans he80 hτg
    set ν : ℝ := (2 * π / L) ^ d with hν
    have hν0 : 0 < ν := by positivity
    have hLν : L ^ d * ν = (2 * π) ^ d := by rw [hν, ← mul_pow]; congr 1; field_simp
    set ε₀ : ℝ := ε / 16 with hε₀
    set Kp : ℝ := (2 * π) ^ d * Iχ with hKp
    have hKp0 : 0 < Kp := mul_pos (by positivity) hIχpos
    have hεK : 0 < ε₀ * Kp / 4 := div_pos (mul_pos (by positivity) hKp0) (by norm_num)
    set R0 : ℝ := √(2 * (p * ((2 ^ γ) ^ 2 * w0)) / α) with hR0
    have hR00 : 0 ≤ R0 := Real.sqrt_nonneg _
    -- the taper constant `η`
    have hLI : 0 < L ^ d * 1 ^ 2 / Iχ := div_pos (by positivity) hIχpos
    have hψc : ContinuousAt (fun η : ℝ => ((2 * Real.pi) ^ d * Iχ) /
        ((L ^ d * 1 ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ)) *
      (((2 * Real.pi) ^ d * Iχ) / ((1 + η) * ((2 * Real.pi) ^ d * Iχ)))) 0 := by
      have hd1 : (L ^ d * 1 ^ 2 / Iχ + 0) * (1 + 0) * ((2 * Real.pi) ^ d * Iχ) ≠ 0 := by
        rw [add_zero, add_zero, mul_one]; exact (mul_pos hLI hKp0).ne'
      have hd2 : (1 + 0) * ((2 * Real.pi) ^ d * Iχ) ≠ 0 := by rw [add_zero, one_mul]; exact hKp0.ne'
      fun_prop (disch := assumption)
    have hψ0 : ((2 * Real.pi) ^ d * Iχ) /
        ((L ^ d * 1 ^ 2 / Iχ + 0) * (1 + 0) * ((2 * Real.pi) ^ d * Iχ)) *
      (((2 * Real.pi) ^ d * Iχ) / ((1 + 0) * ((2 * Real.pi) ^ d * Iχ))) = Iχ / L ^ d := by
      simp only [add_zero, mul_one, one_pow, one_mul]
      have : (0 : ℝ) < L ^ d := by positivity
      field_simp
    have hev2 : ∀ᶠ η in 𝓝 (0 : ℝ), e8 * (Iχ / L ^ d) < ((2 * Real.pi) ^ d * Iχ) /
        ((L ^ d * 1 ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ)) *
      (((2 * Real.pi) ^ d * Iχ) / ((1 + η) * ((2 * Real.pi) ^ d * Iχ))) ∧ η * R0 < ε₀ * Kp / 4 := by
      refine (hψc.eventually (lt_mem_nhds ?_)).and ?_
      · beta_reduce
        rw [hψ0]
        have : 0 < Iχ / L ^ d := div_pos hIχpos (by positivity)
        have : e8 < 1 := by rw [he8]; linarith
        nlinarith
      · have hc2 : ContinuousAt (fun η : ℝ => η * R0) 0 := by fun_prop
        exact hc2.eventually (gt_mem_nhds (by simpa using hεK))
    have hIoi : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨η, ⟨hηψ, hηR⟩, hη0⟩ := ((hev2.filter_mono nhdsWithin_le_nhds).and hIoi).exists
    have hη0' : 0 < η := hη0
    obtain ⟨ρ₀, Hn⟩ := HY η hη0' τ hτpos τ hτpos
    set ρc := 2 * π / L * √d / 2 with hρc
    set Bl := p * (q * P.Cℓ ^ 2) * (volume (Metric.ball (0 : E) (ρ₀ + ρc))).toReal with hBl
    set β := Bl / ((1 + τ) ^ 2 * (1 + τ)) with hβ
    set cs := 1 - τ / 2 with hcs
    set c' := 1 - τ with hc'
    set F := √(frob Pat.Bᵀ) with hFdef
    have hF0 : 0 < F := Real.sqrt_pos.2 (frob_pos Pat.Bᵀ)
    have h1cs : 1 - cs = τ / 2 := by rw [hcs]; ring
    have hcsc : cs - c' = τ / 2 := by rw [hcs, hc']; ring
    set κ'' := (1 - cs) * π / F with hκ''
    have hκ''0 : 0 < κ'' := by rw [hκ'', h1cs]; positivity
    have hcs0 : 0 < cs := by rw [hcs]; linarith
    have hcs1 : cs < 1 := by rw [hcs]; linarith
    -- the block sets
    have hfin : ∀ n, {m : Fin d → ℤ | WithLp.ofLp (lat L m) ∈ cs • Pat.cell (h n) ∧ ρ₀ ≤ ‖lat L m‖}.Finite :=
      fun n => (Pat.finite_blocks (hh n) hL (Pat.cell (h n)) subset_rfl).subset fun m hm => by
        obtain ⟨k', hk', hk⟩ := hm.1
        show WithLp.ofLp (lat L m) ∈ Pat.cell (h n)
        rw [← hk]; exact Pat.smul_mem_cell (hh n) hcs0.le hcs1.le hk'
    set Kf : ℕ → Finset (Fin d → ℤ) := fun n => (hfin n).toFinset with hKfdef
    have hKf : ∀ n m, m ∈ Kf n ↔ WithLp.ofLp (lat L m) ∈ cs • Pat.cell (h n) ∧ ρ₀ ≤ ‖lat L m‖ := fun n m => by
      simp only [hKfdef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    obtain ⟨CK, hCK⟩ := Pat.card_blocks_mul_pow_le hL
    have hh1ev : ∀ᶠ n in atTop, h n ≤ 1 := (hh0.eventually (gt_mem_nhds one_pos)).mono fun n hn => hn.le
    have hKcard : ∀ᶠ n in atTop, ((Kf n).card : ℝ) * h n ^ d ≤ CK := hh1ev.mono fun n hn =>
      hCK (h n) (hh n) hn (Kf n) fun m hm => by
        obtain ⟨k', hk', hk⟩ := ((hKf n m).1 hm).1
        rw [← hk]; exact Pat.smul_mem_cell (hh n) hcs0.le hcs1.le hk'
    have hone : ∀ᶠ n in atTop, (((fun _ : ℕ => 1) n : ℕ) : ℝ) * h n ^ d ≤ 1 := hh1ev.mono fun n hn => by
      simp only [Nat.cast_one, one_mul]; exact pow_le_one₀ (hh n).le hn
    set If := ∫ ω, |P.f0R ω| with hIf
    set IG := ∫ ω, |P.g0R c ω| with hIG
    have hT1 := P.tendsto_floor_ratio_ev hh hh0 hNr hKcard hκ If
    have hT2 := P.tendsto_floor_ratio_ev hh hh0 hNr hone hκ If
    have hT3 := P.tendsto_floor_ratio_ev hh hh0 hNr hKcard hκ 1
    have hT4 := P.tendsto_floor_ratio_ev hh hh0 hNr hone hκ 1
    have hc2 : Tendsto (fun n => h n ^ (Nn - r0) * (If / (κ * h n ^ P.s))) atTop (𝓝 0) :=
      hT2.congr fun n => by simp only [Nat.cast_one, one_mul]
    -- the constants of the taper bound
    have hpos : 0 < (L ^ d * 1 ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ) :=
      mul_pos (mul_pos (by linarith) (by linarith)) hKp0
    have hpos1 : 0 < (1 + η) * ((2 * Real.pi) ^ d * Iχ) := mul_pos (by linarith) hKp0
    have hlim := Pat.tendsto_const_integral_diag_var hh hh0 (Cχ := Cχ) hκ''0 hNr' (Kc := fun n => (Kf n).card)
      (If := fun _ => If) (c := fun n => κ * h n ^ P.s) hT1 hc2 L 1 Iχ η hpos hpos1
    have hψpos : 0 < ((2 * Real.pi) ^ d * Iχ) /
        ((L ^ d * 1 ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ)) *
      (((2 * Real.pi) ^ d * Iχ) / ((1 + η) * ((2 * Real.pi) ^ d * Iχ))) :=
      mul_pos (div_pos hKp0 hpos) (div_pos hKp0 hpos1)
    set ψη := ((2 * Real.pi) ^ d * Iχ) /
        ((L ^ d * 1 ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ)) *
      (((2 * Real.pi) ^ d * Iχ) / ((1 + η) * ((2 * Real.pi) ^ d * Iχ))) with hψη
    have he81 : e8 < 1 := by rw [he8]; linarith
    have hratio := hlim.eventually (lt_mem_nhds (mul_lt_of_lt_one_right hψpos he81))
    -- the alias term of the relative-error condition
    have hX' : Tendsto (fun n => h n ^ (Nn - r0) * (p * IG / (κ * h n ^ P.s) * (1 + p * (Kf n).card))) atTop
        (𝓝 0) := by
      have := (hT4.const_mul (p * IG)).add (hT3.const_mul (p * IG * p))
      rw [mul_zero, mul_zero, add_zero] at this
      refine this.congr fun n => ?_
      simp only [Nat.cast_one, one_mul]
      ring
    have hQlim := Pat.tendsto_A_sq_qKapS_mul hh hh0 (Cχ := Cχ) hκ''0 hNr' hX'
    have hQev := hQlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε₀ * Kp / 2 by linarith))
    -- `t → ∞` and the geometry of the shrunken cell
    have htev := ev_le_const_div hh hh0 hκ''0 (C * R0 / (ε₀ * Kp / 4))
    have hr1ev := ev_le_const_div hh hh0 (k := (cs - c') * (2 * π) / F) (by rw [hcsc]; positivity) (2 * ρc)
    have hr2ev := ev_le_const_div hh hh0 hκ''0 ρc
    -- `X → ∞`
    have hXev := hXinf.eventually_ge_atTop (max (8 * β / (α * ε)) (2 * ν / α))
    filter_upwards [hh1ev, hWX, hXev, hr1ev, hr2ev, htev, hQev, hratio] with n hn1 hWn hXn hr1n hr2n htn hQn hrn
    have hhn := hh n
    -- the design
    have hcov : ∀ r₀ l, cplx χ (WithLp.toLp 2 (Pat.tpt (h n) r₀ l)) ≠ 0 → ∃ j, r n j = r₀ ∧ lam n j = l := by
      intro r₀ l hne0
      refine hfull n r₀ l (hts (subset_tsupport χ ?_))
      intro h0
      exact hne0 (by simp only [cplx, h0, Complex.ofReal_zero])
    have hinj : ∀ i j, r n i = r n j → lam n i = lam n j → i = j := by
      intro i j h1 h2; apply hx n; rw [hxe n i, hxe n j, h1, h2]
    have hinj' : Function.Injective (fun j => (WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)) : E)) := by
      intro i j hij; apply hx n; rw [hxe n i, hxe n j]; exact hij
    have hPD := specCov_posDef hinj' P.f0R_ofLp_integrable (fun ω => P.f0R_pos _)
    -- the geometry
    have hr1 : 2 * ρc ≤ (cs - c') * (2 * π / h n / F) := by
      have e : (cs - c') * (2 * π / h n / F) = (cs - c') * (2 * π) / F / h n := by ring
      rw [e]; exact hr1n
    set t := κ'' / h n with ht
    have ht_eq : (1 - cs) * π / (h n * F) = t := by rw [ht, hκ'']; field_simp
    have hr2 : ρc ≤ (1 - cs) * (π / (h n * F)) := by
      have e : (1 - cs) * (π / (h n * F)) = t := by rw [← ht_eq]; ring
      rw [e]; exact hr2n
    have hKin : ∀ m ∈ Kf n, WithLp.ofLp (lat L m) ∈ cs • Pat.cell (h n) := fun m hm => ((hKf n m).1 hm).1
    have hKρ : ∀ m ∈ Kf n, ρ₀ ≤ ‖lat L m‖ := fun m hm => ((hKf n m).1 hm).2
    have hKall : ∀ m, WithLp.ofLp (lat L m) ∈ cs • Pat.cell (h n) → ρ₀ ≤ ‖lat L m‖ → m ∈ Kf n :=
      fun m h1 h2 => (hKf n m).2 ⟨h1, h2⟩
    -- the lower bound `Y` of the block sum
    set Yv := Ylow (X n) (W n) Bl ν τ τ τ Csh c' p q γ with hYv
    have hαeq : ((1 - Csh * (1 - c') * w0) / (1 + τ) ^ 2 - (1 + τ⁻¹) * (p : ℝ) * (τ ^ 2 * (q * ((2 ^ γ) ^ 2 * w0)))) /
        (1 + τ) = α := by
      rw [hα, hG4, hc']; field_simp; ring
    have hYge := Ylow_ge (X := X n) (W := W n) (Bl := Bl) (ν := ν) (η' := τ) (δ := τ) (ε' := τ) (Csh := Csh)
      (c' := c') (pc := p) (qc := q) (γ := γ) (w0 := w0) hν0 hτpos.le hτpos (by rw [hc']; linarith) hCsh0
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hWn
    rw [hαeq, ← hβ, ← hYv] at hYge
    have hβ0 : 0 ≤ β := by
      rw [hβ, hBl]; positivity
    have hX1 : 8 * β / (α * ε) ≤ X n := (le_max_left _ _).trans hXn
    have hX2 : 2 * ν / α ≤ X n := (le_max_right _ _).trans hXn
    have hαε : 0 < α * ε := mul_pos hα0 hε
    have hβX : β ≤ α * ε * X n / 8 := by
      rw [div_le_iff₀ hαε] at hX1; linarith only [hX1]
    have hXpos : 0 < X n := lt_of_lt_of_le (div_pos (mul_pos two_pos hν0) hα0) hX2
    have hY1 : α * e8 * X n / ν ≤ Yv := by
      refine le_trans ?_ hYge
      refine div_le_div_of_nonneg_right ?_ hν0.le
      rw [he8]; linarith only [hβX]
    have hYpos : 0 < Yv := lt_of_lt_of_le (div_pos (mul_pos (mul_pos hα0 he80) hXpos) hν0) hY1
    obtain ⟨v, hv⟩ : ∃ v, v = α * X n / (2 * ν) := ⟨_, rfl⟩
    have hv1 : 1 ≤ v := by
      rw [hv, le_div_iff₀ (mul_pos two_pos hν0)]
      rw [div_le_iff₀ hα0] at hX2; linarith only [hX2]
    have hvY : v ≤ Yv := by
      refine le_trans ?_ hY1
      rw [hv, div_le_div_iff₀ (mul_pos two_pos hν0) hν0]
      have h1 : 0 ≤ α * X n := (mul_pos hα0 hXpos).le
      have h2 : 0 ≤ 2 * e8 - 1 := by rw [he8]; linarith only [hε1]
      have key : 0 ≤ α * X n * ν * (2 * e8 - 1) := mul_nonneg (mul_nonneg h1 hν0.le) h2
      linarith only [key]
    -- the relative-error condition
    have hPl := integral_norm_sq_angFT_cplx hχ
    rw [← hIχdef, ← hKp] at hPl
    set A := h n ^ d * |Pat.B.det| with hA
    have hA0 : 0 < A := mul_pos (pow_pos hhn d) (abs_pos.2 Pat.B_det)
    have hAA : A⁻¹ ^ 2 * A ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hA0.ne', one_pow]
    have ht0 : 0 < t := div_pos hκ''0 hhn
    have hqK : 0 ≤ Pat.qKapS (h n) r0 Nn Cχ t := Pat.qKapS_nonneg hhn hCχ ht0.le
    have hIG : 0 ≤ IG := integral_nonneg fun _ => abs_nonneg _
    have hκh : 0 < κ * h n ^ P.s := mul_pos hκ (Real.rpow_pos_of_pos hhn _)
    have hpk : (0 : ℝ) ≤ p * (Kf n).card := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hQ : A ^ 2 * (p / (κ * h n ^ P.s) * Pat.qKapS (h n) r0 Nn Cχ t * IG * √(p * (Kf n).card)) ≤
        ε₀ * Kp / 2 := by
      have e : A ^ 2 * (p / (κ * h n ^ P.s) * Pat.qKapS (h n) r0 Nn Cχ t * IG * √(p * (Kf n).card)) =
          A ^ 2 * Pat.qKapS (h n) r0 Nn Cχ t * (p * IG / (κ * h n ^ P.s)) * √(p * (Kf n).card) := by ring
      have e2 : A ^ 2 * Pat.qKapS (h n) r0 Nn Cχ t * (p * IG / (κ * h n ^ P.s) * (1 + p * (Kf n).card)) =
          A ^ 2 * Pat.qKapS (h n) r0 Nn Cχ t * (p * IG / (κ * h n ^ P.s)) * (1 + p * (Kf n).card) := by ring
      have h0 : 0 ≤ A ^ 2 * Pat.qKapS (h n) r0 Nn Cχ t * (p * IG / (κ * h n ^ P.s)) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) hqK) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hIG) hκh.le)
      rw [e]
      have h3 := mul_le_mul_of_nonneg_left (sqrt_le_one_add hpk) h0
      have hQn' : A ^ 2 * Pat.qKapS (h n) r0 Nn Cχ t * (p * IG / (κ * h n ^ P.s) * (1 + p * (Kf n).card)) <
          ε₀ * Kp / 2 := hQn
      rw [e2] at hQn'
      linarith only [h3, hQn']
    have hu : √(p * ((2 ^ γ) ^ 2 * W n / ν)) ≤ R0 * √v := by
      have hR2 : R0 ^ 2 = 2 * (p * ((2 ^ γ) ^ 2 * w0)) / α := by
        rw [hR0, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (sq_nonneg _) hw00))) hα0.le)]
      have hle : p * ((2 ^ γ) ^ 2 * W n / ν) ≤ R0 ^ 2 * v := by
        rw [hR2, hv]
        have e : 2 * (p * ((2 ^ γ) ^ 2 * w0)) / α * (α * X n / (2 * ν)) = p * ((2 ^ γ) ^ 2 * (w0 * X n) / ν) := by
          field_simp
        rw [e]
        have : (2 ^ γ) ^ 2 * W n ≤ (2 ^ γ) ^ 2 * (w0 * X n) := mul_le_mul_of_nonneg_left hWn (sq_nonneg _)
        have := div_le_div_of_nonneg_right this hν0.le
        exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      calc √(p * ((2 ^ γ) ^ 2 * W n / ν)) ≤ √(R0 ^ 2 * v) := Real.sqrt_le_sqrt hle
        _ = R0 * √v := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR00]
    have hCt : (C * (1 + t) ^ (-(1 : ℝ)) + η) * R0 ≤ ε₀ * Kp / 2 := by
      rw [Real.rpow_neg_one]
      have h1 : C * R0 ≤ ε₀ * Kp / 4 * (1 + t) := by
        rw [div_le_iff₀ hεK] at htn; linarith only [htn, hεK]
      have h2 : C * (1 + t)⁻¹ * R0 ≤ ε₀ * Kp / 4 := by
        rw [mul_comm C, mul_assoc, inv_mul_le_iff₀ (by linarith only [ht0])]; linarith only [h1]
      linarith only [h2, hηR]
    have hCη : 0 ≤ C * (1 + t) ^ (-(1 : ℝ)) + η := by
      have : 0 ≤ (1 + t) ^ (-(1 : ℝ)) := Real.rpow_nonneg (by linarith) _
      have := mul_nonneg hC0 this; linarith only [this, hη0']
    have hsv : 1 ≤ √v := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hv1
    have hsY : √v ≤ √Yv := Real.sqrt_le_sqrt hvY
    have hrel : p / (κ * h n ^ P.s) * Pat.qKapS (h n) r0 Nn Cχ ((1 - cs) * π / (h n * F)) * IG *
          √(p * (Kf n).card) +
        (h n ^ d * |Pat.B.det|)⁻¹ ^ 2 * (C * (1 + (1 - cs) * π / (h n * F)) ^ (-(1 : ℝ)) + η) *
          √(p * ((2 ^ γ) ^ 2 * W n / ν)) ≤
        ε₀ * ((h n ^ d * |Pat.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)) * √Yv := by
      rw [ht_eq, hPl, ← hA]
      set Z := p / (κ * h n ^ P.s) * Pat.qKapS (h n) r0 Nn Cχ t * IG * √(p * (Kf n).card) with hZ
      have hZ' : Z = A⁻¹ ^ 2 * (A ^ 2 * Z) := by rw [← mul_assoc, hAA, one_mul]
      have hA2 : 0 < A⁻¹ ^ 2 := pow_pos (inv_pos.2 hA0) 2
      have h1 : (C * (1 + t) ^ (-(1 : ℝ)) + η) * √(p * ((2 ^ γ) ^ 2 * W n / ν)) ≤ ε₀ * Kp / 2 * √v := by
        calc (C * (1 + t) ^ (-(1 : ℝ)) + η) * √(p * ((2 ^ γ) ^ 2 * W n / ν))
            ≤ (C * (1 + t) ^ (-(1 : ℝ)) + η) * (R0 * √v) := mul_le_mul_of_nonneg_left hu hCη
          _ = (C * (1 + t) ^ (-(1 : ℝ)) + η) * R0 * √v := by ring
          _ ≤ ε₀ * Kp / 2 * √v := mul_le_mul_of_nonneg_right hCt (Real.sqrt_nonneg _)
      have h2 : A ^ 2 * Z + (C * (1 + t) ^ (-(1 : ℝ)) + η) * √(p * ((2 ^ γ) ^ 2 * W n / ν)) ≤
          ε₀ * Kp * √Yv := by
        have h0 : 0 < ε₀ * Kp := by linarith only [hεK]
        have k1 : ε₀ * Kp / 2 ≤ ε₀ * Kp / 2 * √v := le_mul_of_one_le_right (by linarith only [h0]) hsv
        have k2 : ε₀ * Kp * √v ≤ ε₀ * Kp * √Yv := mul_le_mul_of_nonneg_left hsY h0.le
        linarith only [hQ, h1, k1, k2]
      rw [hZ']
      have := mul_le_mul_of_nonneg_left h2 hA2.le
      calc A⁻¹ ^ 2 * (A ^ 2 * Z) + A⁻¹ ^ 2 * (C * (1 + t) ^ (-(1 : ℝ)) + η) * √(p * ((2 ^ γ) ^ 2 * W n / ν))
          = A⁻¹ ^ 2 * (A ^ 2 * Z + (C * (1 + t) ^ (-(1 : ℝ)) + η) * √(p * ((2 ^ γ) ^ 2 * W n / ν))) := by ring
        _ ≤ A⁻¹ ^ 2 * (ε₀ * Kp * √Yv) := this
        _ = ε₀ * (A⁻¹ ^ 2 * Kp) * √Yv := by ring
    have hε₀0 : 0 ≤ ε₀ := by rw [hε₀]; linarith only [hε]
    have hε₀1 : ε₀ ≤ 1 := by rw [hε₀]; linarith only [hε1]
    have hc'half : 1 / 2 ≤ c' := by rw [hc']; linarith only [hτhalf]
    have hc'cs : c' ≤ cs := by rw [hc', hcs]; linarith only [hτpos]
    have Hb := Hn hhn hn1 hc'half hc'cs hcs1 hr1 hr2 (r n) (lam n) hcov hinj hPD (Kf n) hKin hKρ hKall
      (Fintype.equivFin (↥(Kf n) × Fin p)).symm hε₀0 hε₀1 hτpos hYpos hrel
    rw [ht_eq, hPl, ← hA] at Hb
    have hrn' : ψη * e8 < (A⁻¹ ^ 2 * Kp) ^ 2 /
        (Pat.sharpGS (h n) r0 Nn Cχ L 1 Iχ η If (Kf n).card (κ * h n ^ P.s) t *
          Pat.sharpG1 (h n) r0 Nn Cχ Iχ η If (κ * h n ^ P.s) t) := hrn
    rw [mul_div_assoc] at Hb
    set ratio := (A⁻¹ ^ 2 * Kp) ^ 2 /
        (Pat.sharpGS (h n) r0 Nn Cχ L 1 Iχ η If (Kf n).card (κ * h n ^ P.s) t *
          Pat.sharpG1 (h n) r0 Nn Cχ Iχ η If (κ * h n ^ P.s) t) with hratio_def
    have hLd : 0 < L ^ d := pow_pos hL d
    have ha : e8 ≤ (1 - ε₀) ^ 2 := by
      rw [he8, hε₀]; nlinarith only [hε]
    have hb1 : e8 * (e8 * vD / L ^ d) ≤ ψη := by
      refine le_trans ?_ hηψ.le
      refine mul_le_mul_of_nonneg_left ?_ he80.le
      exact div_le_div_of_nonneg_right hIχe hLd.le
    have hb : e8 * (e8 * vD / L ^ d) * e8 ≤ ratio :=
      le_trans (mul_le_mul_of_nonneg_right hb1 he80.le) hrn'.le
    have hc : e8 * e8 * X n / ν ≤ Yv := by
      refine le_trans ?_ hY1
      refine div_le_div_of_nonneg_right ?_ hν0.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτg.le he80.le) hXpos.le
    have hb0 : 0 ≤ e8 * (e8 * vD / L ^ d) * e8 :=
      mul_nonneg (mul_nonneg he80.le (div_nonneg (mul_nonneg he80.le hD0.le) hLd.le)) he80.le
    have hc0 : 0 ≤ e8 * e8 * X n / ν := div_nonneg (mul_nonneg (mul_nonneg he80.le he80.le) hXpos.le) hν0.le
    have H3 := mul3_le_mul3 ha hb hc he80.le hb0 hc0
    have e6 : e8 * (e8 * (e8 * vD / L ^ d) * e8) * (e8 * e8 * X n / ν) = e8 ^ 6 * (vD * X n / (L ^ d * ν)) := by
      field_simp
    rw [e6, hLν] at H3
    have hpow : 1 - ε ≤ e8 ^ 6 := by
      have := one_sub_pow_six_ge (x := ε / 8) (by linarith only [hε]) (by linarith only [hε1])
      rw [he8]; linarith only [this, hε]
    have hVX : 0 ≤ vD * X n / (2 * π) ^ d := div_nonneg (mul_nonneg hD0.le hXpos.le) (by positivity)
    have H4 : (1 - ε) * (vD * X n / (2 * π) ^ d) ≤ e8 ^ 6 * (vD * X n / (2 * π) ^ d) :=
      mul_le_mul_of_nonneg_right hpow hVX
    rw [hIθ n, hIX n]
    have e7 : (1 - ε) * (vD / (2 * (2 * π) ^ d) * X n) = (1 - ε) * (vD * X n / (2 * π) ^ d) / 2 := by
      field_simp
    rw [e7]
    have H5 := H4.trans (H3.trans Hb)
    linarith only [H5]
  -- general `ε`
  intro ε hε
  have hm0 : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  have hm1 : min ε (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  filter_upwards [key _ hm0 hm1, hIpos] with n hn hIn
  refine le_trans ?_ hn
  exact mul_le_mul_of_nonneg_right (by linarith only [min_le_left ε (1 / 2)]) hIn.le

end MLEJets.Bridge.P1ScoreFamily

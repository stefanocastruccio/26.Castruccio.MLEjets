import MLEJets.NuisBiasFull

/-!
# `prop:nuisbias` (b), (c): trace estimates along a sequence of grids

The trace estimates behind `NuisBiasFull.P3_prop_nuisbias_full` along the grid design `T_n = D ∩ h_nℤ^d` of a model
(`h_n → 0`, any injective enumeration `m n` of the grid), for a single density `f_*` with the hypotheses of
`lem:pc-facts` and a symbol `|r_h| ≤ C_r m_{γ'}` on `C_h`.

* `nuisbias_seq_b_56a`: `tr(Σ*⁻¹Σ[r_hf*]) = c_D∫_{C_h}r_h + Err`, `|Err| ≤ ε∫_{C_h}m_{γ'} + K_ε`;
* `nuisbias_seq_c_56a`: `Δ_n tr(Σ*⁻¹Σ[s_nf*]Σ*⁻¹Σ[r_hf*]) → 0`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NuisBiasFull

open MeasureTheory Set Module Matrix GaussianLean GaussianLean.Poisson GaussianLean.TaperGrid
  GaussianLean.ShellEnvelope GaussianLean.FoldRatioBound GaussianLean.GridChristoffelTrace
  MLEJets.NuisBiasGrid MLEJets.NuisBiasLower MLEJets.NuisBiasPaper GaussianLean.Christoffel
open ProbabilityTheory Filter Topology
open scoped Real ENNReal InnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem nuisbias_seq_b_56a {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (hfr : volume (frontier D) = 0) {f : (Fin d → ℝ) → ℝ}
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A c C s : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s)
    (hA : 0 ≤ A) (hfm : Measurable f) (hf : ∀ η, HasFDerivAt f (f' η) η)
    (hf' : ∀ η, ‖f' η‖ ≤ A * wEnv 1 η * f η) (hev : ∀ η, f (-η) = f η)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hh0 : Tendsto h atTop (𝓝 0))
    {N : ℕ → ℕ} {m : ∀ n, Fin (N n) → (Fin d → ℤ)} (hm : ∀ n, Function.Injective (m n))
    {γ' Kr : ℝ} (hKr : 0 ≤ Kr) {r : ℝ → E → ℝ} (hrm : ∀ h, Measurable (r h))
    (hr : ∀ h, 0 < h → h ≤ 1 → ∀ ω ∈ (Ch h : Set E), |r h ω| ≤ Kr * menv γ' ω)
    (hgrid : ∀ (n : ℕ) (k : Fin d → ℤ), h n • zE k ∈ D ↔ ∃ j, m n j = k)
    (hγ : 0 ≤ γ') (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, ∀ᶠ n in atTop,
    |((specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (foldE (h n) f)))⁻¹ *
        specCov volume (fun j => h n • zE (m n j))
          ((Ch (h n) : Set E).indicator fun ω => r (h n) ω * foldE (h n) f ω)).trace -
      (volume (closure D)).toReal / (2 * π) ^ d * ∫ ω in (Ch (h n) : Set E), r (h n) ω| ≤
      ε * (∫ ω in (Ch (h n) : Set E), menv γ' ω) + K := by
  classical
  obtain ⟨nD, mD, -, hmD⟩ := exists_fullDesign (d := d) hD
  set T : ℝ → Finset E := fun h => if 0 < h then Finset.univ.image fun j => h • zE (mD h j) else ∅
  have hT : ∀ h, ∀ t ∈ T h, t ∈ D ∧ ∃ k : Fin d → ℤ, t = latticePt d h k := by
    intro h t ht
    by_cases hh : 0 < h
    · simp only [T, hh, ite_true, Finset.mem_image, Finset.mem_univ, true_and] at ht
      obtain ⟨j, rfl⟩ := ht
      exact ⟨(hmD h hh _).2 ⟨j, rfl⟩, mD h j, (GaussianLean.latticePt_eq_smul_zE h _).symm⟩
    · simp [T, hh] at ht
  have hTfull : ∀ h, 0 < h → ∀ k : Fin d → ℤ, latticePt d h k ∈ D → latticePt d h k ∈ T h := by
    intro h hh k hk
    rw [GaussianLean.latticePt_eq_smul_zE] at hk ⊢
    obtain ⟨j, hj⟩ := (hmD h hh k).1 hk
    simp only [T, hh, ite_true, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨j, by rw [← hj]⟩
  have hTn : ∀ n, T (h n) = Finset.univ.image fun j => h n • zE (m n j) := by
    intro n; ext t
    simp only [T, hh n, ite_true, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := (hgrid n _).1 ((hmD (h n) (hh n) _).2 ⟨j, rfl⟩)
      exact ⟨i, by rw [hi]⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := (hmD (h n) (hh n) _).1 ((hgrid n _).2 ⟨j, rfl⟩)
      exact ⟨i, by rw [hi]⟩
  set r' : ℝ → E → ℝ := fun h => if 0 < h ∧ h ≤ 1 then r h else 0 with hr'def
  have hr'm : ∀ h, Measurable (r' h) := fun h => by
    simp only [hr'def]; split_ifs
    · exact hrm h
    · exact measurable_const
  have hr'b : ∀ h, ∀ ω ∈ (Ch h : Set E), |r' h ω| ≤ Kr * menv γ' ω := fun h ω hω => by
    simp only [hr'def]; split_ifs with hh
    · exact hr h hh.1 hh.2 ω hω
    · simp only [Pi.zero_apply, abs_zero]; exact mul_nonneg hKr (by unfold menv; positivity)
  obtain ⟨K, h₀, hh₀, hb⟩ := P3_prop_nuisbias_b_fold hD hD0 hfr hc hlo hhi hs hA hfm hf hf' _ hT hTfull hγ hKr r'
    hr'm hr'b ε hε
  refine ⟨K, ?_⟩
  filter_upwards [hh0.eventually (Iic_mem_nhds hh₀)] with n hn
  have hb' := hb (h n) (hh n) hn
  have e1 : r' (h n) = r (h n) := by simp only [hr'def, hh n, hh1 n, and_self, ite_true]
  have hint := integrableOn_foldE_of_bounds (d := d) hc hlo hhi hs hfm (hh n) (hh1 n)
  have hm1 : ∀ ω : E, menv γ' ω ≤ 1 := fun ω => menv_le_one hγ ω
  have hgF := integrableOn_mul_of_bound hint (hrm (h n)) (M := Kr) fun ω hω =>
    (hr _ (hh n) (hh1 n) ω hω).trans (mul_le_of_le_one_right hKr (hm1 ω))
  rw [trace_specCov_eq_integral_gridChrist (F := fun h => foldE h f) (hh n)
    (fun ω => foldSum_pos hc hlo hhi hs (hh n) _) (fun ω => foldE_neg_of_even hev ω) hint hgF (hm n), ← hTn]
  rw [e1] at hb'
  have e2 : finrank ℝ E = d := by simp
  rw [e2] at hb'
  exact hb'

theorem nuisbias_seq_c_56a {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    {f : (Fin d → ℝ) → ℝ}
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A c C s : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s)
    (hA : 0 ≤ A) (hfm : Measurable f) (hf : ∀ η, HasFDerivAt f (f' η) η)
    (hf' : ∀ η, ‖f' η‖ ≤ A * wEnv 1 η * f η) (hev : ∀ η, f (-η) = f η)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    {N : ℕ → ℕ} {m : ∀ n, Fin (N n) → (Fin d → ℤ)} (hm : ∀ n, Function.Injective (m n))
    {γ' Kr : ℝ} (hKr : 0 ≤ Kr) {r : ℝ → E → ℝ} (hrm : ∀ h, Measurable (r h))
    (hr : ∀ h, 0 < h → h ≤ 1 → ∀ ω ∈ (Ch h : Set E), |r h ω| ≤ Kr * menv γ' ω)
    (hgrid : ∀ (n : ℕ) (k : Fin d → ℤ), h n • zE k ∈ D ↔ ∃ j, m n j = k)
    (hγ' : (d : ℝ) < 2 * γ') {sj : ℕ → E → ℝ} (hsjm : ∀ n, Measurable (sj n)) {B : ℝ}
    (hsjB : ∀ n, ∀ ω ∈ (Ch (h n) : Set E), |sj n ω| ≤ B) {Δ : ℕ → ℝ} (hΔ : Tendsto Δ atTop (𝓝 0)) {CΔ : ℝ}
    (hΔs : ∀ n, Δ n ^ 2 * ∫ ω in (Ch (h n) : Set E), sj n ω ^ 2 ≤ CΔ) :
    Tendsto (fun n => Δ n *
      ((specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (foldE (h n) f)))⁻¹ *
        specCov volume (fun j => h n • zE (m n j))
          ((Ch (h n) : Set E).indicator fun ω => sj n ω * foldE (h n) f ω) *
        (specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (foldE (h n) f)))⁻¹ *
        specCov volume (fun j => h n • zE (m n j))
          ((Ch (h n) : Set E).indicator fun ω => r (h n) ω * foldE (h n) f ω)).trace) atTop (𝓝 0) := by
  let _ : DecidableEq E := Classical.decEq E
  have hγ : 0 ≤ γ' := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  obtain ⟨hCF, hpos, hmeas, hratio, hg⟩ := MLEJets.Bridge.p3PcFactsHyp_foldE hc hlo hhi hs hA hfm hf hf'
  obtain ⟨⟨C₀, hC₀, hb⟩, -⟩ := christoffel_grid_periodic hD hD0 _ hCF hpos hmeas
    (fun h _ q ω => foldE_add_dual h f q ω) hratio hg
  set B' := max B 0
  set CΔ' := max CΔ 0
  rw [Metric.tendsto_atTop']
  intro ε₀ hε₀
  set ε := ε₀ / 3 with hεd
  have hε : 0 < ε := by positivity
  set τ := ε ^ 2 / ((C₀ * CΔ') * (C₀ * Kr ^ 2) + 1) with hτ
  have hτ0 : 0 < τ := by positivity
  have hIm : Integrable (menv (d := d) (2 * γ')) := integrable_one_add_norm (by simpa using hγ')
  obtain ⟨ρ, hρ⟩ := exists_tail_le hIm hτ0
  set Vρ := volume.real (Metric.closedBall (0 : E) ρ)
  set Lc := B' * Kr * C₀ * Vρ
  have hLc : 0 ≤ Lc := by positivity
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop'.1 hΔ) (ε / (Lc + 1)) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  have hΔh : |Δ n| < ε / (Lc + 1) := by
    have := hn₀ n hn
    rwa [Real.dist_eq, sub_zero] at this
  have hT : ∀ t ∈ (Finset.univ.image fun j => h n • zE (m n j)), t ∈ D ∧ ∃ k : Fin d → ℤ, t = latticePt d (h n) k := by
    intro t ht
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ht
    obtain ⟨j, rfl⟩ := ht
    exact ⟨(hgrid n _).2 ⟨j, rfl⟩, m n j, (GaussianLean.latticePt_eq_smul_zE _ _).symm⟩
  have hPb : ∀ ω ∈ (Ch (h n) : Set E), (Christoffel.gridChrist (fun h => foldE h f) (h n)
      (Finset.univ.image fun j => h n • zE (m n j)) (-ω)).toReal ≤ C₀ := fun ω _ =>
    ENNReal.toReal_le_of_le_ofReal hC₀ (gridChrist_le (hpos _ (hh n) _).le fun a N hN hN' =>
      hb _ (hh n) (hh1 n) _ hT a N hN hN' _)
  have key := nuis_c_fixed (F := fun h => foldE h f) (hh n) (hm n) (hpos _ (hh n)) (fun ω => foldE_neg_of_even hev ω)
    (integrableOn_foldE_of_bounds hc hlo hhi hs hfm (hh n) (hh1 n)) (hmeas (h n)) (fun ω => ENNReal.toReal_nonneg) hPb
    (hsjm n) (hrm (h n)) (le_max_right B 0) hKr hγ hγ' (fun ω hω => (hsjB n ω hω).trans (le_max_left _ _))
    (hr _ (hh n) (hh1 n)) ρ
  simp only at key
  set X := Real.sqrt (C₀ * ∫ ω in (Ch (h n) : Set E), sj n ω ^ 2)
  set Y := Real.sqrt (C₀ * Kr ^ 2 * ∫ ω, {ω : E | ρ < ‖ω‖}.indicator (menv (2 * γ')) ω)
  have hX : |Δ n| * X ≤ Real.sqrt (C₀ * CΔ') := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have := hΔs n
    calc Δ n ^ 2 * (C₀ * ∫ ω in (Ch (h n) : Set E), sj n ω ^ 2) =
          C₀ * (Δ n ^ 2 * ∫ ω in (Ch (h n) : Set E), sj n ω ^ 2) := by ring
      _ ≤ C₀ * CΔ' := mul_le_mul_of_nonneg_left (this.trans (le_max_left _ _)) hC₀
  have hY : Y ≤ Real.sqrt (C₀ * Kr ^ 2 * τ) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hρ (by positivity))
  have hXY : |Δ n| * (X * Y) ≤ ε := by
    calc |Δ n| * (X * Y) = (|Δ n| * X) * Y := by ring
      _ ≤ Real.sqrt (C₀ * CΔ') * Real.sqrt (C₀ * Kr ^ 2 * τ) :=
          mul_le_mul hX hY (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((C₀ * CΔ') * (C₀ * Kr ^ 2 * τ)) := (Real.sqrt_mul (by positivity) _).symm
      _ ≤ Real.sqrt (ε ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          have hden : 0 < (C₀ * CΔ') * (C₀ * Kr ^ 2) + 1 := by positivity
          have e : (C₀ * CΔ') * (C₀ * Kr ^ 2 * τ) = ε ^ 2 * ((C₀ * CΔ') * (C₀ * Kr ^ 2)) /
              ((C₀ * CΔ') * (C₀ * Kr ^ 2) + 1) := by rw [hτ]; field_simp
          rw [e, div_le_iff₀ hden]
          nlinarith [sq_nonneg ε]
      _ = ε := Real.sqrt_sq hε.le
  have hL : |Δ n| * Lc ≤ ε := by
    calc |Δ n| * Lc ≤ ε / (Lc + 1) * Lc := mul_le_mul_of_nonneg_right hΔh.le hLc
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  rw [Real.dist_eq, sub_zero, abs_mul]
  calc |Δ n| * |_| ≤ |Δ n| * (Lc + X * Y) := mul_le_mul_of_nonneg_left key (abs_nonneg _)
    _ = |Δ n| * Lc + |Δ n| * (X * Y) := by ring
    _ < ε₀ := by linarith

end MLEJets.NuisBiasFull

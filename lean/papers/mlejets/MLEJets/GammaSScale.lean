import MLEJets.GammaSIndep

/-!
# `thm:gammaS`(b): the concrete Whittle information and the change of variables `ω = w/h`

Paper: `supp/part3.tex`, Section `sec:unknown` (score symbols `s_τ ≡ 1`, `s_a = (∂_af)_h/f_h`,
`s_β = (∂_βf)_h/f_h + 2log(1/h)`, `J_h = |D|/(2(2π)^d)∫_{C_h}ss^⊤dω`) and the proof of Theorem `thm:gammaS`(b)
(*Limits*: with `ω = w/h`, `s_β(w/h) = ∑_q p_q{-log(a₀h² + |w+2πq|²)}`, `h^{-2}s_a(w/h) = -β₀∑_q p_q(a₀h²+|w+2πq|²)^{-1}`).

Matérn model `f(ω) = (a₀ + |ω|²)^{-β₀}` (the multiplicative constant `e^τ` cancels in every score symbol), grid
spacing `h > 0`, `C_h = [-π/h, π/h]^d` (closed; it differs from the paper's half-open cell by a null set), aliases
`ω + 2πq/h`, `q ∈ ℤ^d`.

* `rhoH`, `sSymb`, `cellH`, `Jh`: the concrete objects;
* `sSymb_inv_smul`: `s(w/h) = (1, h²g_a(w), g_β(w))` for `w ∈ [-π,π]^d∖{0}`;
* `Jh_scale`: **`J_{h,ab} = k_ak_b∫_{[-π,π]^d}g_ag_b`** with `k_τ = k_β = (c_Dh^{-d})^{1/2}`, `k_a = h²k_τ`
  (the input `scale` of `GammaSInputs`);
* `gammaSInputs_concrete`: all of `GammaSInputs` for the concrete `J_h` (with `gLim_indep`);
* `gammaS_b_d5_concrete`: **`thm:gammaS`(b) for `d ≥ 5`, no named input left**;
* `gammaS_b_d4_concrete`: `d = 4`, left with `GammaSDecouple` and `∫_{C_h}s_a² ∼ 2π²β₀²log(1/h)`.
-/

namespace MLEJets.Partials19b

open Real Filter Topology MeasureTheory Matrix Metric Pointwise
open GaussianLean GaussianLean.Skeleton

variable {d : ℕ}

/-- `|ω + 2πq/h|²`. -/
noncomputable def rhoH (h : ℝ) (ω : Fin d → ℝ) (q : Fin d → ℤ) : ℝ := ∑ i, (ω i + 2 * π * q i / h) ^ 2

/-- The folded score symbols of the Matérn model `f(ω) = (a₀+|ω|²)^{-β₀}` on `C_h`, coordinates `τᶜ, a, β`:
`s_τ = 1`, `s_a = (∂_af)_h/f_h` (`∂_af = -β₀(a₀+|ω|²)^{-β₀-1}`), `s_β = (∂_βf)_h/f_h + 2log(1/h)`
(`∂_βf = -log(a₀+|ω|²)(a₀+|ω|²)^{-β₀}`). -/
noncomputable def sSymb (a₀ β₀ h : ℝ) (ω : Fin d → ℝ) : Fin 3 → ℝ :=
  ![1, (∑' q, -β₀ * (a₀ + rhoH h ω q) ^ (-β₀ - 1)) / ∑' q, (a₀ + rhoH h ω q) ^ (-β₀),
    (∑' q, (a₀ + rhoH h ω q) ^ (-β₀) * (-Real.log (a₀ + rhoH h ω q))) / ∑' q, (a₀ + rhoH h ω q) ^ (-β₀)
      + 2 * Real.log (1 / h)]

/-- The frequency cell `C_h = [-π/h, π/h]^d`. -/
noncomputable def cellH (d : ℕ) (h : ℝ) : Set (Fin d → ℝ) := Set.Icc (fun _ => -π / h) (fun _ => π / h)

/-- **The Whittle information** `J_h = |D|/(2(2π)^d)∫_{C_h}ss^⊤dω` (`Dv = |D|`). -/
noncomputable def Jh (d : ℕ) (Dv a₀ β₀ h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => Dv / (2 * (2 * π) ^ d) * ∫ ω in cellH d h, sSymb a₀ β₀ h ω a * sSymb a₀ β₀ h ω b

lemma rhoH_inv_smul {h : ℝ} (hh : 0 < h) (w : Fin d → ℝ) (q : Fin d → ℤ) :
    rhoH h (h⁻¹ • w) q = h⁻¹ ^ 2 * rhoE w q := by
  unfold rhoH rhoE; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; field_simp

lemma inv_smul_cell {h : ℝ} (hh : 0 < h) : h⁻¹ • cell d = cellH d h := by
  ext ω
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hh.ne'), inv_inv]
  simp only [cell, cellH, Set.mem_Icc, Pi.le_def, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [div_le_iff₀ hh]; linarith [h1 i, mul_comm h (ω i)]
    · rw [le_div_iff₀ hh]; linarith [h2 i, mul_comm h (ω i)]
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := (div_le_iff₀ hh).1 (h1 i); linarith [mul_comm h (ω i)]
    · have := (le_div_iff₀ hh).1 (h2 i); linarith [mul_comm h (ω i)]

/-- The scale factors `(1, h², 1)`. -/
noncomputable def scl (h : ℝ) : Fin 3 → ℝ := ![1, h ^ 2, 1]

lemma scl_pos {h : ℝ} (hh : 0 < h) (i : Fin 3) : 0 < scl h i := by
  fin_cases i <;> simp [scl]; positivity

/-- **Change of variables in the symbols**: `s(w/h) = (1, h²g_a(w), g_β(w))` on `[-π,π]^d∖{0}`. -/
lemma sSymb_inv_smul {a₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀) {h : ℝ} (hh : 0 < h) {w : Fin d → ℝ}
    (hw : ‖w‖ ≤ π) (hw0 : w ≠ 0) (i : Fin 3) :
    sSymb a₀ β₀ h (h⁻¹ • w) i = scl h i * gSymb a₀ β₀ h w i := by
  obtain ⟨hx, su, -, sl, hpos⟩ := gSymb_summable hβ ha h hw hw0
  set c := h⁻¹ ^ 2 with hc
  have hc0 : 0 < c := by positivity
  set K := c ^ (-β₀)
  have hK : 0 < K := rpow_pos_of_pos hc0 _
  have hx' : ∀ q, a₀ + rhoH h (h⁻¹ • w) q = c * (a₀ * h ^ 2 + rhoE w q) := fun q => by
    rw [rhoH_inv_smul hh]; simp only [c]; field_simp
  have hu : ∀ q, (a₀ + rhoH h (h⁻¹ • w) q) ^ (-β₀) = K * (a₀ * h ^ 2 + rhoE w q) ^ (-β₀) := fun q => by
    rw [hx', mul_rpow hc0.le (hx q).le]
  have hD : ∑' q, (a₀ + rhoH h (h⁻¹ • w) q) ^ (-β₀) = K * ∑' q, (a₀ * h ^ 2 + rhoE w q) ^ (-β₀) := by
    rw [← tsum_mul_left]; exact tsum_congr hu
  fin_cases i
  · simp [sSymb, gSymb, scl]
  · have hN : ∑' q, -β₀ * (a₀ + rhoH h (h⁻¹ • w) q) ^ (-β₀ - 1) =
        (K * h ^ 2 * -β₀) * ∑' q, (a₀ * h ^ 2 + rhoE w q) ^ (-β₀) * (a₀ * h ^ 2 + rhoE w q)⁻¹ := by
      rw [← tsum_mul_left]; refine tsum_congr fun q => ?_
      have hxq := hx q
      rw [rpow_sub_one (by rw [hx']; positivity), hu, hx']
      simp only [c]; field_simp
    simp only [sSymb, gSymb, scl, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hN, hD]; field_simp
  · have hN : ∑' q, (a₀ + rhoH h (h⁻¹ • w) q) ^ (-β₀) * (-Real.log (a₀ + rhoH h (h⁻¹ • w) q)) =
        K * ∑' q, (a₀ * h ^ 2 + rhoE w q) ^ (-β₀) * (-Real.log (a₀ * h ^ 2 + rhoE w q)) +
          (K * -Real.log c) * ∑' q, (a₀ * h ^ 2 + rhoE w q) ^ (-β₀) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add (sl.mul_left K) (su.mul_left _)]
      refine tsum_congr fun q => ?_
      rw [hu, hx', Real.log_mul hc0.ne' (hx q).ne']; ring
    have hlc : Real.log c = 2 * Real.log (1 / h) := by
      simp only [c, one_div, Real.log_pow]; push_cast; ring
    simp only [sSymb, gSymb, scl, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [hN, hD, hlc]; field_simp; ring

/-- `∫_{C_h}F = h^{-d}∫_{[-π,π]^d}F(w/h)dw`. -/
lemma integral_cellH {h : ℝ} (hh : 0 < h) (F : (Fin d → ℝ) → ℝ) :
    ∫ ω in cellH d h, F ω = (h ^ d)⁻¹ * ∫ w, F (h⁻¹ • w) ∂μc d := by
  have := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Fin d → ℝ)) F (cell d) (inv_pos.2 hh)
  rw [Module.finrank_fin_fun, inv_smul_cell hh, smul_eq_mul, inv_pow, inv_inv] at this
  rw [this, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- `J_{h,ab} = c_Dh^{-d}(1,h²,1)_a(1,h²,1)_b∫_{[-π,π]^d}g_ag_b`. -/
lemma Jh_eq (hd : 0 < d) {Dv a₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀) {h : ℝ} (hh : 0 < h)
    (a b : Fin 3) :
    Jh d Dv a₀ β₀ h a b = Dv / (2 * (2 * π) ^ d) * (h ^ d)⁻¹ * (scl h a * scl h b) *
      ∫ w, gSymb a₀ β₀ h w a * gSymb a₀ β₀ h w b ∂μc d := by
  simp only [Jh, Matrix.of_apply]
  rw [integral_cellH hh]
  have hae : (fun w => sSymb a₀ β₀ h (h⁻¹ • w) a * sSymb a₀ β₀ h (h⁻¹ • w) b) =ᵐ[μc d]
      fun w => (scl h a * scl h b) * (gSymb a₀ β₀ h w a * gSymb a₀ β₀ h w b) := by
    filter_upwards [ae_cell_ne_zero hd] with w hw'
    obtain ⟨-, hw, hw0⟩ := hw'
    rw [sSymb_inv_smul hβ ha hh hw hw0, sSymb_inv_smul hβ ha hh hw hw0]; ring
  rw [integral_congr_ae hae, integral_const_mul]; ring

/-- **Change of variables `ω = w/h` in `J_h`** (`GammaSInputs.scale`): `J_{h,ab} = k_ak_b∫_{[-π,π]^d}g_ag_b` with
`k_a = (c_Dh^{-d})^{1/2}·(1, h², 1)_a`, `c_D = |D|/(2(2π)^d)`. -/
theorem Jh_scale (hd : 0 < d) {Dv a₀ β₀ : ℝ} (hDv : 0 < Dv) (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀)
    {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) :
    ∃ k : ℕ → Fin 3 → ℝ, (∀ n a, 0 < k n a) ∧
      ∀ n a b, Jh d Dv a₀ β₀ (hs n) a b =
        k n a * k n b * ∫ w, gSymb a₀ β₀ (hs n) w a * gSymb a₀ β₀ (hs n) w b ∂μc d := by
  set cD := Dv / (2 * (2 * π) ^ d)
  have hcD : 0 < cD := by have := pi_pos; positivity
  refine ⟨fun n a => √(cD * (hs n ^ d)⁻¹) * scl (hs n) a, fun n a => ?_, fun n a b => ?_⟩
  · have := hpos n
    exact mul_pos (Real.sqrt_pos.2 (by positivity)) (scl_pos this a)
  · have hh := hpos n
    simp only [Jh, Matrix.of_apply]
    rw [integral_cellH hh]
    have hae : (fun w => sSymb a₀ β₀ (hs n) ((hs n)⁻¹ • w) a * sSymb a₀ β₀ (hs n) ((hs n)⁻¹ • w) b) =ᵐ[μc d]
        fun w => (scl (hs n) a * scl (hs n) b) * (gSymb a₀ β₀ (hs n) w a * gSymb a₀ β₀ (hs n) w b) := by
      filter_upwards [ae_cell_ne_zero hd] with w hw'
      obtain ⟨-, hw, hw0⟩ := hw'
      rw [sSymb_inv_smul hβ ha hh hw hw0, sSymb_inv_smul hβ ha hh hw hw0]; ring
    rw [integral_congr_ae hae, integral_const_mul]
    have hs2 : √(cD * (hs n ^ d)⁻¹) * √(cD * (hs n ^ d)⁻¹) = cD * (hs n ^ d)⁻¹ :=
      Real.mul_self_sqrt (by positivity)
    calc cD * ((hs n ^ d)⁻¹ * (scl (hs n) a * scl (hs n) b *
          ∫ w, gSymb a₀ β₀ (hs n) w a * gSymb a₀ β₀ (hs n) w b ∂μc d))
        = (√(cD * (hs n ^ d)⁻¹) * √(cD * (hs n ^ d)⁻¹)) * (scl (hs n) a * scl (hs n) b) *
          ∫ w, gSymb a₀ β₀ (hs n) w a * gSymb a₀ β₀ (hs n) w b ∂μc d := by rw [hs2]; ring
      _ = _ := by ring

/-- **All of `GammaSInputs` for the concrete Whittle information** (`d ≥ 5` and `S = univ`, or `d ≥ 2` and
`S ⊆ {τᶜ, β}`). -/
theorem gammaSInputs_concrete {Dv a₀ β₀ : ℝ} (hDv : 0 < Dv) (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀)
    {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hh : Tendsto hs atTop (𝓝[>] 0)) {S : Set (Fin 3)}
    (hS : 5 ≤ d ∨ (2 ≤ d ∧ S ⊆ {0, 2})) :
    GammaSInputs d a₀ β₀ hs (fun n => Jh d Dv a₀ β₀ (hs n)) S := by
  have hd : 0 < d := by rcases hS with h | h <;> omega
  exact gammaSInputs_of_scale_indep hβ ha hh hS (Jh_scale hd hDv hβ ha hpos)
    fun c _ h => gLim_indep hd hβ c h

/-- **`thm:gammaS`(b), `d ≥ 5`** (Matérn, `ν` unknown), for the concrete Whittle information `J_h`:
`Δ_hJ_hΔ_h` tends to the normalized Gram matrix of `(1, -β₀σ, Λ₀)` in `L²([-π,π]^d)`, which is positive definite.
No named input. -/
theorem gammaS_b_d5_concrete {Dv a₀ β₀ : ℝ} (hd : 5 ≤ d) (hDv : 0 < Dv) (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀)
    {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hh : Tendsto hs atTop (𝓝[>] 0)) :
    (∀ a b, Tendsto (fun n => normd (Jh d Dv a₀ β₀ (hs n)) a b) atTop (𝓝 (gramLim d β₀ a b))) ∧
    (gramLim d β₀).PosDef :=
  gammaS_b_d5 (by omega) hβ ha hh (gammaSInputs_concrete hDv hβ ha hpos hh (Or.inl hd))

/-- **`thm:gammaS`(b), `d = 4`**, for the concrete Whittle information: the remaining inputs are the bounds of
part (a) for `a` (`GammaSDecouple`) and `∫_{C_h}s_a² ∼ 2π²β₀²log(1/h)` (`ex:matern`). -/
theorem gammaS_b_d4_concrete {Dv a₀ β₀ : ℝ} (hDv : 0 < Dv) (hβ : (4 : ℝ) < 2 * β₀) (ha : 0 ≤ a₀)
    {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hh : Tendsto hs atTop (𝓝[>] 0))
    (Hdec : GammaSDecouple 4 hs fun n => Jh 4 Dv a₀ β₀ (hs n))
    (hIa : Tendsto (fun n => (∫ ω in cellH 4 (hs n), sSymb a₀ β₀ (hs n) ω 1 ^ 2) /
      (2 * π ^ 2 * β₀ ^ 2 * Real.log (1 / hs n))) atTop (𝓝 1)) :
    (∀ a b, Tendsto (fun n => normd (Jh 4 Dv a₀ β₀ (hs n)) a b) atTop (𝓝 (gamma4 (rho0 4 β₀) a b))) ∧
    (gamma4 (rho0 4 β₀)).PosDef ∧ |rho0 4 β₀| < 1 ∧
    Tendsto (fun n => Jh 4 Dv a₀ β₀ (hs n) 1 1 / (Dv * β₀ ^ 2 * Real.log (1 / hs n) / (16 * π ^ 2))) atTop
      (𝓝 1) :=
  gammaS_b_d4 hβ ha hh (gammaSInputs_concrete hDv (by exact_mod_cast hβ) ha hpos hh (Or.inr ⟨by norm_num,
    le_rfl⟩)) Hdec hDv (Ia := fun n => ∫ ω in cellH 4 (hs n), sSymb a₀ β₀ (hs n) ω 1 ^ 2)
    (fun n => by simp only [Jh, Matrix.of_apply, sq]) hIa

end MLEJets.Partials19b

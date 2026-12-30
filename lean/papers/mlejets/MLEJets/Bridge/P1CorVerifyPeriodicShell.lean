import MLEJets.Bridge.P1CorVerifyPeriodicLin

/-!
# `cor:verify`(b), periodic designs: the outer shell `C_{h,Λ} ∖ C^δ_{h,Λ}`

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, "The excluded frequencies" (l.480-486): `|C_{h,Λ}∖C^δ_{h,Λ}| ≤
Cδ|C_{h,Λ}|`, and "`m_a ≤ C(1+|ω|)^{-γ_a}` is at most `C` times its value at any point of `C_{h,Λ}` of modulus
`≥ c/h`", so `∫_{C∖C^δ}m_a² ≤ Cδ∫_C m_a²`. The shrunken cell is `C^δ_{h,Λ} = (1-δ)C_{h,Λ}`.

General (namespace `MLEJets.Periodic.PerPattern`):
* `als_dot`, `mem_cell_iff`: `ω ∈ C_{h,Λ}` iff `2c ω·q + c²|q|² ≥ 0` for all `q ∈ Λ^*`, `c = 2π/h`.
* **`smul_mem_cell`**: the cell is star-shaped, `tC ⊆ C` for `t ∈ [0,1]`; **`mem_cell_iff_smul`**: `C_{h,Λ} = h⁻¹C_{1,Λ}`.
* `shell h δ = C_{h,Λ} ∖ (1-δ)C_{h,Λ}`; **`volume_shell_le`**: `|shell| ≤ dδ|C_{h,Λ}|`.
* **`exists_cell_radius`**: `C_{h,Λ} ⊆ B(0, R/h)` with `R` independent of `h`;
  **`shell_norm_ge`**: on the shell, `|ω| ≥ (1-δ)ρ₀/h`, `ρ₀ = π/‖Bᵀ‖_F`.
* `wN_div_le`: `w_γ(a/h) ≤ (b/a)^γ w_γ(b/h)` for `0 < a ≤ b`.
* **`shell_integral_le`**: `∫_{shell}w_γ² ≤ Cδ∫_{C_{h,Λ}}w_γ²` for `δ ≤ 1/2`, `C` independent of `h`, `δ`.

Paper-specific (`P1ScoreFamily`):
* **`excluded_shell`**: `∫_{shell}Re tr{(G_h⁻¹M_h)²} ≤ Cδ Σ_av_a²∫_{C_{h,Λ}}m_a²`, `M_h = G_h[s_vf₀]`: the second
  inequality of the excluded-frequency display (with Assumption C, `≤ C'δ|u|²` for `v = Δ_hu`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Real MeasureTheory Matrix Set GaussianLean Pointwise

variable {d p : ℕ}

namespace PerPattern

variable (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma als_dot (h : ℝ) (ω : Fin d → ℝ) (k : Fin d → ℤ) :
    P.als h ω k ⬝ᵥ P.als h ω k = ω ⬝ᵥ ω + (2 * (2 * π / h) * (ω ⬝ᵥ P.dual k) +
      (2 * π / h) ^ 2 * (P.dual k ⬝ᵥ P.dual k)) := by
  simp only [als, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (P.dual k) ω]
  ring

lemma mem_cell_iff (h : ℝ) (ω : Fin d → ℝ) :
    ω ∈ P.cell h ↔ ∀ k, 0 ≤ 2 * (2 * π / h) * (ω ⬝ᵥ P.dual k) + (2 * π / h) ^ 2 * (P.dual k ⬝ᵥ P.dual k) := by
  simp only [cell, mem_ofPred_eq, als_dot]
  exact forall_congr' fun k => by constructor <;> intro H <;> linarith

/-- **The cell is star-shaped**: `tC_{h,Λ} ⊆ C_{h,Λ}` for `t ∈ [0,1]`. -/
theorem smul_mem_cell {h t : ℝ} (hh : 0 < h) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {ω : Fin d → ℝ} (hω : ω ∈ P.cell h) :
    t • ω ∈ P.cell h := by
  rw [mem_cell_iff] at hω ⊢
  intro k
  have H := hω k
  have hq := dot_self_nonneg' (P.dual k)
  have hc : 0 ≤ (2 * π / h) ^ 2 * (P.dual k ⬝ᵥ P.dual k) := by positivity
  rw [smul_dotProduct, smul_eq_mul]
  nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1)]

/-- **Scaling**: `ω ∈ C_{h,Λ} ↔ hω ∈ C_{1,Λ}`. -/
theorem mem_cell_iff_smul {h : ℝ} (hh : 0 < h) (ω : Fin d → ℝ) : ω ∈ P.cell h ↔ h • ω ∈ P.cell 1 := by
  rw [mem_cell_iff, mem_cell_iff]
  refine forall_congr' fun k => ?_
  rw [smul_dotProduct, smul_eq_mul]
  have e : 2 * (2 * π / 1) * (h * (ω ⬝ᵥ P.dual k)) + (2 * π / 1) ^ 2 * (P.dual k ⬝ᵥ P.dual k) =
      h ^ 2 * (2 * (2 * π / h) * (ω ⬝ᵥ P.dual k) + (2 * π / h) ^ 2 * (P.dual k ⬝ᵥ P.dual k)) := by
    field_simp
  rw [e]
  constructor
  · intro H; positivity
  · intro H; exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < h ^ 2)).1 H

/-- The outer shell `C_{h,Λ} ∖ C^δ_{h,Λ}`, `C^δ_{h,Λ} = (1-δ)C_{h,Λ}`. -/
def shell (h δ : ℝ) : Set (Fin d → ℝ) := P.cell h \ ((1 - δ) • P.cell h)

lemma isCompact_cell {h : ℝ} (hh : 0 < h) : IsCompact (P.cell h) :=
  Metric.isCompact_of_isClosed_isBounded (P.cell_closed h) (P.cell_bounded hh)

lemma measurableSet_smul_cell {h : ℝ} (hh : 0 < h) (t : ℝ) : MeasurableSet (t • P.cell h) := by
  rw [← Set.image_smul]
  exact ((P.isCompact_cell hh).image (continuous_const_smul t)).isClosed.measurableSet

lemma measurableSet_shell {h : ℝ} (hh : 0 < h) (δ : ℝ) : MeasurableSet (P.shell h δ) :=
  (P.cell_measurable h).diff (P.measurableSet_smul_cell hh _)

lemma shell_subset (h δ : ℝ) : P.shell h δ ⊆ P.cell h := sdiff_subset

/-- **`|C_{h,Λ} ∖ C^δ_{h,Λ}| ≤ dδ|C_{h,Λ}|`**. -/
theorem volume_shell_le {h δ : ℝ} (hh : 0 < h) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    volume.real (P.shell h δ) ≤ d * δ * volume.real (P.cell h) := by
  have hsub : (1 - δ) • P.cell h ⊆ P.cell h := by
    rintro _ ⟨ω, hω, rfl⟩
    exact P.smul_mem_cell hh (by linarith) (by linarith) hω
  have hfin := P.volume_cell_lt_top hh
  rw [shell, measureReal_sdiff hsub (P.measurableSet_smul_cell hh _) hfin.ne]
  have hv : volume.real ((1 - δ) • P.cell h) = (1 - δ) ^ d * volume.real (P.cell h) := by
    simp only [Measure.real, Measure.addHaar_smul, Module.finrank_fin_fun, ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (pow_nonneg (by linarith) _)]
  rw [hv]
  have hb := one_add_mul_le_pow (a := -δ) (by linarith) d
  have hV : 0 ≤ volume.real (P.cell h) := measureReal_nonneg
  have : 1 - d * δ ≤ (1 - δ) ^ d := by
    rw [sub_eq_add_neg 1 δ]; linarith
  nlinarith

/-- **The cell lies in a ball of radius `R/h`**, `R` independent of `h`. -/
theorem exists_cell_radius : ∃ R : ℝ, 0 < R ∧ ∀ h, 0 < h → ∀ ω ∈ P.cell h,
    ‖(WithLp.toLp 2 ω : E)‖ ≤ R / h := by
  obtain ⟨R0, hR0⟩ := (P.cell_bounded one_pos).exists_norm_le
  refine ⟨√d * |R0| + 1, by positivity, fun h hh ω hω => ?_⟩
  have h1 := hR0 _ ((P.mem_cell_iff_smul hh ω).1 hω)
  have hdot : (h • ω) ⬝ᵥ (h • ω) ≤ d * |R0| ^ 2 := by
    simp only [dotProduct]
    calc ∑ i, (h • ω) i * (h • ω) i ≤ ∑ _i : Fin d, |R0| ^ 2 := Finset.sum_le_sum fun i _ => by
          have hi := (norm_le_pi_norm (h • ω) i).trans (h1.trans (le_abs_self R0))
          rw [Real.norm_eq_abs] at hi
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = d * |R0| ^ 2 := by simp
  have hn : ‖(WithLp.toLp 2 (h • ω) : E)‖ ≤ √d * |R0| := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_toLp_sq]
    calc √((h • ω) ⬝ᵥ (h • ω)) ≤ √(d * |R0| ^ 2) := Real.sqrt_le_sqrt hdot
      _ = √d * |R0| := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (abs_nonneg _)]
  have e : ‖(WithLp.toLp 2 (h • ω) : E)‖ = h * ‖(WithLp.toLp 2 ω : E)‖ := by
    rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hh.le]
  rw [e] at hn
  rw [le_div_iff₀ hh, mul_comm]
  linarith

/-- **On the shell, `|ω| ≥ (1-δ)ρ₀/h`**, `ρ₀ = π/‖Bᵀ‖_F`. -/
theorem shell_norm_ge {h δ : ℝ} (hh : 0 < h) (hδ1 : δ < 1) {ω : Fin d → ℝ} (hω : ω ∈ P.shell h δ) :
    (1 - δ) * (π / √(frob P.Bᵀ)) / h ≤ ‖(WithLp.toLp 2 ω : E)‖ := by
  have ht : 0 < 1 - δ := by linarith
  have hnot : (1 - δ)⁻¹ • ω ∉ P.cell h := by
    intro H
    exact hω.2 ⟨_, H, by simp only; rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]⟩
  have hgt : (π / h) ^ 2 / frob P.Bᵀ < ((1 - δ)⁻¹ • ω) ⬝ᵥ ((1 - δ)⁻¹ • ω) := by
    by_contra H; push Not at H
    exact hnot (P.ball_subset_cell hh H)
  rw [← norm_toLp_sq, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)] at hgt
  have hF := frob_pos P.Bᵀ
  have hlhs : (1 - δ) * (π / √(frob P.Bᵀ)) / h = (1 - δ) * √((π / h) ^ 2 / frob P.Bᵀ) := by
    rw [Real.sqrt_div' _ hF.le, Real.sqrt_sq (by positivity)]; ring
  rw [hlhs]
  have h2 : √((π / h) ^ 2 / frob P.Bᵀ) ≤ (1 - δ)⁻¹ * ‖(WithLp.toLp 2 ω : E)‖ := by
    rw [Real.sqrt_le_left (by positivity)]; exact hgt.le
  rw [mul_comm]
  calc √((π / h) ^ 2 / frob P.Bᵀ) * (1 - δ) ≤ (1 - δ)⁻¹ * ‖(WithLp.toLp 2 ω : E)‖ * (1 - δ) :=
        mul_le_mul_of_nonneg_right h2 ht.le
    _ = _ := by field_simp

end PerPattern

/-- `w_γ(a/h) ≤ (b/a)^γ w_γ(b/h)` for `0 < a ≤ b`, `h > 0`, `γ ≥ 0`. -/
lemma wN_div_le {γ a b h : ℝ} (hγ : 0 ≤ γ) (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) :
    MLEJets.Bridge.wN γ (a / h) ≤ (b / a) ^ γ * MLEJets.Bridge.wN γ (b / h) := by
  unfold MLEJets.Bridge.wN
  have hb : 0 < b := ha.trans_le hab
  rw [abs_of_pos (div_pos ha hh), abs_of_pos (div_pos hb hh)]
  have hx : 0 < 1 + a / h := by positivity
  have hy : 0 < 1 + b / h := by positivity
  have hle : 1 + b / h ≤ b / a * (1 + a / h) := by
    have : b / a * (1 + a / h) = b / a + b / h := by field_simp
    rw [this]
    have : 1 ≤ b / a := (one_le_div ha).2 hab
    linarith
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hy _),
    inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hx _), ← Real.mul_rpow (by positivity) hx.le]
  exact Real.rpow_le_rpow hy.le hle hγ

namespace PerPattern

variable (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`∫_{C∖C^δ}w_γ² ≤ Cδ∫_C w_γ²`** for `δ ∈ [0, 1/2]`, with `C` independent of `h` and `δ` (paper l.484-486). -/
theorem shell_integral_le {γ : ℝ} (hγ : 0 ≤ γ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ h δ : ℝ, 0 < h → 0 ≤ δ → δ ≤ 1 / 2 →
    ∫ ω in P.shell h δ, MLEJets.Bridge.wN γ ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      C * δ * ∫ ω in P.cell h, MLEJets.Bridge.wN γ ‖(WithLp.toLp 2 ω : E)‖ ^ 2 := by
  obtain ⟨R, hR, hcell⟩ := P.exists_cell_radius
  set ρ₀ := π / √(frob P.Bᵀ)
  have hρ : 0 < ρ₀ := by have := frob_pos P.Bᵀ; positivity
  set a := ρ₀ / 2
  set b := R + ρ₀
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by simp only [a, b]; linarith
  set K := (b / a) ^ γ
  have hK : 0 ≤ K := by positivity
  refine ⟨d * K ^ 2, by positivity, fun h δ hh hδ0 hδ2 => ?_⟩
  set w : (Fin d → ℝ) → ℝ := fun ω => MLEJets.Bridge.wN γ ‖(WithLp.toLp 2 ω : E)‖ ^ 2
  have hwi : IntegrableOn w (P.cell h) := by
    simpa [w] using MLEJets.Bridge.P1ScoreFamily.integrableOn_cell_wN_sq P hh 1 γ
  have hwN_nonneg : ∀ t, 0 ≤ MLEJets.Bridge.wN γ t := fun t => by
    unfold MLEJets.Bridge.wN; positivity
  -- upper bound on the shell
  have hup : ∀ ω ∈ P.shell h δ, w ω ≤ MLEJets.Bridge.wN γ (a / h) ^ 2 := by
    intro ω hω
    have hn := P.shell_norm_ge hh (by linarith) hω
    have h1 : a / h ≤ ‖(WithLp.toLp 2 ω : E)‖ := by
      refine le_trans ?_ hn
      rw [div_le_div_iff_of_pos_right hh]
      simp only [a]; nlinarith
    exact pow_le_pow_left₀ (hwN_nonneg _) (MLEJets.Bridge.P1ScoreFamily.wN_anti hγ (by positivity) h1) 2
  -- lower bound on the cell
  have hlo : ∀ ω ∈ P.cell h, MLEJets.Bridge.wN γ (b / h) ^ 2 ≤ w ω := by
    intro ω hω
    have h1 : ‖(WithLp.toLp 2 ω : E)‖ ≤ b / h :=
      (hcell h hh ω hω).trans (div_le_div_of_nonneg_right (by simp only [b]; linarith) hh.le)
    exact pow_le_pow_left₀ (hwN_nonneg _) (MLEJets.Bridge.P1ScoreFamily.wN_anti hγ (norm_nonneg _) h1) 2
  have hS := P.measurableSet_shell hh δ
  have hfin := P.volume_cell_lt_top hh
  have hfinS : volume (P.shell h δ) < ⊤ := (measure_mono (P.shell_subset h δ)).trans_lt hfin
  have i1 : ∫ ω in P.shell h δ, w ω ≤ volume.real (P.shell h δ) * MLEJets.Bridge.wN γ (a / h) ^ 2 := by
    have := setIntegral_mono_on (hwi.mono_set (P.shell_subset h δ))
      (integrableOn_const (C := MLEJets.Bridge.wN γ (a / h) ^ 2) hfinS.ne) hS hup
    rwa [setIntegral_const, smul_eq_mul] at this
  have i2 : volume.real (P.cell h) * MLEJets.Bridge.wN γ (b / h) ^ 2 ≤ ∫ ω in P.cell h, w ω := by
    have := setIntegral_mono_on (integrableOn_const (C := MLEJets.Bridge.wN γ (b / h) ^ 2) hfin.ne) hwi
      (P.cell_measurable h) hlo
    rwa [setIntegral_const, smul_eq_mul] at this
  have hvol := P.volume_shell_le hh hδ0 (by linarith)
  have hwab : MLEJets.Bridge.wN γ (a / h) ^ 2 ≤ K ^ 2 * MLEJets.Bridge.wN γ (b / h) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hwN_nonneg _) (wN_div_le hγ ha hab hh) 2
  have hS0 : 0 ≤ volume.real (P.shell h δ) := measureReal_nonneg
  have hC0 : 0 ≤ volume.real (P.cell h) := measureReal_nonneg
  have hwa : 0 ≤ MLEJets.Bridge.wN γ (a / h) ^ 2 := sq_nonneg _
  have hwb : 0 ≤ MLEJets.Bridge.wN γ (b / h) ^ 2 := sq_nonneg _
  calc ∫ ω in P.shell h δ, w ω ≤ volume.real (P.shell h δ) * MLEJets.Bridge.wN γ (a / h) ^ 2 := i1
    _ ≤ (d * δ * volume.real (P.cell h)) * (K ^ 2 * MLEJets.Bridge.wN γ (b / h) ^ 2) :=
        mul_le_mul hvol hwab hwa (by positivity)
    _ = d * K ^ 2 * δ * (volume.real (P.cell h) * MLEJets.Bridge.wN γ (b / h) ^ 2) := by ring
    _ ≤ d * K ^ 2 * δ * ∫ ω in P.cell h, w ω := mul_le_mul_of_nonneg_left i2 (by positivity)

end PerPattern

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Matrix Set GaussianLean MLEJets.Periodic Pointwise

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `(C_ℓm̄_v)² ≤ qC_ℓ²Σ_av_a²m_a²` (Cauchy–Schwarz). -/
lemma mbar_sq_le (v : Fin q → ℝ) (ω : Fin d → ℝ) :
    (P.Cℓ * P.mbar v ω) ^ 2 ≤ q * P.Cℓ ^ 2 * ∑ a, v a ^ 2 * wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |v a| * wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖)
  simp only [Finset.card_univ, Fintype.card_fin, mul_pow, sq_abs] at this
  rw [mul_pow, mbar]
  calc P.Cℓ ^ 2 * (∑ a, |v a| * wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖) ^ 2 ≤
      P.Cℓ ^ 2 * (q * ∑ a, v a ^ 2 * wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left this (sq_nonneg _)
    _ = _ := by ring

/-- **The excluded outer shell** (`supp/part1.tex` l.480-486, `C∖C^δ` part):
`∫_{C∖C^δ}Re tr{(G_h⁻¹M_h)²} ≤ Cδ Σ_av_a²∫_{C_{h,Λ}}m_a²`, `M_h = G_h[s_vf₀]`, for `δ ∈ [0,1/2]`, with `C` independent of
`h`, `δ`, `v`. With Assumption C for `Ĩ^per` (`∫_C m_a² ≤ C Ĩ^per_{h,aa}`) and `v = Δ_hu` this is `≤ C'δ|u|²`. -/
theorem excluded_shell (Pat : PerPattern d p) (hD : Pat.Distinct) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ h δ : ℝ, 0 < h → 0 ≤ δ → δ ≤ 1 / 2 → ∀ v : Fin q → ℝ,
    ∫ ω in Pat.shell h δ, Pat.trI h P.f0R (P.gv v) (P.gv v) ω ≤
      C * δ * ∑ a, v a ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 := by
  choose Ca hCa hsh using fun a : Fin q => Pat.shell_integral_le (P.γ_nonneg a)
  set C0 := ∑ a, Ca a
  have hC0 : 0 ≤ C0 := Finset.sum_nonneg fun a _ => hCa a
  refine ⟨p * (q * P.Cℓ ^ 2) * C0, by positivity, fun h δ hh hδ0 hδ2 v => ?_⟩
  have hS := Pat.measurableSet_shell hh δ
  have hsub := Pat.shell_subset h δ
  have h1 := P.excluded_freq Pat hD hh v hsub hS
  have hwi : ∀ a, IntegrableOn (fun ω : Fin d → ℝ => wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) (Pat.cell h) :=
    fun a => by simpa using integrableOn_cell_wN_sq Pat hh 1 (P.γ a)
  have h2 : ∫ ω in Pat.shell h δ, (P.Cℓ * P.mbar v ω) ^ 2 ≤
      q * P.Cℓ ^ 2 * ∑ a, v a ^ 2 * ∫ ω in Pat.shell h δ, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 := by
    have hint : IntegrableOn (fun ω => q * P.Cℓ ^ 2 * ∑ a, v a ^ 2 * wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2)
        (Pat.shell h δ) :=
      ((integrable_finsetSum _ fun a _ => ((hwi a).mono_set hsub).const_mul (v a ^ 2))).const_mul _
    have hint0 : IntegrableOn (fun ω => (P.Cℓ * P.mbar v ω) ^ 2) (Pat.shell h δ) :=
      ((continuous_const.mul (P.continuous_mbar v)).pow 2).continuousOn.integrableOn_compact
        (Pat.isCompact_cell hh) |>.mono_set hsub
    refine (setIntegral_mono_on hint0 hint hS fun ω _ => P.mbar_sq_le v ω).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_finsetSum _ fun a _ => ((hwi a).mono_set hsub).const_mul (v a ^ 2)]
    simp only [integral_const_mul]
  have h3 : ∀ a, v a ^ 2 * ∫ ω in Pat.shell h δ, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      C0 * δ * (v a ^ 2 * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) := by
    intro a
    have hI0 : 0 ≤ ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 :=
      setIntegral_nonneg (Pat.cell_measurable h) fun ω _ => sq_nonneg _
    have hCaC : Ca a ≤ C0 := Finset.single_le_sum (f := Ca) (fun b _ => hCa b) (Finset.mem_univ a)
    calc v a ^ 2 * ∫ ω in Pat.shell h δ, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
        v a ^ 2 * (Ca a * δ * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hsh a h δ hh hδ0 hδ2) (sq_nonneg _)
      _ ≤ v a ^ 2 * (C0 * δ * ∫ ω in Pat.cell h, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) := by
          gcongr
      _ = _ := by ring
  have h4 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h3 a
  rw [← Finset.mul_sum] at h4
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ q * P.Cℓ ^ 2 := by positivity
  calc ∫ ω in Pat.shell h δ, Pat.trI h P.f0R (P.gv v) (P.gv v) ω
      ≤ p * ∫ ω in Pat.shell h δ, (P.Cℓ * P.mbar v ω) ^ 2 := h1
    _ ≤ p * (q * P.Cℓ ^ 2 * ∑ a, v a ^ 2 * ∫ ω in Pat.shell h δ, wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hp
    _ ≤ p * (q * P.Cℓ ^ 2 * (C0 * δ * ∑ a, v a ^ 2 * ∫ ω in Pat.cell h,
          wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hq) hp
    _ = _ := by ring

end MLEJets.Bridge.P1ScoreFamily

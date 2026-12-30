import MLEJets.Bridge.P1CorVerifyPeriodicConclUpper
import MLEJets.Bridge.P1CorVerifyPeriodicComplexHS

/-!
# `cor:verify`(b), periodic designs, part 42: preparation of the lower half `hlo`

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (frequencies `k` in the shrunken Voronoi cell
`C^δ_{h,Λ}`).

* `cell_two_inner_ge`, `cell_two_inner_le`: `ω ∈ C_{h,Λ}` ⇔ `|2⟨ω,λ⟩| ≤ |λ|²` for the dual points `λ`;
* **`norm_als_sub_smul_ge`**: the aliases of `ω − c k'` (`ω, k' ∈ C_{h,Λ}`, `0 ≤ c`) satisfy
  `|(ω − ck')_q| ≥ (1−c)/2·|(2π/h)q|`, hence `≥ (1−c)π/(h‖Bᵀ‖_F^{1/2})` for `q ≠ 0`
  (`norm_als_sub_smul_ge'`): the alias separation for `k` in the shrunken cell `cC_{h,Λ}`, which replaces the ball
  `|k| ≤ c₀/h` of `norm_als_sub_ge` (`c = 1/2` gives exactly `c₀/h`: `norm_als_sub_half_ge`);
* **`trace_wBlk_sq_eq_trI`**: `Re tr𝔅_m² = trI_h(f,g,g)(k_m)` (whitening + the unitary `D(ω)`), so the lattice sum
  `T = Σ_m tr𝔅_m²` of `taperCols_info_ge_rate` is a Riemann sum of the integrand of `Ĩ^per`;
* `sharpG_eq`, **`A_sq_mul_qKap`**: `sharpG = (L^dB²/Iχ+η)(1+η)(2π)^dIχA^{-2} + qKap·If·|K|p/c` and
  `A²qKap = e(2C_χ + e)`, `e = C_χ(c₀/h)^{-(N−r)}C'`;
* **`tendsto_A_sq_qKap_card`**: `A_n²qKap_n|K_n| → 0` when `|K_n|h_n^d` is bounded and `N − r > d`;
* **`tendsto_ratio_sharpG`**: `A^{-2}(2π)^dIχ / sharpG → 1/((L^dB²/Iχ+η)(1+η))` along such sequences.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open Filter Topology Matrix
open scoped Real RealInnerProductSpace

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma dualE_neg (h : ℝ) (q : Fin d → ℤ) : P.dualE h (-q) = -P.dualE h q := by
  have e : -q = 0 - q := by simp
  have h0 : P.dual 0 = 0 := by simp [dual]
  simp only [dualE]
  rw [e, ← P.dual_sub, h0, zero_sub, smul_neg, WithLp.toLp_neg]

lemma cell_norm_le {h : ℝ} {ω : Fin d → ℝ} (hω : ω ∈ P.cell h) (q : Fin d → ℤ) :
    ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤ ‖(WithLp.toLp 2 ω : E) + P.dualE h q‖ ^ 2 := by
  rw [← P.toLp_als, norm_toLp_sq, norm_toLp_sq]
  exact hω q

/-- In the cell: `−|λ|² ≤ 2⟨ω,λ⟩` for every dual point `λ = (2π/h)B^{-⊤}q`. -/
lemma cell_two_inner_ge {h : ℝ} {ω : Fin d → ℝ} (hω : ω ∈ P.cell h) (q : Fin d → ℤ) :
    -‖P.dualE h q‖ ^ 2 ≤ 2 * ⟪(WithLp.toLp 2 ω : E), P.dualE h q⟫ := by
  have := P.cell_norm_le hω q
  rw [norm_add_sq_real] at this
  linarith

/-- In the cell: `2⟨ω,λ⟩ ≤ |λ|²` for every dual point `λ`. -/
lemma cell_two_inner_le {h : ℝ} {ω : Fin d → ℝ} (hω : ω ∈ P.cell h) (q : Fin d → ℤ) :
    2 * ⟪(WithLp.toLp 2 ω : E), P.dualE h q⟫ ≤ ‖P.dualE h q‖ ^ 2 := by
  have := P.cell_two_inner_ge hω (-q)
  rw [P.dualE_neg, norm_neg, inner_neg_right] at this
  linarith

/-- **Alias separation on the shrunken cell**: for `ω, k'` in the Voronoi cell and `0 ≤ c`, every alias of
`ω − ck'` satisfies `(1−c)/2·|λ_q| ≤ |(ω − ck')_q|`, `λ_q = (2π/h)B^{-⊤}q`. -/
theorem norm_als_sub_smul_ge {h c : ℝ} (hc0 : 0 ≤ c) {ω k' : Fin d → ℝ} (hω : ω ∈ P.cell h)
    (hk : k' ∈ P.cell h) (q : Fin d → ℤ) :
    (1 - c) / 2 * ‖P.dualE h q‖ ≤ ‖(WithLp.toLp 2 (P.als h (ω - c • k') q) : E)‖ := by
  set l := P.dualE h q
  set w : E := WithLp.toLp 2 ω
  set v : E := WithLp.toLp 2 k'
  have hz : (WithLp.toLp 2 (P.als h (ω - c • k') q) : E) = w - c • v + l := by
    rw [P.toLp_als, WithLp.toLp_sub, WithLp.toLp_smul]
  rw [hz]
  have h1 := P.cell_two_inner_ge hω q
  have h2 := P.cell_two_inner_le hk q
  have hin : (1 - c) / 2 * ‖l‖ ^ 2 ≤ ⟪w - c • v + l, l⟫ := by
    rw [inner_add_left, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    nlinarith
  have hcs := real_inner_le_norm (w - c • v + l) l
  rcases (norm_nonneg l).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · have : (1 - c) / 2 * ‖l‖ * ‖l‖ ≤ ‖w - c • v + l‖ * ‖l‖ := by nlinarith
    exact le_of_mul_le_mul_right this hpos

/-- `|(ω − ck')_q| ≥ (1−c)π/(h‖Bᵀ‖_F^{1/2})` for `q ≠ 0` (`ω, k'` in the cell, `0 ≤ c ≤ 1`, `h > 0`). -/
theorem norm_als_sub_smul_ge' {h c : ℝ} (hh : 0 < h) (hc1 : c ≤ 1) (hc0 : 0 ≤ c) {ω k' : Fin d → ℝ}
    (hω : ω ∈ P.cell h) (hk : k' ∈ P.cell h) {q : Fin d → ℤ} (hq : q ≠ 0) :
    (1 - c) * π / (h * √(frob P.Bᵀ)) ≤ ‖(WithLp.toLp 2 (P.als h (ω - c • k') q) : E)‖ := by
  have h1 := P.norm_als_sub_smul_ge hc0 hω hk q
  have h2 := P.norm_dualE_sub_ge hh hq
  have h0 : P.dualE h 0 = 0 := by simp [dualE, dual]
  rw [h0, sub_zero] at h2
  have hF := Real.sqrt_pos.2 (frob_pos P.Bᵀ)
  have e : (1 - c) * π / (h * √(frob P.Bᵀ)) = (1 - c) / 2 * (2 * π / h / √(frob P.Bᵀ)) := by
    field_simp
  rw [e]
  exact (mul_le_mul_of_nonneg_left h2 (by linarith)).trans h1

/-- `c = 1/2`: the half cell gives exactly the separation `c₀/h = π/(2‖Bᵀ‖_F^{1/2}h)` of `norm_als_sub_ge`. -/
theorem norm_als_sub_half_ge {h : ℝ} (hh : 0 < h) {ω k' : Fin d → ℝ} (hω : ω ∈ P.cell h) (hk : k' ∈ P.cell h)
    {q : Fin d → ℤ} (hq : q ≠ 0) :
    π / (2 * √(frob P.Bᵀ)) / h ≤ ‖(WithLp.toLp 2 (P.als h (ω - (1 / 2 : ℝ) • k') q) : E)‖ := by
  have := P.norm_als_sub_smul_ge' (c := 1 / 2) hh (by norm_num) (by norm_num) hω hk hq
  have e : (1 - 1 / 2 : ℝ) * π / (h * √(frob P.Bᵀ)) = π / (2 * √(frob P.Bᵀ)) / h := by
    field_simp; ring
  rwa [e] at this

end MLEJets.Periodic.PerPattern

namespace MLEJets.Periodic.PerPattern

open Matrix

variable {d p : ℕ} (P : PerPattern d p)

omit P in
/-- **Whitened square trace**: with `D^*D = 1` and `S^*(D^*GD)S = 1`,
`tr((S^*D^*G'DS)²) = tr(G⁻¹G'G⁻¹G')`. -/
lemma trace_whiten_sq {G G' S D : Matrix (Fin p) (Fin p) ℂ} (hD : Dᴴ * D = 1) (hS : Sᴴ * (Dᴴ * G * D) * S = 1) :
    (Sᴴ * (Dᴴ * G' * D) * S * (Sᴴ * (Dᴴ * G' * D) * S)).trace = (G⁻¹ * G' * G⁻¹ * G').trace := by
  have hD' : D * Dᴴ = 1 := mul_eq_one_comm.1 hD
  have h1 : S * (Sᴴ * (Dᴴ * G * D)) = 1 := mul_eq_one_comm.1 hS
  have h2 : S * Sᴴ = (Dᴴ * G * D)⁻¹ :=
    (Matrix.inv_eq_left_inv (by rw [Matrix.mul_assoc]; exact h1)).symm
  have hDi : D⁻¹ = Dᴴ := Matrix.inv_eq_left_inv hD
  have hDhi : (Dᴴ)⁻¹ = D := Matrix.inv_eq_left_inv hD'
  have h3 : S * Sᴴ = Dᴴ * G⁻¹ * D := by
    rw [h2, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hDi, hDhi, Matrix.mul_assoc]
  calc (Sᴴ * (Dᴴ * G' * D) * S * (Sᴴ * (Dᴴ * G' * D) * S)).trace
      = (Sᴴ * ((Dᴴ * G' * D) * (S * Sᴴ) * (Dᴴ * G' * D) * S)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((Dᴴ * G' * D) * (S * Sᴴ) * (Dᴴ * G' * D) * S * Sᴴ).trace := by
        rw [Matrix.trace_mul_comm]
    _ = ((Dᴴ * G' * D) * (S * Sᴴ) * (Dᴴ * G' * D) * (S * Sᴴ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Dᴴ * (G' * G⁻¹ * G' * G⁻¹ * D)).trace := by
        have key : ∀ X : Matrix (Fin p) (Fin p) ℂ, D * (Dᴴ * X) = X := fun X => by
          rw [← Matrix.mul_assoc, hD', Matrix.one_mul]
        rw [h3]
        simp only [Matrix.mul_assoc, key]
    _ = (G' * G⁻¹ * G' * G⁻¹).trace := by
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hD', Matrix.mul_one]
    _ = (G⁻¹ * G' * G⁻¹ * G').trace := by
        rw [show G' * G⁻¹ * G' * G⁻¹ = G' * (G⁻¹ * G' * G⁻¹) by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm]

/-- **`Re tr𝔅_m² = trI_h(f,g,g)(k_m)`** for the whitened block `𝔅_m = S_m^*G'_h[g](k_m)S_m`
(`S_m^*G'_h[f](k_m)S_m = 1`). -/
lemma trace_wBlk_sq_eq_trI (h : ℝ) (f g : (Fin d → ℝ) → ℝ) (L : ℝ) (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ)
    (m : Fin d → ℤ) (hS : (S m)ᴴ * P.Gp h f (WithLp.ofLp (GaussianLean.Taper.lat L m)) * S m = 1) :
    (P.wBlk h g L S m * P.wBlk h g L S m).trace.re =
      P.trI h f g g (WithLp.ofLp (GaussianLean.Taper.lat L m)) := by
  unfold wBlk trI
  unfold Gp at hS ⊢
  rw [trace_whiten_sq (P.conj_mul_Dph h _) hS]

end MLEJets.Periodic.PerPattern

namespace MLEJets.Periodic.PerPattern

open Filter Topology Matrix

variable {d p : ℕ} (P : PerPattern d p)

/-- The alias-tail factor `e = C_χ(c₀/h)^{-(N−r)}‖Bᵀ‖_F^{r/2}C_{r,d}` of `qKap` (without the `A^{-1}`). -/
def tailE (h r N Cχ : ℝ) : ℝ :=
  Cχ * (Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)

/-- `sharpG = (L^dB²/Iχ+η)(1+η)(2π)^dIχA^{-2} + qKap·If·|K|p/c`. -/
lemma sharpG_eq (h r N Cχ L Bχ Iχ η If : ℝ) (Kc : ℕ) (c : ℝ) :
    P.sharpG h r N Cχ L Bχ Iχ η If Kc c =
      (L ^ d * Bχ ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ) * (h ^ d * |P.B.det|)⁻¹ ^ 2 +
        P.qKap h r N Cχ * If * (Kc * (p / c)) := by
  unfold sharpG qKap; ring

/-- **`A²qKap = e(2C_χ + e)`**, `A = h^d|det B|`. -/
lemma A_sq_mul_qKap {h : ℝ} (hh : 0 < h) (r N Cχ : ℝ) :
    (h ^ d * |P.B.det|) ^ 2 * P.qKap h r N Cχ = P.tailE h r N Cχ * (2 * Cχ + P.tailE h r N Cχ) := by
  have hd : |P.B.det| ≠ 0 := abs_ne_zero.2 P.B_det
  have hhd : h ^ d ≠ 0 := (pow_pos hh d).ne'
  unfold qKap tailE
  rw [mul_inv]
  field_simp
  ring

lemma tailE_eq {h : ℝ} (hh : 0 < h) (r N Cχ : ℝ) :
    P.tailE h r N Cχ = Cχ * (Real.pi / (2 * √(frob P.Bᵀ))) ^ (-(N - r)) *
      (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d) * h ^ (N - r) := by
  have hc : 0 < Real.pi / (2 * √(frob P.Bᵀ)) := by
    have := Real.sqrt_pos.2 (frob_pos P.Bᵀ); positivity
  unfold tailE
  rw [rpow_c0_eq hc hh]
  ring

/-- `h_n → 0⁺`, `t > 0` ⇒ `h_n^t → 0`. -/
lemma tendsto_rpow_of_tendsto_zero {h : ℕ → ℝ} (hh0 : Tendsto h atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => h n ^ t) atTop (𝓝 0) := by
  have := ((Real.continuousAt_rpow_const 0 t (Or.inr ht.le)).tendsto).comp hh0
  rwa [Real.zero_rpow ht.ne'] at this

/-- **The alias tail times the number of blocks vanishes**: if `|K_n|h_n^d ≤ C_K` and `N − r > d`, then
`e_n|K_n| → 0`. -/
theorem tendsto_tailE_mul_card {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) {r N Cχ : ℝ}
    (hCχ : 0 ≤ Cχ) (hNr : (d : ℝ) < N - r) {Kc : ℕ → ℕ} {CK : ℝ}
    (hK : ∀ n, (Kc n : ℝ) * h n ^ d ≤ CK) :
    Tendsto (fun n => P.tailE (h n) r N Cχ * Kc n) atTop (𝓝 0) := by
  set K0 := Cχ * (Real.pi / (2 * √(frob P.Bᵀ))) ^ (-(N - r)) *
      (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)
  have hK0 : 0 ≤ K0 := by
    have := Real.sqrt_pos.2 (frob_pos P.Bᵀ)
    have := GaussianLean.foldOneConst_nonneg (s := r) (d := d) zero_le_one
    positivity
  have hlim : Tendsto (fun n => K0 * CK * h n ^ (N - r - d)) atTop (𝓝 0) := by
    have := (tendsto_rpow_of_tendsto_zero hh0 (sub_pos.2 hNr)).const_mul (K0 * CK)
    simpa using this
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hlim
  · rw [P.tailE_eq (hh n)]; have := hh n; positivity
  · rw [P.tailE_eq (hh n)]
    have hn := hh n
    have e : h n ^ (N - r) = h n ^ (N - r - d) * h n ^ d := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn]; ring_nf
    rw [e]
    have h1 : 0 ≤ h n ^ (N - r - d) := by positivity
    calc K0 * (h n ^ (N - r - d) * h n ^ d) * Kc n = K0 * h n ^ (N - r - d) * (Kc n * h n ^ d) := by ring
      _ ≤ K0 * h n ^ (N - r - d) * CK := mul_le_mul_of_nonneg_left (hK n) (by positivity)
      _ = K0 * CK * h n ^ (N - r - d) := by ring

/-- **`A_n²qKap_n|K_n| → 0`** under the hypotheses of `tendsto_tailE_mul_card`. -/
theorem tendsto_A_sq_qKap_card {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) {r N Cχ : ℝ}
    (hCχ : 0 ≤ Cχ) (hNr : (d : ℝ) < N - r) {Kc : ℕ → ℕ} {CK : ℝ}
    (hK : ∀ n, (Kc n : ℝ) * h n ^ d ≤ CK) :
    Tendsto (fun n => (h n ^ d * |P.B.det|) ^ 2 * P.qKap (h n) r N Cχ * Kc n) atTop (𝓝 0) := by
  have h1 := P.tendsto_tailE_mul_card hh hh0 hCχ hNr hK
  have he : Tendsto (fun n => P.tailE (h n) r N Cχ) atTop (𝓝 0) := by
    have hlim := (tendsto_rpow_of_tendsto_zero hh0 (show 0 < N - r by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)).const_mul
      (Cχ * (Real.pi / (2 * √(frob P.Bᵀ))) ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))
    rw [mul_zero] at hlim
    exact hlim.congr fun n => (P.tailE_eq (hh n) r N Cχ).symm
  have h2 := h1.mul (he.const_add (2 * Cχ))
  rw [zero_mul] at h2
  refine h2.congr fun n => ?_
  rw [P.A_sq_mul_qKap (hh n)]; ring

/-- **The sharp ratio**: `a_n/sharpG_n → 1/((L^dB²/Iχ+η)(1+η))`, `a_n = A_n^{-2}(2π)^dIχ`, when `|K_n|h_n^d` is
bounded and `N − r > d` (all other parameters fixed). -/
theorem tendsto_ratio_sharpG {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) {r N Cχ : ℝ}
    (hCχ : 0 ≤ Cχ) (hNr : (d : ℝ) < N - r) {Kc : ℕ → ℕ} {CK : ℝ}
    (hK : ∀ n, (Kc n : ℝ) * h n ^ d ≤ CK) (L Bχ Iχ η If c : ℝ)
    (hpos : 0 < (L ^ d * Bχ ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ)) :
    Tendsto (fun n => (h n ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * Iχ) /
        P.sharpG (h n) r N Cχ L Bχ Iχ η If (Kc n) c) atTop
      (𝓝 (((2 * Real.pi) ^ d * Iχ) / ((L ^ d * Bχ ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ)))) := by
  set C0 := (L ^ d * Bχ ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ)
  have h1 := P.tendsto_A_sq_qKap_card hh hh0 hCχ hNr hK
  have hden : Tendsto (fun n => C0 + (h n ^ d * |P.B.det|) ^ 2 * P.qKap (h n) r N Cχ * Kc n * (If * (p / c)))
      atTop (𝓝 C0) := by
    have := (h1.mul_const (If * (p / c))).const_add C0
    simpa using this
  have hlim := (tendsto_const_nhds (x := (2 * Real.pi) ^ d * Iχ)).div hden hpos.ne'
  refine hlim.congr fun n => ?_
  have hA : 0 < h n ^ d * |P.B.det| := mul_pos (pow_pos (hh n) d) (abs_pos.2 P.B_det)
  have hA2 : (h n ^ d * |P.B.det|)⁻¹ ^ 2 ≠ 0 := by positivity
  have e : P.sharpG (h n) r N Cχ L Bχ Iχ η If (Kc n) c = (h n ^ d * |P.B.det|)⁻¹ ^ 2 *
      (C0 + (h n ^ d * |P.B.det|) ^ 2 * P.qKap (h n) r N Cχ * Kc n * (If * (p / c))) := by
    have hX : (h n ^ d * |P.B.det|)⁻¹ ^ 2 * (h n ^ d * |P.B.det|) ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hA.ne', one_pow]
    rw [P.sharpG_eq]
    simp only [C0]
    linear_combination (-(P.qKap (h n) r N Cχ * Kc n * If * (p / c))) * hX
  simp only [Pi.div_apply]
  rw [e, mul_div_mul_left _ _ hA2]

end MLEJets.Periodic.PerPattern

namespace MLEJets.Periodic.Lower

open Matrix
open scoped MatrixOrder ComplexOrder

variable {k m : ℕ}

/-- **`tr(DGDG) ≤ g·tr(D²G)`** for `0 ⪯ G ⪯ gI` and Hermitian `D` (the paper's
`‖B‖²_HS = tr(𝔅𝒢𝔅𝒢) ≤ ‖𝒢‖_op tr(𝔅²𝒢)`). -/
lemma re_trace_sq_le_op_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {D G : Matrix ι ι ℂ} (hD : D.IsHermitian)
    (hG : G.PosSemidef) {g : ℝ} (hgG : (((g : ℂ) • (1 : Matrix ι ι ℂ)) - G).PosSemidef) :
    (D * G * D * G).trace.re ≤ g * (D * D * G).trace.re := by
  have c1 : (D * (((g : ℂ) • (1 : Matrix ι ι ℂ)) - G) * D).PosSemidef := by
    simpa [hD.eq] using hgG.mul_mul_conjTranspose_same D
  have h1 := MLEJets.Periodic.Lower.re_trace_mul_nonneg_of_posSemidef c1 hG
  have e : (D * (((g : ℂ) • (1 : Matrix ι ι ℂ)) - G) * D * G).trace.re =
      g * (D * D * G).trace.re - (D * G * D * G).trace.re := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_sub,
      trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
  rw [Matrix.mul_assoc (D * _) D G] at h1
  rw [Matrix.mul_assoc (D * _) D G] at e
  linarith

/-- **The complex HS test with the operator bound on one side only**: for real `Σ ≻ 0`, real symmetric `Σ̇`,
complex `U`, Hermitian `𝔅`, `𝒢 = U^*ΣU ⪯ gI` and `Re tr(𝔅²𝒢) > 0`,
`(Re tr(𝔅U^*Σ̇U))²/(g·Re tr(𝔅²𝒢)) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`. Sharper than `trace_info_ge_test_complex_op_sharp`
(`g²tr𝔅²`) whenever the diagonal blocks of `𝒢` are below `g` (paper: `‖B‖²_HS ≤ ‖𝒢‖_op tr(𝔅²𝒢)`, which keeps
the factor `∫χ²/sup χ²` instead of `(∫χ²)²/(L^d sup χ²)`). -/
theorem trace_info_ge_test_complex_op_gram {S Sd : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (hSd : Sdᵀ = Sd)
    (U : Matrix (Fin k) (Fin m) ℂ) {Bc : Matrix (Fin m) (Fin m) ℂ} (hB : Bc.IsHermitian) {g : ℝ} (hg0 : 0 < g)
    (h1 : ∀ c : Fin m → ℂ, (star (U *ᵥ c) ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ (U *ᵥ c))).re ≤
      g * ∑ j, ‖c j‖ ^ 2)
    (hBt : 0 < (Bc * Bc * (Uᴴ * S.map (fun x : ℝ => (x : ℂ)) * U)).trace.re) :
    (Bc * (Uᴴ * Sd.map (fun x : ℝ => (x : ℂ)) * U)).trace.re ^ 2 /
        (g * (Bc * Bc * (Uᴴ * S.map (fun x : ℝ => (x : ℂ)) * U)).trace.re) ≤
      (S⁻¹ * Sd * S⁻¹ * Sd).trace := by
  set Sc := S.map (fun x : ℝ => (x : ℂ))
  have hSc := posDef_map_ofReal hS
  set G := Uᴴ * Sc * U
  have hG : G.PosSemidef := hSc.posSemidef.conjTranspose_mul_mul_same U
  have hq : ∀ x, star x ⬝ᵥ (G *ᵥ x) = star (U *ᵥ x) ⬝ᵥ (Sc *ᵥ (U *ᵥ x)) := fun x => by
    simp only [G]
    rw [star_mulVec, ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  have hgG : (((g : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) - G).PosSemidef := by
    have hH : (((g : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) - G).IsHermitian := by
      refine IsHermitian.sub ?_ hG.isHermitian
      simp only [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
    rw [Complex.nonneg_iff]
    constructor
    · simp only [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.sub_re, Complex.re_ofReal_mul, MLEJets.Periodic.re_star_dot_self, hq]
      linarith [h1 x]
    · have := hH.star_dotProduct_mulVec_comm x x
      rw [Complex.star_def] at this
      exact (Complex.conj_eq_iff_im.1 this).symm
  have hCS := trace_info_ge_test_complex_hs hS hSd U hB
  have hmono := re_trace_sq_le_op_mul hB hG hgG
  have ha := GaussianLean.trace_inv_mul_self_nonneg hS hSd
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ _ := hCS
    _ ≤ (S⁻¹ * Sd * S⁻¹ * Sd).trace * (g * (Bc * Bc * G).trace.re) := mul_le_mul_of_nonneg_left hmono ha

end MLEJets.Periodic.Lower

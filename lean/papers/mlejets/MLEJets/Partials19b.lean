import Mathlib
import MLEJets.GammaS
import MLEJets.BoundsConstants
import MLEJets.Skeleton.Part3
import MLEJets.Skeleton.Part1
import MLEJets.Skeleton.RemlSemipar
import MLEJets.Part1Partials
import MLEJets.Quident
import GaussianLean.Matrices.CorrelationPD
import GaussianLean.Matrices.CorrelationLimit

/-!
# `thm:gammaS`(b), `cor:verify`, `lem:semiaug` assembled from named inputs

Paper: `supp/part3.tex` (Theorem `thm:gammaS`), `supp/part1.tex` (Corollary `cor:verify`),
`supp/semipar.tex` (Lemma `lem:semiaug`).

* `thm:gammaS`(b) (Matérn, `ν` unknown, coordinates `τᶜ, a, β` = `0, 1, 2`): `gammaS_b_d5` (`d ≥ 5`: `Δ_hJ_hΔ_h` tends to
  the normalized Gram matrix of `(1, -β₀σ, Λ₀)` in `L²([-π,π]^d)`, which is positive definite) and `gammaS_b_d4`
  (`d = 4`: the limit is `gamma4 ρ₀`, `ρ₀ = ∫Λ₀/{(2π)^d∫Λ₀²}^{1/2}`, positive definite, `|ρ₀| < 1`, and
  `J_{h,aa} ∼ |D|β₀² log(1/h)/(16π²)`). Pointwise limits: `GaussianLean.gammaS_b_limits` (class 1); dominated
  convergence and normalization: `GaussianLean.tendsto_integral_mul_of_dominated`, `tendsto_corr_entry`
  (`GaussianLean/Matrices/CorrelationLimit.lean`); positive definiteness: `GaussianLean.corrMatrix_posDef`;
  decoupling of `a` in `d = 4`: `P3_decouple` (part (a)). Named inputs (`GammaSInputs`): the change of variables
  `ω = w/h` as `J_{h,ab} = k_ak_b∫g_ag_b`, measurability of the rescaled symbols, the domination
  (`|s_β(w/h)| ≤ C(1+|log|w||)`, `h^{-2}|s_a(w/h)| ≤ C|w|^{-2}`), the nondegeneracy (linear independence of
  `1, σ, Λ₀`, from the expansions near `w = 0`); in `d = 4` the bounds of part (a) and `∫_{C_h}s_a² ∼ 2π²β₀²log(1/h)`.
* `cor:verify`: `cor_verify_info` (`ass:info` from `Γₙ → Γ ≻ 0` with unit diagonal), `cor_verify_abc` (cases (a)–(c):
  `ass:info`, `ass:ident` and `thm:main1`(b), i.e. `genmle_b`), `cor_verify_d` (case (d): `ass:info` from
  `quorders_assInfo`, `ass:ident` (K) from `prop_quident`).
* `lem:semiaug`: `lem_semiaug` (pointwise: ellipticity of `f(1+th⋆)`, `∂_t log f`, `∂_t² log f` and their bounds,
  jet score independent of `t`, same spectral ratio), from `semiaug_ellip`.
-/

namespace MLEJets.Partials19b

open Real Filter Topology MeasureTheory Matrix
open GaussianLean GaussianLean.Skeleton

/-! ## `thm:gammaS`(b) -/

section GammaS

variable {d : ℕ}

/-- The cell `[-π,π]^d`. -/
noncomputable def cell (d : ℕ) : Set (Fin d → ℝ) := Set.Icc (fun _ => -π) (fun _ => π)

/-- Lebesgue measure on the cell. -/
noncomputable abbrev μc (d : ℕ) : Measure (Fin d → ℝ) := (volume : Measure (Fin d → ℝ)).restrict (cell d)

/-- The rescaled folded symbols at `h` (coordinates `τᶜ, a, β`): `1`, `h^{-2}s_a(w/h)`, `s_β(w/h)`. -/
noncomputable def gSymb (a₀ β₀ h : ℝ) (w : Fin d → ℝ) : Fin 3 → ℝ :=
  ![1, -β₀ * (∑' q, (a₀ * h ^ 2 + rhoE w q) ^ (-β₀) * (a₀ * h ^ 2 + rhoE w q)⁻¹) /
      ∑' q, (a₀ * h ^ 2 + rhoE w q) ^ (-β₀),
    (∑' q, (a₀ * h ^ 2 + rhoE w q) ^ (-β₀) * (-Real.log (a₀ * h ^ 2 + rhoE w q))) /
      ∑' q, (a₀ * h ^ 2 + rhoE w q) ^ (-β₀)]

/-- Their limits `1`, `-β₀σ(w)`, `Λ₀(w)`. -/
noncomputable def gLim (β₀ : ℝ) (w : Fin d → ℝ) : Fin 3 → ℝ :=
  ![1, -β₀ * (∑' q, rhoE w q ^ (-β₀ - 1)) / ∑' q, rhoE w q ^ (-β₀),
    (∑' q, rhoE w q ^ (-β₀) * (-Real.log (rhoE w q))) / ∑' q, rhoE w q ^ (-β₀)]

/-- The normalized Gram (correlation) matrix of `gLim` in `L²([-π,π]^d)`. -/
noncomputable def gramLim (d : ℕ) (β₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => (∫ w, gLim (d := d) β₀ w a * gLim β₀ w b ∂μc d) /
    √((∫ w, gLim (d := d) β₀ w a ^ 2 ∂μc d) * ∫ w, gLim (d := d) β₀ w b ^ 2 ∂μc d)

/-- The normalized matrix `Δ J Δ`, `Δ = diag(J)^{-1/2}`. -/
noncomputable def normd (J : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => (1 / √(J a a)) * J a b * (1 / √(J b b))

/-- **Named inputs of `thm:gammaS`(b)** for the coordinates in `S` (all of them for `d ≥ 5`, `{τᶜ, β}` for `d = 4`).
`hs n → 0⁺` and `J n` is the Whittle information `J_h` at `h = hs n`. -/
structure GammaSInputs (d : ℕ) (a₀ β₀ : ℝ) (hs : ℕ → ℝ) (J : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (S : Set (Fin 3)) :
    Prop where
  /-- change of variables `ω = w/h` in `J_h = c_D∫_{C_h}ss^⊤`: `J_{h,ab} = k_ak_b∫_{[-π,π]^d}g_ag_b` with
  `k_τ = k_β = (c_Dh^{-d})^{1/2}`, `k_a = h²(c_Dh^{-d})^{1/2}` -/
  scale : ∃ k : ℕ → Fin 3 → ℝ, (∀ n a, 0 < k n a) ∧
    ∀ n a b, J n a b = k n a * k n b * ∫ w, gSymb a₀ β₀ (hs n) w a * gSymb a₀ β₀ (hs n) w b ∂μc d
  /-- measurability of the rescaled symbols -/
  meas : ∀ a ∈ S, ∀ᶠ n in atTop, AEStronglyMeasurable (fun w => gSymb a₀ β₀ (hs n) w a) (μc d)
  /-- domination (`|s_β(w/h)| ≤ C(1+|log|w||)`, `h^{-2}|s_a(w/h)| ≤ C|w|^{-2}`), square integrable -/
  dom : ∃ D : (Fin d → ℝ) → ℝ, Integrable (fun w => D w ^ 2) (μc d) ∧
    ∀ a ∈ S, ∀ᶠ n in atTop, ∀ᵐ w ∂μc d, |gSymb a₀ β₀ (hs n) w a| ≤ D w
  /-- nondegeneracy: `1, σ, Λ₀` (those in `S`) are linearly independent in `L²` (expansions near `w = 0`) -/
  indep : ∀ c : Fin 3 → ℝ, (∀ i, i ∉ S → c i = 0) → (∀ᵐ w ∂μc d, ∑ i, c i * gLim β₀ w i = 0) → c = 0

lemma norm_le_pi_of_mem_cell {w : Fin d → ℝ} (hw : w ∈ cell d) : ‖w‖ ≤ π := by
  refine (pi_norm_le_iff_of_nonneg pi_pos.le).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨hw.1 i, hw.2 i⟩

/-- Pointwise limits, a.e. on the cell (`gammaS_b_limits`). -/
lemma gSymb_tendsto_ae (hd : 0 < d) {a₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀) {hs : ℕ → ℝ}
    (hh : Tendsto hs atTop (𝓝[>] 0)) (i : Fin 3) :
    ∀ᵐ w ∂μc d, Tendsto (fun n => gSymb a₀ β₀ (hs n) w i) atTop (𝓝 (gLim β₀ w i)) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h0 : ∀ᵐ w ∂μc d, w ≠ 0 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]; simp
  filter_upwards [h0, ae_restrict_mem (measurableSet_Icc : MeasurableSet (cell d))] with w hw0 hw
  obtain ⟨l1, l2⟩ := gammaS_b_limits hβ ha (norm_le_pi_of_mem_cell hw) hw0
  fin_cases i
  · simp [gSymb, gLim]
  · exact l2.comp hh
  · exact l1.comp hh

/-- **`thm:gammaS`(b), Gram step**: for `a, b ∈ S`, the normalized entry `(Δ_hJ_hΔ_h)_{ab}` tends to the
correlation of `gLim_a, gLim_b` in `L²([-π,π]^d)`, and `∫ gLim_a² > 0`. -/
theorem gammaS_b_gram (hd : 0 < d) {a₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀) {hs : ℕ → ℝ}
    (hh : Tendsto hs atTop (𝓝[>] 0)) {J : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {S : Set (Fin 3)}
    (H : GammaSInputs d a₀ β₀ hs J S) :
    (∀ a ∈ S, 0 < ∫ w, gLim (d := d) β₀ w a ^ 2 ∂μc d) ∧
    (∀ a ∈ S, ∀ b ∈ S, Integrable (fun w => gLim (d := d) β₀ w a * gLim β₀ w b) (μc d)) ∧
    ∀ a ∈ S, ∀ b ∈ S, Tendsto (fun n => normd (J n) a b) atTop
      (𝓝 ((∫ w, gLim (d := d) β₀ w a * gLim β₀ w b ∂μc d) /
        √((∫ w, gLim (d := d) β₀ w a ^ 2 ∂μc d) * ∫ w, gLim (d := d) β₀ w b ^ 2 ∂μc d))) := by
  obtain ⟨k, hk, hJ⟩ := H.scale
  obtain ⟨D, hD, hdom⟩ := H.dom
  have hlim := gSymb_tendsto_ae hd hβ ha hh (a₀ := a₀) (β₀ := β₀)
  have hint : ∀ a ∈ S, ∀ b ∈ S, Integrable (fun w => gLim (d := d) β₀ w a * gLim β₀ w b) (μc d) :=
    fun a ha b hb => integrable_mul_of_dominated_limit (H.meas a ha) (H.meas b hb) (hlim a) (hlim b)
      (hdom a ha) (hdom b hb) hD
  have hM : ∀ a ∈ S, ∀ b ∈ S, Tendsto (fun n => ∫ w, gSymb a₀ β₀ (hs n) w a * gSymb a₀ β₀ (hs n) w b ∂μc d)
      atTop (𝓝 (∫ w, gLim (d := d) β₀ w a * gLim β₀ w b ∂μc d)) :=
    fun a ha b hb => tendsto_integral_mul_of_dominated (H.meas a ha) (H.meas b hb) (hlim a) (hlim b)
      (hdom a ha) (hdom b hb) hD
  have hpos : ∀ a ∈ S, 0 < ∫ w, gLim (d := d) β₀ w a ^ 2 ∂μc d := by
    intro a ha
    have hI : Integrable (fun w => gLim (d := d) β₀ w a ^ 2) (μc d) := by
      simpa [sq] using hint a ha a ha
    refine lt_of_le_of_ne (integral_nonneg fun w => sq_nonneg _) fun h0 => ?_
    have hz := (integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg (gLim (d := d) β₀ w a)) hI).1 h0.symm
    have hc := H.indep (Pi.single a 1) (fun i hi => by
      simp only [Pi.single_apply]; split_ifs with h
      · subst h; exact absurd ha hi
      · rfl) (by
        filter_upwards [hz] with w hw
        simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero] at hw
        simp [Pi.single_apply, hw])
    have := congr_fun hc a
    simp at this
  refine ⟨hpos, hint, fun a ha b hb => ?_⟩
  have hsq : ∀ a, (fun w => gLim (d := d) β₀ w a ^ 2) = fun w => gLim β₀ w a * gLim β₀ w a :=
    fun a => funext fun w => sq _
  have := tendsto_corr_entry (l := atTop) (ka := fun n => k n a) (kb := fun n => k n b)
    (Eventually.of_forall fun n => hk n a) (Eventually.of_forall fun n => hk n b) (hM a ha a ha) (hM b hb b hb)
    (hM a ha b hb) (by rw [← hsq]; exact hpos a ha) (by rw [← hsq]; exact hpos b hb)
  rw [hsq, hsq]
  refine this.congr fun n => ?_
  simp only [normd, Matrix.of_apply]
  rw [hJ n a a, hJ n a b, hJ n b b]

/-- **`thm:gammaS`(b), `d ≥ 5`** (class 2): `Δ_hJ_hΔ_h → Γ`, the normalized Gram matrix of `(1, -β₀σ, Λ₀)` in
`L²([-π,π]^d)`, and `Γ` is positive definite (the second part of Assumption `ass:G`). -/
theorem gammaS_b_d5 (hd : 0 < d) {a₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀) {hs : ℕ → ℝ}
    (hh : Tendsto hs atTop (𝓝[>] 0)) {J : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (H : GammaSInputs d a₀ β₀ hs J Set.univ) :
    (∀ a b, Tendsto (fun n => normd (J n) a b) atTop (𝓝 (gramLim d β₀ a b))) ∧ (gramLim d β₀).PosDef := by
  obtain ⟨-, hint, hconv⟩ := gammaS_b_gram hd hβ ha hh H
  refine ⟨fun a b => hconv a trivial b trivial, ?_⟩
  have hpd := corrMatrix_posDef (μ := μc d) (fun i w => gLim (d := d) β₀ w i) (fun _ => False)
    (fun i j _ _ => hint i trivial j trivial) (fun c _ h => H.indep c (fun i hi => absurd trivial hi) h)
  convert hpd using 1
  ext a b
  simp [gramLim]

/-- `∫_{[-π,π]^d} 1 = (2π)^d`. -/
lemma integral_one_cell (d : ℕ) : ∫ _w, (1 : ℝ) ∂μc d = (2 * π) ^ d := by
  rw [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ, cell,
    Real.volume_Icc_pi_toReal (fun i => by linarith [pi_pos])]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring_nf

/-- `ρ₀ = ∫Λ₀/{(2π)^d∫Λ₀²}^{1/2}`. -/
noncomputable def rho0 (d : ℕ) (β₀ : ℝ) : ℝ :=
  (∫ w, gLim (d := d) β₀ w 2 ∂μc d) / √((2 * π) ^ d * ∫ w, gLim (d := d) β₀ w 2 ^ 2 ∂μc d)

/-- **Named inputs of part (a) for `a` in `d = 4`** (bounds of the proof of `thm:gammaS`(a)):
`|J_{h,ab}| ≤ C h^{-d/2}`, `J_{h,aa} ≥ c log(1/h)`, `J_{h,bb} ≥ c h^{-d}` for `b ∈ {τᶜ, β}`. -/
structure GammaSDecouple (d : ℕ) (hs : ℕ → ℝ) (J : ℕ → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  bounds : ∃ c C : ℝ, 0 < c ∧ (∀ᶠ n in atTop, c * Real.log (1 / hs n) ≤ J n 1 1) ∧
    ∀ b ∈ ({0, 2} : Set (Fin 3)), (∀ᶠ n in atTop, |J n 1 b| ≤ C * √(hs n ^ (-(d : ℝ)))) ∧
      ∀ᶠ n in atTop, c * hs n ^ (-(d : ℝ)) ≤ J n b b

/-- **`thm:gammaS`(b), `d = 4`** (class 2): `Δ_hJ_hΔ_h → gamma4 ρ₀`, `ρ₀ = ∫Λ₀/{(2π)^d∫Λ₀²}^{1/2}`; `gamma4 ρ₀` is
positive definite and `|ρ₀| < 1`; and `J_{h,aa}/{|D|β₀² log(1/h)/(16π²)} → 1` given
`J_{h,aa} = c_D∫_{C_h}s_a²` and `∫_{C_h}s_a² ∼ 2π²β₀² log(1/h)` (`ex:matern`, `P3_matern_d4`). -/
theorem gammaS_b_d4 {a₀ β₀ : ℝ} (hβ : (4 : ℝ) < 2 * β₀) (ha : 0 ≤ a₀) {hs : ℕ → ℝ}
    (hh : Tendsto hs atTop (𝓝[>] 0)) {J : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (H : GammaSInputs 4 a₀ β₀ hs J {0, 2}) (Hdec : GammaSDecouple 4 hs J)
    {Dv : ℝ} (hDv : 0 < Dv) {Ia : ℕ → ℝ} (hJa : ∀ n, J n 1 1 = Dv / (2 * (2 * π) ^ 4) * Ia n)
    (hIa : Tendsto (fun n => Ia n / (2 * π ^ 2 * β₀ ^ 2 * Real.log (1 / hs n))) atTop (𝓝 1)) :
    (∀ a b, Tendsto (fun n => normd (J n) a b) atTop (𝓝 (gamma4 (rho0 4 β₀) a b))) ∧
    (gamma4 (rho0 4 β₀)).PosDef ∧ |rho0 4 β₀| < 1 ∧
    Tendsto (fun n => J n 1 1 / (Dv * β₀ ^ 2 * Real.log (1 / hs n) / (16 * π ^ 2))) atTop (𝓝 1) := by
  have hβ0 : 0 < β₀ := by linarith
  obtain ⟨hpos, hint, hconv⟩ := gammaS_b_gram (by norm_num) (by exact_mod_cast hβ) ha hh H
  obtain ⟨k, hk, hJ⟩ := H.scale
  obtain ⟨c, C, hc, h11, hb⟩ := Hdec.bounds
  have hsymm : ∀ n a b, J n a b = J n b a := fun n a b => by
    rw [hJ, hJ, mul_comm (k n a)]; congr 1; exact integral_congr_ae (Eventually.of_forall fun w => mul_comm _ _)
  have hhpos : ∀ᶠ n in atTop, 0 < hs n := hh.eventually self_mem_nhdsWithin
  have hh1 : ∀ᶠ n in atTop, hs n < 1 :=
    (tendsto_nhdsWithin_iff.1 hh).1.eventually (gt_mem_nhds one_pos)
  have hL : Tendsto (fun n => Real.log (1 / hs n)) atTop atTop := by
    simp_rw [one_div]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hh)
  have hy : ∀ᶠ n in atTop, 0 < hs n ^ (-(4 : ℝ)) := by
    filter_upwards [hhpos] with n hn using Real.rpow_pos_of_pos hn _
  -- decoupled entries
  have hdec : ∀ b ∈ ({0, 2} : Set (Fin 3)), Tendsto (fun n => normd (J n) 1 b) atTop (𝓝 0) := by
    intro b hbS
    obtain ⟨hab0, hbb0⟩ := hb b hbS
    have hab : ∀ᶠ n in atTop, |J n 1 b| ≤ C * √(hs n ^ (-(4 : ℝ))) := by
      refine hab0.mono fun n h => ?_; convert h using 4
    have hbb : ∀ᶠ n in atTop, c * hs n ^ (-(4 : ℝ)) ≤ J n b b := by
      refine hbb0.mono fun n h => ?_; convert h using 3
    -- shift to positive `y`
    obtain ⟨N, hN⟩ := eventually_atTop.1 hy
    have hd := P3_decouple (x := fun n => Real.log (1 / hs (n + N))) (y := fun n => hs (n + N) ^ (-(4 : ℝ)))
      (Jab := fun n => J (n + N) 1 b) (Jaa := fun n => J (n + N) 1 1) (Jbb := fun n => J (n + N) b b) hc
      (hL.comp (tendsto_add_atTop_nat N)) (fun n => hN _ (by omega))
      ((tendsto_add_atTop_nat N).eventually hab)
      ((tendsto_add_atTop_nat N).eventually h11) ((tendsto_add_atTop_nat N).eventually hbb)
    rw [← tendsto_add_atTop_iff_nat N]
    refine hd.congr' ?_
    have hLpos : ∀ᶠ n in atTop, 0 < Real.log (1 / hs n) := hL.eventually_gt_atTop 0
    filter_upwards [(tendsto_add_atTop_nat N).eventually (h11.and hLpos),
      (tendsto_add_atTop_nat N).eventually (hbb.and hy)] with n h1 h2
    have hA : 0 ≤ J (n + N) 1 1 := le_trans (by nlinarith [h1.2]) h1.1
    have hB : 0 ≤ J (n + N) b b := le_trans (by nlinarith [h2.2]) h2.1
    simp only [normd, Matrix.of_apply, Real.sqrt_mul hA]
    by_cases hA0 : √(J (n + N) 1 1) = 0
    · simp [hA0]
    by_cases hB0 : √(J (n + N) b b) = 0
    · simp [hB0]
    field_simp
  have hg0 : ∀ w : Fin 4 → ℝ, gLim β₀ w 0 = 1 := fun w => by simp [gLim]
  have hone : ∫ w, gLim (d := 4) β₀ w 0 ^ 2 ∂μc 4 = (2 * π) ^ 4 := by
    simp_rw [hg0, one_pow]; exact integral_one_cell 4
  have hpos2 := hpos 2 (by simp)
  have hpi : (0 : ℝ) < (2 * π) ^ 4 := by positivity
  have hdiag : ∀ a, Tendsto (fun n => normd (J n) a a) atTop (𝓝 1) := by
    intro a
    have hev : ∀ᶠ n in atTop, 0 < J n a a := by
      have hS : ∀ a ∈ ({0, 2} : Set (Fin 3)), ∀ᶠ n in atTop, 0 < J n a a := by
        intro a haS
        have hl := hconv a haS a haS
        have h1 : (∫ w, gLim (d := 4) β₀ w a * gLim β₀ w a ∂μc 4) /
            √((∫ w, gLim (d := 4) β₀ w a ^ 2 ∂μc 4) * ∫ w, gLim (d := 4) β₀ w a ^ 2 ∂μc 4) = 1 := by
          simp_rw [← sq]; rw [Real.sqrt_sq (hpos a haS).le, div_self (hpos a haS).ne']
        rw [h1] at hl
        filter_upwards [hl.eventually (lt_mem_nhds one_pos)] with n hn
        by_contra hneg
        have hle : J n a a ≤ 0 := not_lt.1 hneg
        simp only [normd, Matrix.of_apply, Real.sqrt_eq_zero'.2 hle] at hn
        simp at hn
      fin_cases a
      · exact hS 0 (by simp)
      · filter_upwards [h11, hL.eventually_gt_atTop 0] with n h1 h2
        exact lt_of_lt_of_le (mul_pos hc h2) h1
      · exact hS 2 (by simp)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    simp only [normd, Matrix.of_apply]
    exact (corr_diag_self hn).symm
  have h02 := hconv 0 (by simp) 2 (by simp)
  have h20 := hconv 2 (by simp) 0 (by simp)
  have hr02 : (∫ w, gLim (d := 4) β₀ w 0 * gLim β₀ w 2 ∂μc 4) /
      √((∫ w, gLim (d := 4) β₀ w 0 ^ 2 ∂μc 4) * ∫ w, gLim (d := 4) β₀ w 2 ^ 2 ∂μc 4) = rho0 4 β₀ := by
    rw [hone]; simp only [hg0, one_mul, rho0]
  have hr20 : (∫ w, gLim (d := 4) β₀ w 2 * gLim β₀ w 0 ∂μc 4) /
      √((∫ w, gLim (d := 4) β₀ w 2 ^ 2 ∂μc 4) * ∫ w, gLim (d := 4) β₀ w 0 ^ 2 ∂μc 4) = rho0 4 β₀ := by
    rw [hone, mul_comm (∫ w, gLim (d := 4) β₀ w 2 ^ 2 ∂μc 4)]; simp only [hg0, mul_one, rho0]
  rw [hr02] at h02
  rw [hr20] at h20
  have hsym1 : ∀ b, (fun n => normd (J n) b 1) = fun n => normd (J n) 1 b := fun b => funext fun n => by
    simp only [normd, Matrix.of_apply]; rw [hsymm n b 1]; ring
  have hlimit : ∀ a b, Tendsto (fun n => normd (J n) a b) atTop (𝓝 (gamma4 (rho0 4 β₀) a b)) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [gamma4] <;> norm_num
    · exact hdiag 0
    · rw [hsym1]; exact hdec 0 (by simp)
    · exact h02
    · exact hdec 0 (by simp)
    · exact hdiag 1
    · exact hdec 2 (by simp)
    · exact h20
    · rw [hsym1]; exact hdec 2 (by simp)
    · exact hdiag 2
  -- positive definiteness, from `corrMatrix_posDef` with the boundary coordinate `a`
  have hpd : (gamma4 (rho0 4 β₀)).PosDef := by
    have hint' : ∀ i j : Fin 3, ¬ i = 1 → ¬ j = 1 →
        Integrable (fun w => gLim (d := 4) β₀ w i * gLim β₀ w j) (μc 4) := by
      intro i j hi hj
      refine hint i ?_ j ?_ <;> [fin_cases i; fin_cases j] <;> simp_all
    have hP := corrMatrix_posDef (μ := μc 4) (fun i w => gLim (d := 4) β₀ w i) (fun i => i = 1) hint'
      (fun c hc h => H.indep c (fun i hi => hc i (by fin_cases i <;> simp_all)) h)
    convert hP using 1
    ext a b
    have h22 : (∫ w, gLim (d := 4) β₀ w 2 * gLim β₀ w 2 ∂μc 4) /
        √((∫ w, gLim (d := 4) β₀ w 2 ^ 2 ∂μc 4) * ∫ w, gLim (d := 4) β₀ w 2 ^ 2 ∂μc 4) = 1 := by
      simp_rw [← sq]; rw [Real.sqrt_sq hpos2.le, div_self hpos2.ne']
    have h00 : (∫ w, gLim (d := 4) β₀ w 0 * gLim β₀ w 0 ∂μc 4) /
        √((∫ w, gLim (d := 4) β₀ w 0 ^ 2 ∂μc 4) * ∫ w, gLim (d := 4) β₀ w 0 ^ 2 ∂μc 4) = 1 := by
      simp_rw [← sq]; rw [hone, Real.sqrt_sq hpi.le, div_self hpi.ne']
    fin_cases a <;> fin_cases b <;> simp only [gamma4, Matrix.of_apply] <;> norm_num
      <;> first | exact h00.symm | exact h22.symm | exact hr02.symm | exact hr20.symm
  have hrho : |rho0 4 β₀| < 1 := by
    have := hpd.det_pos
    rw [gamma4_det] at this
    exact abs_lt_of_sq_lt_sq' (by nlinarith) zero_le_one |> fun h => abs_lt.2 h
  refine ⟨hlimit, hpd, hrho, ?_⟩
  refine hIa.congr' ?_
  filter_upwards [hhpos, hh1, hL.eventually_gt_atTop 0] with n h0 h1 h2
  rw [hJa, ← (P3_matern_d4 Dv β₀ (hs n) hDv hβ0 h0 h1).1]
  have : (0 : ℝ) < Dv / (2 * (2 * π) ^ 4) := by positivity
  have : (0 : ℝ) < 2 * π ^ 2 * β₀ ^ 2 * Real.log (1 / hs n) := by positivity
  field_simp

end GammaS

/-! ## `cor:verify` -/

section CorVerify

open GaussianLean.Skeleton.LK

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- A positive definite matrix has `xᵀΓx ≥ 2c|x|²` for some `c > 0` (from `P3_posDef_lower`). -/
lemma quad_lower_of_posDef {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) :
    ∃ c > (0 : ℝ), ∀ x, 2 * c * (x ⬝ᵥ x) ≤ quad Γ x := by
  obtain ⟨m, hm, h⟩ := P3_posDef_lower Γ hΓ
  refine ⟨m / 2, by positivity, fun x => ?_⟩
  have h1 := h (WithLp.toLp 2 x)
  have hn : ‖(WithLp.toLp 2 x : P3Vec q)‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp [dotProduct, sq]
  rw [hn] at h1
  have h2 : 2 * (m / 2) = m := by ring
  rw [h2]
  simpa [P3qf, quad] using h1

variable (M : Model Ω q N d)

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- **`cor:verify`, `ass:info` from a limit** (class 1 given the limit): if `Δ'ₙIₙΔ'ₙ → Γ` for some positive norming
`Δ'ₙ` (`thm:gdlan`(a) in case (a), the normalized Whittle information in cases (b), (c)), `Γ` positive definite with
unit diagonal, and `Δ'²ₙ,ₐ∫_{|ω|≤n^{1/d}}mₐ² ≤ C`, then `ass:info` holds for `Δₙ = diag(Iₙ)^{-1/2}`. -/
theorem cor_verify_info (hΓl : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a))
    {Δ' : ℕ → Fin q → ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} (hΔ' : ∀ n a, 0 < Δ' n a)
    (hconv : ∀ a b, Tendsto (fun n => Δ' n a * M.I n a b * Δ' n b) atTop (𝓝 (Γ a b)))
    (hdiag : ∀ a, Γ a a = 1) (hΓ : Γ.PosDef) {C : ℝ} (hC : 0 < C)
    (hJ : ∀ᶠ n in atTop, ∀ a, Δ' n a ^ 2 * M.Jm n a ≤ C) (hunk : M.UnkExtra) : InfoAss M := by
  obtain ⟨c, hc, hq⟩ := quad_lower_of_posDef hΓ
  obtain ⟨h1, h2⟩ := cor_verify_a_info hΔ' hconv hdiag hc hq hC hJ
  refine ⟨h1, ⟨c, hc, ?_⟩, hunk⟩
  filter_upwards [h2] with n hn x
  rw [hΓl n, show M.Δ n = fun a => 1 / √(M.I n a a) from funext (hΔ n)]
  exact hn x

/-- **`cor:verify`(a)–(c)** (class 2): with the limit `Δ'ₙIₙΔ'ₙ → Γ ≻ 0` of the case (named input: `thm:gdlan`(a) for
(a), the information part of `thm:gdperiodic` for (b), `thm:info` on grids for (c)), (K) on `Uₙ` (`lem:gdkl` in case
(a)) and the structural conditions on `H`, Assumptions `ass:info` and `ass:ident` hold, and `thm:main1`(b)
(`genmle_b`) applies. -/
theorem cor_verify_abc [MeasurableSpace N] (hLK : LikThm M.E M.R M.O) (hV : VerifyLemma M)
    (hKL : KLComparable M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hΓl : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJm : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA)
    {Δ' : ℕ → Fin q → ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} (hΔ' : ∀ n a, 0 < Δ' n a)
    (hconv : ∀ a b, Tendsto (fun n => Δ' n a * M.I n a b * Δ' n b) atTop (𝓝 (Γ a b)))
    (hdiag : ∀ a, Γ a a = 1) (hΓ : Γ.PosDef) {C : ℝ} (hC : 0 < C)
    (hJ : ∀ᶠ n in atTop, ∀ a, Δ' n a ^ 2 * M.Jm n a ≤ C) (hunk : M.UnkExtra)
    {H : Set N} (hK : HK M.R M.Uθ) (hU : M.IdentUnif H) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : M.E.η₀ ∈ H) (hHi : (intrinsicInterior ℝ H).Nonempty) (hH' : H ⊆ M.H')
    (hFH : M.Ellip → M.ScoreA → M.Equiv H) {ηs : N} (hηs : ηs ∈ H) :
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, Ω n → (Fin q → ℝ) × N, MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → ∀ S : ∀ n, Ω n → (Fin q → ℝ) × N, MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → M.O.etaConv H S) := by
  have hinfo := cor_verify_info M hΓl hΔ hΔ' hconv hdiag hΓ hC hJ hunk
  obtain ⟨c, C', hc, hK⟩ := hK
  have hid : IdentAss M H :=
    ⟨hU, hHc, hHv, hη₀, hHi, c, C', hc, hK.mono fun n hn u hu => (hn u hu).1⟩
  exact ⟨hinfo, hid, genmle_b M hLK hV hKL hF hΓl hΔ hpsd hJm hel hsc hinfo hid hH' hFH hηs⟩

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- **`cor:verify`(d)** (class 2): on quasi-uniform designs, `ass:info` from the lower bound and the Bessel bound
(`prop:quorders`, `quorders_assInfo`), and (K) of `ass:ident` from `prop:quident` (`prop_quident`: `lem:kl-main`(a),
the Fourier step, the orders). Maximum likelihood is then `prop:qumle` (`mle_near_far`). -/
theorem cor_verify_d (hΓl : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) {c C : ℝ} (hc : 0 < c)
    (hC : 0 < C) (hJpos : ∀ᶠ n in atTop, ∀ a, 0 < M.Jm n a)
    (hlow : ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, c * ∑ a, v a ^ 2 * M.Jm n a ≤ v ⬝ᵥ (M.I n *ᵥ v))
    (hbes : ∀ᶠ n in atTop, ∀ a, M.I n a a ≤ C * M.Jm n a) (hunk : M.UnkExtra)
    (trE Q : ℕ → (Fin q → ℝ) → ℝ)
    (hA : ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ u ∈ M.Uθ n, c' * trE n u ≤ M.R.kl₁ n u ∧ c' * trE n u ≤ M.R.kl₂ n u)
    (hB : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ u ∈ M.Uθ n, c₁ * Q n u - C₁ ≤ trE n u)
    (hQ : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ n in atTop, ∀ u ∈ M.Uθ n, c₂ * ‖u‖ ^ 2 ≤ Q n u) :
    InfoAss M ∧ HK M.R M.Uθ := by
  have h := MLEJets.Part1Partials.quorders_assInfo hc hC hJpos hlow hbes
  refine ⟨⟨⟨c, hc, h.mono fun n hn => hn.1⟩, ⟨c / C, by positivity, ?_⟩, hunk⟩,
    GaussianLean.R1.prop_quident M.R M.Uθ trE Q hA hB hQ⟩
  filter_upwards [h] with n hn x
  rw [hΓl n, show M.Δ n = fun a => 1 / √(M.I n a a) from funext (hΔ n)]
  exact hn.2 x

end CorVerify

/-! ## `lem:semiaug` (pointwise) -/

section Semiaug

/-- **`lem:semiaug`** (class 1, pointwise at a frequency `ω`; the constants do not depend on `ω`, the parameter or
`t`, which gives the uniformity on `Θ' × H' × (-δ, 1+δ)`). Working family: `f = f_{ϑ,η}(ω)` with
`c_L e ≤ f ≤ C_U e` (`e = (1+|ω|)^{-2β}`); deviation `h = h⋆(ω)` with `1 + h ≥ c`, `|h| ≤ C w`, `0 < w ≤ 1`
(`w = w_{γ'}`), `|∂_ω h| ≤ C w w₁`; `κ = min{1,c} - δC > 0`. For `t ∈ (-δ, 1+δ)`:
(1) ellipticity `κ c_L e ≤ f(1+th) ≤ (1+(1+δ)C) C_U e`;
(2) `∂_t log{f(1+th)} = h/(1+th)`, `∂_t{h/(1+th)} = -h²/(1+th)²`, bounded by `(C/κ)w` and `(C/κ)²w`;
(3) `∂_ω{h/(1+th)} = ∂_ωh/(1+th)²`, bounded by `(C/κ²)ww₁`;
(4) the jet score does not depend on `t`: `∂_ϑ log{g(ϑ)(1+th)} = g'/g`;
(5) same spectral ratio: `f(1+th)/{f'(1+th)} = f/f'`. -/
theorem lem_semiaug {f e cL CU h c C w δ t : ℝ} (he : 0 < e) (hcL : 0 < cL) (hf : cL * e ≤ f) (hfU : f ≤ CU * e)
    (hc : c ≤ 1 + h) (hhw : |h| ≤ C * w) (hw0 : 0 < w) (hw1 : w ≤ 1) (hδ : 0 ≤ δ)
    (hκ : 0 < min 1 c - δ * C) (ht : t ∈ Set.Ioo (-δ) (1 + δ)) :
    ((min 1 c - δ * C) * cL * e ≤ f * (1 + t * h) ∧ f * (1 + t * h) ≤ (1 + (1 + δ) * C) * CU * e) ∧
    (HasDerivAt (fun s => Real.log (f * (1 + s * h))) (h / (1 + t * h)) t ∧
      HasDerivAt (fun s => h / (1 + s * h)) (-h ^ 2 / (1 + t * h) ^ 2) t ∧
      |h / (1 + t * h)| ≤ C / (min 1 c - δ * C) * w ∧
      |-h ^ 2 / (1 + t * h) ^ 2| ≤ (C / (min 1 c - δ * C)) ^ 2 * w) ∧
    (∀ (hf : ℝ → ℝ) (x h' w₁ : ℝ), hf x = h → HasDerivAt hf h' x → |h'| ≤ C * w * w₁ →
      HasDerivAt (fun y => hf y / (1 + t * hf y)) (h' / (1 + t * h) ^ 2) x ∧
      |h' / (1 + t * h) ^ 2| ≤ C / (min 1 c - δ * C) ^ 2 * (w * w₁)) ∧
    (∀ (g : ℝ → ℝ) (θ g' : ℝ), 0 < g θ → HasDerivAt g g' θ →
      HasDerivAt (fun θ => Real.log (g θ * (1 + t * h))) (g' / g θ) θ) ∧
    (∀ f' : ℝ, f * (1 + t * h) / (f' * (1 + t * h)) = f / f') := by
  set κ := min 1 c - δ * C with hκdef
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg h).trans hhw
    by_contra hneg; push Not at hneg; nlinarith
  have hhC : |h| ≤ C := hhw.trans (by nlinarith)
  have hlow : κ ≤ 1 + t * h := (GaussianLean.Skeleton.LK.semiaug_ellip hc hhC hδ).2 ht
  have hpos : 0 < 1 + t * h := lt_of_lt_of_le hκ hlow
  have hf0 : 0 < f := lt_of_lt_of_le (mul_pos hcL he) hf
  have hup : 1 + t * h ≤ 1 + (1 + δ) * C := by
    have : |t| ≤ 1 + δ := abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩
    have : |t * h| ≤ (1 + δ) * C := by rw [abs_mul]; exact mul_le_mul this hhC (abs_nonneg _) (by linarith)
    linarith [(abs_le.1 this).2]
  have hbase : |h / (1 + t * h)| ≤ C / κ * w := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc |h| ≤ C * w := hhw
      _ = C / κ * w * κ := by field_simp
      _ ≤ C / κ * w * (1 + t * h) := mul_le_mul_of_nonneg_left hlow (by positivity)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, hbase, ?_⟩, ?_, ?_, ?_⟩
  · calc κ * cL * e = κ * (cL * e) := by ring
      _ ≤ (1 + t * h) * f := mul_le_mul hlow hf (by positivity) hpos.le
      _ = f * (1 + t * h) := by ring
  · calc f * (1 + t * h) ≤ (CU * e) * (1 + (1 + δ) * C) := mul_le_mul hfU hup hpos.le (by
          have : 0 < CU * e := lt_of_lt_of_le hf0 hfU
          exact this.le)
      _ = (1 + (1 + δ) * C) * CU * e := by ring
  · have hd : HasDerivAt (fun s => f * (1 + s * h)) (f * h) t := by
      simpa using ((hasDerivAt_id t).mul_const h).const_add 1 |>.const_mul f
    have := hd.log (by positivity)
    convert this using 1
    field_simp
  · have hd : HasDerivAt (fun s => 1 + s * h) h t := by
      simpa using ((hasDerivAt_id t).mul_const h).const_add 1
    have := (hasDerivAt_const t h).div hd hpos.ne'
    convert this using 1
    ring
  · have hsq : |-h ^ 2 / (1 + t * h) ^ 2| = |h / (1 + t * h)| ^ 2 := by
      rw [neg_div, abs_neg, ← div_pow, abs_pow]
    rw [hsq]
    calc |h / (1 + t * h)| ^ 2 ≤ (C / κ * w) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbase 2
      _ = (C / κ) ^ 2 * w * w := by ring
      _ ≤ (C / κ) ^ 2 * w * 1 := mul_le_mul_of_nonneg_left hw1 (by positivity)
      _ = (C / κ) ^ 2 * w := by ring
  · intro hfn x h' w₁ hx hd hh'
    have hd1 : HasDerivAt (fun y => 1 + t * hfn y) (t * h') x := by
      simpa using (hd.const_mul t).const_add 1
    have hposx : 1 + t * hfn x ≠ 0 := by rw [hx]; exact hpos.ne'
    refine ⟨?_, ?_⟩
    · have := hd.div hd1 hposx
      convert this using 1
      rw [hx]; field_simp; ring
    · rw [abs_div, abs_of_pos (pow_pos hpos 2), div_le_iff₀ (pow_pos hpos 2)]
      have hk2 : κ ^ 2 ≤ (1 + t * h) ^ 2 := pow_le_pow_left₀ hκ.le hlow 2
      calc |h'| ≤ C * w * w₁ := hh'
        _ = C / κ ^ 2 * (w * w₁) * κ ^ 2 := by field_simp
        _ ≤ C / κ ^ 2 * (w * w₁) * (1 + t * h) ^ 2 := by
          refine mul_le_mul_of_nonneg_left hk2 ?_
          have h0 : 0 ≤ C * w * w₁ := (abs_nonneg _).trans hh'
          have : C / κ ^ 2 * (w * w₁) = (C * w * w₁) / κ ^ 2 := by ring
          rw [this]; exact div_nonneg h0 (sq_nonneg _)
  · intro g θ g' hg hd
    have hd2 : HasDerivAt (fun θ => g θ * (1 + t * h)) (g' * (1 + t * h)) θ := hd.mul_const _
    have := hd2.log (by positivity)
    convert this using 1
    field_simp
  · intro f'
    rw [mul_div_mul_right _ _ hpos.ne']

end Semiaug

end MLEJets.Partials19b

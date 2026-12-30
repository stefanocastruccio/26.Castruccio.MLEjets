import MLEJets.Bridge.GridCentNuisPcNormSym_51h

/-!
# `lem:pc-norm` (supp/part3.tex l.586–593) for the centred grid model with nuisance: Assumption G at `η*` from
# Assumption G at `η₀`

Paper: `lem:pc-norm`: for `η* ∈ H`, `Δ_h(η*)Δ_h⁻¹ → I` and `Γ(η*) = Γ`; its proof uses `thm:nuislan`(a),
`Δ_h{Ĩ_h(η*) - Ĩ_h(η₀)}Δ_h → 0`. Here, for the Whittle information `J_h(η) = (c_D/2)∫_{C_h}s(η)s(η)ᵀ`
(`p3JmatS`) of the centred model:

* `tendsto_Delta_sq_int_env_mEnv`: for an envelope system `(M_a, Δ_a)` and `ρ > 0`,
  `Δ_a²∫_{C_h}M_a²m_ρ → 0` (`m_ρ ≤ δ^ρ + m_1²/δ²`, (e2) and (e3a)).
* **`AssHS.whittle_eta_sub_tendsto`**: `Δ_h(η₀){J_h(η*) - J_h(η₀)}Δ_h(η₀) → 0` (the Whittle half of
  `thm:nuislan`(a)), from Assumption H and the first part of Assumption G at `η₀` only, via the pointwise bound
  `AssHS.centSym_sub_le`.
* **`AssHS.assG_eta_of_eta0`**: Assumption G at `η₀` (both parts, limit `Γ`) gives
  (i) `Δ_h(η*)/Δ_h(η₀) → 1` (`lem:pc-norm`, first claim),
  (ii) `Δ_h(η*)J_h(η*)Δ_h(η*) → Γ` (`Γ(η*) = Γ`, second claim: the second part of Assumption G at `η*`),
  (iii) the first part of Assumption G at `η*`, `∫_{C_h}(M^h_a)² ≤ CJ_{h,aa}(η*)` for every stage.
  For (iii) at every stage (the Lean hypothesis `hG` is stated for all `n`, the paper's for small `h`), the input
  `hJpos : ∀ n a, 0 < J_{h,aa}(η*)` is used: the norming `Δ_h(η*) = diag(J_h(η*))^{-1/2}` of `lem:pc-norm` must be
  defined at each stage; for large `n` it follows from (ii). For `η* = η₀` it is the first part of G at `η₀`.

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `m_ρ = m_1^ρ`. -/
lemma mEnv_eq_rpow_one (h ρ : ℝ) (ω : Fin d → ℝ) : mEnv h ρ ω = mEnv h 1 ω ^ ρ := by
  unfold mEnv
  have h0 : 0 < 1 + Metric.infDist ω (dualLattice h) := by
    have := Metric.infDist_nonneg (x := ω) (s := dualLattice h); linarith
  rw [← Real.rpow_mul h0.le]; ring_nf

/-- `m_ρ ≤ δ^ρ + m_1²/δ²` for `0 < δ`, `ρ ≥ 0`. -/
lemma mEnv_le_split {h ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (ω : Fin d → ℝ) :
    mEnv h ρ ω ≤ δ ^ ρ + mEnv h 1 ω ^ 2 / δ ^ 2 := by
  have hm1 := mEnv_nonneg (d := d) h 1 ω
  have hq : 0 ≤ mEnv h 1 ω ^ 2 / δ ^ 2 := by positivity
  have hd : 0 ≤ δ ^ ρ := Real.rpow_nonneg hδ.le _
  rcases le_or_gt (mEnv h 1 ω) δ with hle | hlt
  · rw [mEnv_eq_rpow_one]
    have := Real.rpow_le_rpow hm1 hle hρ
    linarith
  · have h1 : 1 ≤ mEnv h 1 ω ^ 2 / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hδ.le hlt.le 2
    have := mEnv_le_one (d := d) (h := h) hρ ω
    linarith

/-- **`Δ_a²∫_{C_h}M_a²m_ρ → 0`** for an envelope system of the centred envelopes and `ρ > 0`. -/
theorem tendsto_Delta_sq_int_env_mEnv {γ : Fin p → ℝ} {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    {Δ : ℕ → ℝ} {Aex : ℝ} (a : Fin (p + 2))
    (hES : GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) Δ Aex) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n => Δ n ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 * mEnv (h n) ρ ω)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hES.e2
  have he3 := hES.e3a
  have hC0 : 0 ≤ C := le_trans (mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => sq_nonneg _)) (hC 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- choose `δ ≤ 1` with `δ^ρ(C+1) < ε/2`
  set x := ε / (2 * (C + 1)) with hx
  have hx0 : 0 < x := by positivity
  set δ := min 1 (x ^ ρ⁻¹) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (Real.rpow_pos_of_pos hx0 _)
  have hδρ : δ ^ ρ ≤ x := by
    have := Real.rpow_le_rpow hδ0.le (min_le_right 1 (x ^ ρ⁻¹)) hρ.le
    rwa [Real.rpow_inv_rpow hx0.le hρ.ne'] at this
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 he3 (ε / 2 * δ ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hY := hN n hn
  rw [Real.dist_eq, sub_zero] at hY ⊢
  have hint1 : IntegrableOn (fun ω => centEnv γ (h n) a ω ^ 2) (gridCube (d := d) (h n) 0) :=
    integrableOn_gridCube ((continuous_centEnv (hh n) a).pow 2) _ _
  have hint2 : IntegrableOn (fun ω => centEnv γ (h n) a ω ^ 2 * mEnv (h n) 1 ω ^ 2) (gridCube (d := d) (h n) 0) :=
    integrableOn_gridCube (((continuous_centEnv (hh n) a).pow 2).mul ((continuous_mEnv _ _).pow 2)) _ _
  have hint3 : IntegrableOn (fun ω => centEnv γ (h n) a ω ^ 2 * mEnv (h n) ρ ω) (gridCube (d := d) (h n) 0) :=
    integrableOn_gridCube (((continuous_centEnv (hh n) a).pow 2).mul (continuous_mEnv _ _)) _ _
  have hX0 : 0 ≤ Δ n ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 * mEnv (h n) ρ ω :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (mEnv_nonneg _ _ _))
  have hsplit : ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 * mEnv (h n) ρ ω ≤
      δ ^ ρ * (∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2) +
        (∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 * mEnv (h n) 1 ω ^ 2) / δ ^ 2 := by
    have e : ∫ ω in gridCube (d := d) (h n) 0, (δ ^ ρ * centEnv γ (h n) a ω ^ 2 +
        centEnv γ (h n) a ω ^ 2 * mEnv (h n) 1 ω ^ 2 / δ ^ 2) =
        δ ^ ρ * (∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2) +
        (∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 * mEnv (h n) 1 ω ^ 2) / δ ^ 2 := by
      rw [integral_add (hint1.const_mul _) (hint2.div_const _), integral_const_mul, integral_div]
    rw [← e]
    refine setIntegral_mono hint3 ((hint1.const_mul _).add (hint2.div_const _)) fun ω => ?_
    have := mEnv_le_split (h := h n) hρ.le hδ0 ω
    have hM := sq_nonneg (centEnv γ (h n) a ω)
    calc centEnv γ (h n) a ω ^ 2 * mEnv (h n) ρ ω
        ≤ centEnv γ (h n) a ω ^ 2 * (δ ^ ρ + mEnv (h n) 1 ω ^ 2 / δ ^ 2) := mul_le_mul_of_nonneg_left this hM
      _ = _ := by ring
  have hYn : Δ n ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 * mEnv (h n) 1 ω ^ 2 <
      ε / 2 * δ ^ 2 := by
    have h0 : 0 ≤ Δ n ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 * mEnv (h n) 1 ω ^ 2 :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rwa [abs_of_nonneg h0] at hY
  rw [abs_of_nonneg hX0]
  have hD2 := sq_nonneg (Δ n)
  have hCn := hC n
  calc Δ n ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 * mEnv (h n) ρ ω
      ≤ Δ n ^ 2 * (δ ^ ρ * (∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2) +
        (∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 * mEnv (h n) 1 ω ^ 2) / δ ^ 2) :=
        mul_le_mul_of_nonneg_left hsplit hD2
    _ = δ ^ ρ * (Δ n ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2) +
        (Δ n ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 * mEnv (h n) 1 ω ^ 2) / δ ^ 2 := by
        ring
    _ < x * (C + 1) + ε / 2 := by
        have hδ2 : 0 < δ ^ 2 := by positivity
        have t1 : δ ^ ρ * (Δ n ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2) ≤ x * (C + 1) :=
          mul_le_mul hδρ (hCn.trans (by linarith)) (mul_nonneg hD2 (integral_nonneg fun ω => sq_nonneg _))
            hx0.le
        have t2 : (Δ n ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 * mEnv (h n) 1 ω ^ 2) /
            δ ^ 2 < ε / 2 := by rw [div_lt_iff₀ hδ2]; exact hYn
        linarith
    _ = ε := by rw [hx]; field_simp; ring

section nuis

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **The Whittle half of `thm:nuislan`(a) in centred coordinates**: `Δ_h(η₀){J_h(η*) - J_h(η₀)}Δ_h(η₀) → 0`,
from Assumption H and the first part of Assumption G at `η₀`. -/
theorem AssHS.whittle_eta_sub_tendsto (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (htend : Tendsto h atTop (𝓝 0)) {Dd : Set E} (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {ηs : P3Vec r} (hηs : ηs ∈ H) :
    Tendsto (fun n => P3norm (centDelta Dd (L η0) x₀ h n)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n -
        p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n))
      atTop (𝓝 0) := by
  set cD := (volume (closure Dd)).toReal / (2 * π) ^ d with hcDdef
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hF0 := hH.F η0 hH.η0_mem
  have hFs := hH.F ηs hηs
  have hγ : ∀ j, 0 ≤ γ j := fun j => (hF0.order j).1
  obtain ⟨CG, hCG⟩ := hG0
  have hΔpos := centDelta_pos hF0 hd hh hh1 hDd0 ⟨CG, hCG⟩
  have hES := fun a => centEnv_gridEnvSys_of_assF hF0 hd hh hh1 htend hΔpos hcD (fun n a => rfl) hCG a
  have hρ : 0 < γ' := lt_of_le_of_lt (by positivity) hH.γ'_gt
  have hT := fun a => tendsto_Delta_sq_int_env_mEnv hh a (hES a) hρ
  obtain ⟨K1, hK1, hb1⟩ := hH.centSym_sub_le hU hx₀ hηs
  obtain ⟨Ks, hKs, hbs⟩ := centSym_bounds (d := d) (γ := γ) (hH.E ηs hηs) hFs hU hx₀ (hH.logScale ηs hηs)
  obtain ⟨K0, hK0, hb0⟩ := centSym_bounds (d := d) (γ := γ) (hH.E η0 hH.η0_mem) hF0 hU hx₀ (hH.logScale η0 hH.η0_mem)
  set K2 := Ks + K0
  have hK2 : 0 ≤ K2 := by positivity
  set Δ := centDelta Dd (L η0) x₀ h
  set Ss := fun n a => centSym (L ηs) x₀ (h n) a
  set S0 := fun n a => centSym (L η0) x₀ (h n) a
  have hmS : ∀ (S : ℕ → Fin (p + 2) → (Fin d → ℝ) → ℝ) (K : ℝ), 0 ≤ K → (∀ n a, Measurable (S n a)) →
      (∀ n a ω, |S n a ω| ≤ K * centEnv γ (h n) a ω) →
      ∀ n a, MemLp (S n a) 2 (volume.restrict (gridCube (d := d) (h n) 0)) := by
    intro S K hK hm hb n a
    obtain ⟨B, hB⟩ := centEnv_bdd (d := d) hγ (hh n) (hh1 n)
    exact memLp_two_gridCube_of_bound (hm n a) fun ω => (hb n a ω).trans (mul_le_mul_of_nonneg_left (hB a ω) hK)
  have hms := hmS Ss Ks hKs (fun n a => measurable_centSym hFs hU hx₀ _ a)
    (fun n a ω => (hbs (h n) (hh n) (hh1 n) a ω).1)
  have hm0 := hmS S0 K0 hK0 (fun n a => measurable_centSym hF0 hU hx₀ _ a)
    (fun n a ω => (hb0 (h n) (hh n) (hh1 n) a ω).1)
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  show Tendsto (fun n => P3norm (Δ n) (p3JmatS h Ss cD n - p3JmatS h S0 cD n) a b) atTop (𝓝 0)
  -- bound by `(cD/2)K₁K₂(X_a + X_b)`
  set X := fun (n : ℕ) (c : Fin (p + 2)) => Δ n c ^ 2 *
    ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) c ω ^ 2 * mEnv (h n) γ' ω
  have hlim : Tendsto (fun n => cD / 2 * (K1 * K2) * (X n a + X n b)) atTop (𝓝 0) := by
    have := ((hT a).add (hT b)).const_mul (cD / 2 * (K1 * K2))
    simpa using this
  refine squeeze_zero_norm (fun n => ?_) hlim
  rw [P3norm_apply, Matrix.sub_apply]
  simp only [p3JmatS, Matrix.of_apply]
  have hiS : Integrable (fun ω => Ss n a ω * Ss n b ω) (volume.restrict (gridCube (d := d) (h n) 0)) :=
    (hms n a).integrable_mul (hms n b)
  have hi0 : Integrable (fun ω => S0 n a ω * S0 n b ω) (volume.restrict (gridCube (d := d) (h n) 0)) :=
    (hm0 n a).integrable_mul (hm0 n b)
  have e : Δ n a * (cD / 2 * (∫ ω in gridCube (d := d) (h n) 0, Ss n a ω * Ss n b ω) -
      cD / 2 * ∫ ω in gridCube (d := d) (h n) 0, S0 n a ω * S0 n b ω) * Δ n b =
      cD / 2 * ∫ ω in gridCube (d := d) (h n) 0,
        Δ n a * Δ n b * (Ss n a ω * Ss n b ω - S0 n a ω * S0 n b ω) := by
    rw [integral_const_mul, integral_sub hiS hi0]; ring
  rw [e, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ cD / 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hΔa := (hΔpos n a).le
  have hΔb := (hΔpos n b).le
  have hint : ∀ c, IntegrableOn (fun ω => centEnv γ (h n) c ω ^ 2 * mEnv (h n) γ' ω) (gridCube (d := d) (h n) 0) :=
    fun c => integrableOn_gridCube (((continuous_centEnv (hh n) c).pow 2).mul (continuous_mEnv _ _)) _ _
  have ebound : K1 * K2 * (X n a + X n b) = ∫ ω in gridCube (d := d) (h n) 0,
      K1 * K2 * (Δ n a ^ 2 * (centEnv γ (h n) a ω ^ 2 * mEnv (h n) γ' ω) +
        Δ n b ^ 2 * (centEnv γ (h n) b ω ^ 2 * mEnv (h n) γ' ω)) := by
    rw [integral_const_mul, integral_add ((hint a).const_mul _) ((hint b).const_mul _), integral_const_mul,
      integral_const_mul]
  rw [ebound]
  refine norm_integral_le_of_norm_le ((((hint a).const_mul _).add ((hint b).const_mul _)).const_mul _)
    (Eventually.of_forall fun ω => ?_)
  -- pointwise
  have d1 := hb1 (h n) (hh n) (hh1 n) a ω
  have d2 := hb1 (h n) (hh n) (hh1 n) b ω
  have s1 := (hbs (h n) (hh n) (hh1 n) b ω).1
  have s0 := (hb0 (h n) (hh n) (hh1 n) a ω).1
  have hMa := centEnv_nonneg (γ := γ) (h n) a ω
  have hMb := centEnv_nonneg (γ := γ) (h n) b ω
  have hm := mEnv_nonneg (d := d) (h n) γ' ω
  have s1' : |Ss n b ω| ≤ K2 * centEnv γ (h n) b ω := s1.trans (by gcongr; linarith)
  have s0' : |S0 n a ω| ≤ K2 * centEnv γ (h n) a ω := s0.trans (by gcongr; linarith)
  have hsplit : Ss n a ω * Ss n b ω - S0 n a ω * S0 n b ω =
      (Ss n a ω - S0 n a ω) * Ss n b ω + S0 n a ω * (Ss n b ω - S0 n b ω) := by ring
  have hpt : |Ss n a ω * Ss n b ω - S0 n a ω * S0 n b ω| ≤
      2 * (K1 * K2) * (centEnv γ (h n) a ω * centEnv γ (h n) b ω * mEnv (h n) γ' ω) := by
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 : |Ss n a ω - S0 n a ω| * |Ss n b ω| ≤
        (K1 * centEnv γ (h n) a ω * mEnv (h n) γ' ω) * (K2 * centEnv γ (h n) b ω) :=
      mul_le_mul d1 s1' (abs_nonneg _) (by positivity)
    have t2 : |S0 n a ω| * |Ss n b ω - S0 n b ω| ≤
        (K2 * centEnv γ (h n) a ω) * (K1 * centEnv γ (h n) b ω * mEnv (h n) γ' ω) :=
      mul_le_mul s0' d2 (abs_nonneg _) (by positivity)
    nlinarith
  have hamgm : Δ n a * Δ n b * (centEnv γ (h n) a ω * centEnv γ (h n) b ω) ≤
      (Δ n a ^ 2 * centEnv γ (h n) a ω ^ 2 + Δ n b ^ 2 * centEnv γ (h n) b ω ^ 2) / 2 := by
    nlinarith [sq_nonneg (Δ n a * centEnv γ (h n) a ω - Δ n b * centEnv γ (h n) b ω)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hΔa hΔb)]
  have hKK : 0 ≤ K1 * K2 := by positivity
  calc Δ n a * Δ n b * |Ss n a ω * Ss n b ω - S0 n a ω * S0 n b ω|
      ≤ Δ n a * Δ n b * (2 * (K1 * K2) * (centEnv γ (h n) a ω * centEnv γ (h n) b ω * mEnv (h n) γ' ω)) :=
        mul_le_mul_of_nonneg_left hpt (mul_nonneg hΔa hΔb)
    _ = 2 * (K1 * K2) * mEnv (h n) γ' ω * (Δ n a * Δ n b * (centEnv γ (h n) a ω * centEnv γ (h n) b ω)) := by
        ring
    _ ≤ 2 * (K1 * K2) * mEnv (h n) γ' ω *
        ((Δ n a ^ 2 * centEnv γ (h n) a ω ^ 2 + Δ n b ^ 2 * centEnv γ (h n) b ω ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hamgm (by positivity)
    _ = _ := by ring

/-- `centDelta = J^{-1/2}`, so `centDelta² · J = 1`. -/
lemma centDelta_sq_mul {L0 : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {h : ℕ → ℝ} {Dd : Set E} (n : ℕ)
    (a : Fin (p + 2))
    (hJ : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
      ∫ ω in gridCube (d := d) (h n) 0, centSym L0 x₀ (h n) a ω * centSym L0 x₀ (h n) a ω) :
    centDelta Dd L0 x₀ h n a * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
      ∫ ω in gridCube (d := d) (h n) 0, centSym L0 x₀ (h n) a ω * centSym L0 x₀ (h n) a ω) *
      centDelta Dd L0 x₀ h n a = 1 := by
  set J := (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
      ∫ ω in gridCube (d := d) (h n) 0, centSym L0 x₀ (h n) a ω * centSym L0 x₀ (h n) a ω
  show J ^ (-(1 : ℝ) / 2) * J * J ^ (-(1 : ℝ) / 2) = 1
  have e : J ^ (-(1 : ℝ) / 2) * J ^ (-(1 : ℝ) / 2) = J⁻¹ := by
    rw [← Real.rpow_add hJ]; norm_num; exact Real.rpow_neg_one J
  calc J ^ (-(1 : ℝ) / 2) * J * J ^ (-(1 : ℝ) / 2) = (J ^ (-(1 : ℝ) / 2) * J ^ (-(1 : ℝ) / 2)) * J := by ring
    _ = 1 := by rw [e, inv_mul_cancel₀ hJ.ne']

/-- **`lem:pc-norm` and Assumption G at `η*` from Assumption G at `η₀`** (see the module docstring):
(i) the first part of G at `η*` (every stage, given `hJpos`), (ii) `Δ_h(η*)J_h(η*)Δ_h(η*) → Γ`,
(iii) `Δ_h(η*)/Δ_h(η₀) → 1`. -/
theorem AssHS.assG_eta_of_eta0 (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (htend : Tendsto h atTop (𝓝 0)) {Dd : Set E} (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG20 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hJpos : ∀ n a, 0 < (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω) :
    (∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω)) ∧
    Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ) ∧
    ∀ a, Tendsto (fun n => centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) atTop (𝓝 1) := by
  set cD := (volume (closure Dd)).toReal / (2 * π) ^ d with hcDdef
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hF0 := hH.F η0 hH.η0_mem
  have hγ : ∀ j, 0 ≤ γ j := fun j => (hF0.order j).1
  obtain ⟨CG, hCG⟩ := hG0
  set J0 := fun n a => cD / 2 * ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω *
    centSym (L η0) x₀ (h n) a ω
  set Js := fun n a => cD / 2 * ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω *
    centSym (L ηs) x₀ (h n) a ω
  have hJ0 : ∀ n a, 0 < J0 n a := fun n a => centJ_pos hγ hd (hh n) (hh1 n) hcD a (hCG n a)
  set Δ0 := centDelta Dd (L η0) x₀ h
  set Δs := centDelta Dd (L ηs) x₀ h
  have hΔ0 : ∀ n a, 0 < Δ0 n a := centDelta_pos hF0 hd hh hh1 hDd0 ⟨CG, hCG⟩
  have hΔs : ∀ n a, 0 < Δs n a := fun n a => Real.rpow_pos_of_pos (hJpos n a) _
  -- `X = Δ₀J*Δ₀ → Γ`
  have hW := hH.whittle_eta_sub_tendsto hU hx₀ hd hh hh1 htend hDd0 ⟨CG, hCG⟩ hηs
  have hX : Tendsto (fun n => P3norm (Δ0 n) (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) cD n)) atTop (𝓝 Γ) := by
    have := hW.add hG20
    rw [zero_add] at this
    refine this.congr fun n => ?_
    rw [P3norm_sub, sub_add_cancel]
  have hent : ∀ (f : ℕ → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ) (M : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ),
      Tendsto f atTop (𝓝 M) → ∀ a b, Tendsto (fun n => f n a b) atTop (𝓝 (M a b)) := fun f M hf a b =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hf a) b
  -- `Γ_aa = 1`
  have hΓ1 : ∀ a, Γ a a = 1 := by
    intro a
    have t := hent _ _ hG20 a a
    have e : ∀ n, P3norm (fun a => Δ0 n a) (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) cD n) a a = 1 :=
      fun n => by rw [P3norm_apply]; exact centDelta_sq_mul n a (hJ0 n a)
    simp only [e] at t
    exact (tendsto_nhds_unique t tendsto_const_nhds)
  -- `J*_aa/J⁰_aa → 1`
  have hq : ∀ a, Tendsto (fun n => Js n a / J0 n a) atTop (𝓝 1) := by
    intro a
    have t := hent _ _ hX a a
    rw [hΓ1 a] at t
    refine t.congr fun n => ?_
    rw [P3norm_apply]
    have e1 := centDelta_sq_mul (L0 := L η0) (x₀ := x₀) (h := h) (Dd := Dd) n a (hJ0 n a)
    change Δ0 n a * J0 n a * Δ0 n a = 1 at e1
    show Δ0 n a * Js n a * Δ0 n a = Js n a / J0 n a
    have h0 := (hJ0 n a).ne'
    rw [eq_div_iff h0]
    calc Δ0 n a * Js n a * Δ0 n a * J0 n a = Js n a * (Δ0 n a * J0 n a * Δ0 n a) := by ring
      _ = Js n a := by rw [e1, mul_one]
  -- (iii)
  have hr : ∀ a, Tendsto (fun n => Δs n a / Δ0 n a) atTop (𝓝 1) := by
    intro a
    have t := (hq a).rpow_const (p := -(1 : ℝ) / 2) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at t
    refine t.congr fun n => ?_
    show (Js n a / J0 n a) ^ (-(1 : ℝ) / 2) = Js n a ^ (-(1 : ℝ) / 2) / J0 n a ^ (-(1 : ℝ) / 2)
    exact Real.div_rpow (hJpos n a).le (hJ0 n a).le _
  refine ⟨?_, ?_, hr⟩
  · -- (i)
    have hev : ∀ᶠ n in atTop, ∀ a, (1 : ℝ) / 2 ≤ Js n a / J0 n a := eventually_all.2 fun a =>
      (hq a).eventually (le_mem_nhds (by norm_num))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    set C0 := max CG 0
    set Cf := ∑ n ∈ Finset.range N, ∑ a, (∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2) / Js n a
    have hterm : ∀ n a, 0 ≤ (∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2) / Js n a := fun n a =>
      div_nonneg (integral_nonneg fun ω => sq_nonneg _) (hJpos n a).le
    have hCf : 0 ≤ Cf := Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun a _ => hterm n a
    refine ⟨2 * C0 + Cf, fun n a => ?_⟩
    have hJs : 0 < Js n a := hJpos n a
    change ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤ (2 * C0 + Cf) * Js n a
    rcases le_or_gt N n with hn | hn
    · have hq2 := hN n hn a
      have h0 := hJ0 n a
      have hJle : J0 n a ≤ 2 * Js n a := by
        rw [le_div_iff₀ h0] at hq2; linarith
      have hC0 : 0 ≤ C0 := le_max_right _ _
      calc ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤ CG * J0 n a := hCG n a
        _ ≤ C0 * J0 n a := mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le
        _ ≤ C0 * (2 * Js n a) := mul_le_mul_of_nonneg_left hJle hC0
        _ ≤ (2 * C0 + Cf) * Js n a := by nlinarith
    · have hle : (∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2) / Js n a ≤ Cf :=
        (Finset.single_le_sum (fun a _ => hterm n a) (Finset.mem_univ a)).trans
          (Finset.single_le_sum (f := fun n => ∑ a, (∫ ω in gridCube (d := d) (h n) 0,
            centEnv γ (h n) a ω ^ 2) / Js n a) (fun n _ => Finset.sum_nonneg fun a _ => hterm n a)
            (Finset.mem_range.2 hn))
      rw [div_le_iff₀ hJs] at hle
      have hC0 : 0 ≤ C0 := le_max_right _ _
      have := mul_nonneg (mul_nonneg zero_le_two hC0) hJs.le
      calc _ ≤ Cf * Js n a := hle
        _ ≤ (2 * C0 + Cf) * Js n a := by nlinarith
  · -- (ii)
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have t := ((hr a).mul (hent _ _ hX a b)).mul (hr b)
    rw [one_mul, mul_one] at t
    refine t.congr fun n => ?_
    show Δs n a / Δ0 n a * P3norm (Δ0 n) (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) cD n) a b *
      (Δs n b / Δ0 n b) = P3norm (fun a => Δs n a) (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) cD n) a b
    rw [P3norm_apply, P3norm_apply]
    have h1 := (hΔ0 n a).ne'
    have h2 := (hΔ0 n b).ne'
    field_simp

end nuis

end MLEJets.Bridge

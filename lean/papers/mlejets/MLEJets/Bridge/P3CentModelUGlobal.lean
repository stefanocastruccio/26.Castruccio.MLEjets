import MLEJets.Bridge.P3CentModelULocal

/-!
# `HypGlobalVerif` on the near set for the unclipped centred grid

Paper: `supp/part3.tex`, `lem:pc-local` (on the near set), `lem:pc-symb`(b), `ass:K`(i).

Re-run on `cgMU` (`Θ'ₙ = A_h⁻¹U`) of the near-set global verification of `GridCentNearSymb.lean`; the only change is
that the parameter sets need `Θ' ⊆ U` instead of `Θ' ⊆ U ∩ B(ϑ₀,1)`:

* `centHypF1NearU`, `centHypENearU`, `P3_lem_pc_local_S_CsU`, `centNear_memU`, `centNuisAtomsU`;
* `centHypGlobalVerifU`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

section CentU

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
  (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
  (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ)
  (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
  (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
  (hm : ∀ n, Function.Injective (m n)) {Dd : Set (EuclideanSpace ℝ (Fin d))} (hΔ : ∀ n a, 0 < centDelta Dd L x₀ h n a)
  (Θ : Set (Jet p))
  (A : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N)

/-- **(F1) on the near region `P3near(2, S)` at `H = {η₀}`** for the spectral atoms read on any `L²(C_h)`
representation of the centred model (`lem:pc-local`, (F1), with the range `f_{u,h}/f_{0,h} ∈ [c, C]` of
`centModel_l2Rep_range_K`, `K₀ = 2`; as in `P3_lem_pc_local_S` but on the near set instead of a ball). -/
theorem centHypF1NearU (htend : Tendsto h atTop (𝓝 0)) (hN : ∀ n, 0 < N n)
    (A0 : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N)
    (Dr D2r Me ρ) (S : ℕ → Set (P3Vec (p + 2))) :
    let M := cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ
    let R := M.l2Rep Dr D2r Me ρ
    let P := M.toFoldCov.toCovData.toModel ((A0.withL2Spec R).withL2Local R d M.toFoldCov.toCovData.SigU)
    P.HypF1 (P3near P (iBeta p) (fun n => Real.log (1 / h n)) (2 * 1) S) {η0} := by
  intro M R P
  obtain ⟨c, C, hc, hcC, hr⟩ := centModelU_l2Rep_range_K hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m
    hΔ hh hh1 hm 2 (by norm_num)
  have he : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
  have hrm : ∀ n u η, AEStronglyMeasurable (R.r n u η) (R.ν n) := fun n u η => by
    have h1 : Measurable (M.toFoldCov.F n (WithLp.toLp 2 u) η) :=
      P3FoldModelN.foldE_meas (M.fθ_meas n _ (M.ptS_mem n _)) _
    exact (((h1.comp measurable_fst).div ((M.F_zero_meas n).comp measurable_fst)).sub_const 1).aestronglyMeasurable
  have hLev := (tendsto_log_inv_atTop hh htend).eventually_gt_atTop (max 0 (4 / cmEps d x₀))
  exact hypF1_l2Spec_of_range (D := M.toFoldCov.toCovData) hN A0 R d _ _ hc hcC hrm
    (hLev.mono fun n hn u hu x => by
      have hLpos : 0 < Real.log (1 / h n) := lt_of_le_of_lt (le_max_left _ _) hn
      have hL4 : 4 / cmEps d x₀ < Real.log (1 / h n) := lt_of_le_of_lt (le_max_right _ _) hn
      obtain ⟨-, hβ⟩ := hu
      have hβ' : |centDelta Dd L x₀ h n (iBeta p) * WithLp.ofLp u (iBeta p)| < 2 / Real.log (1 / h n) := by
        rw [mul_one] at hβ; exact hβ
      have h2L : 2 / Real.log (1 / h n) < cmEps d x₀ / 2 := by
        rw [div_lt_iff₀ hLpos]
        rw [div_lt_iff₀ he] at hL4
        linarith
      exact hr n u.ofLp (hβ'.trans h2L) ((lt_div_iff₀ hLpos).1 hβ').le Dr D2r Me ρ _ x)

/-- **(E) on the near region `P3near(2, centU Θ')` at `H = {η₀}`** (`lem:pc-local`, (E), on the near set) for the
`L²(C_h)` representation of the centred model with envelopes `M_a = C_sΔ_aaM^h_a`, `C_s ≥ max(C_b, 1)`, `C_b` the
ratio constant of `centModel_ratio_bounds_K` (`K₀ = 2`); `Θ' ⊆ U ∩ B(ϑ₀,1)`. -/
theorem centHypENearU (htend : Tendsto h atTop (𝓝 0)) {Θ' : Set (Jet p)}
    (hΘ' : Θ' ⊆ U) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs : ℝ, max Cb 1 ≤ Cs → ∀ (ρ : ℕ → EuclideanSpace ℝ (Fin d) × Fin 2 → ℝ)
      (A0 : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N),
      let M := cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ
      let R := M.l2Rep M.DrN (M.D2rN (centD2N L x₀ h))
        (fun n a x => Cs * (centDelta Dd L x₀ h n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x)) ρ
      let P := M.toFoldCov.toCovData.toModel ((A0.withL2Spec R).withL2Local R d M.toFoldCov.toCovData.SigU)
      P.HypE (P3near P (iBeta p) (fun n => Real.log (1 / h n)) (2 * 1) (centU x₀ Θ' h (centDelta Dd L x₀ h)))
        {η0} := by
  obtain ⟨Cb, hCb, hR⟩ := centModelU_ratio_bounds_K hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m hΔ
    hh hh1 hm 2 (by norm_num)
  refine ⟨Cb, hCb, fun Cs hCs ρ A0 => ?_⟩
  intro M R P
  have hCs1 : 1 ≤ Cs := (le_max_right _ _).trans hCs
  have hCbs : Cb ≤ Cs := (le_max_left _ _).trans hCs
  have he : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
  have hLev := (tendsto_log_inv_atTop hh htend).eventually_gt_atTop (max 0 (4 / cmEps d x₀))
  filter_upwards [hLev] with n hn u hu η hη
  rw [Set.mem_singleton_iff.1 hη]
  have hLpos : 0 < Real.log (1 / h n) := lt_of_le_of_lt (le_max_left _ _) hn
  have hL4 : 4 / cmEps d x₀ < Real.log (1 / h n) := lt_of_le_of_lt (le_max_right _ _) hn
  obtain ⟨hvU, hvβ⟩ := hu
  set v : Fin (p + 2) → ℝ := WithLp.ofLp u
  have hvβ' : |centDelta Dd L x₀ h n (iBeta p) * v (iBeta p)| < 2 / Real.log (1 / h n) := by
    rw [mul_one] at hvβ; exact hvβ
  have hβL : |centDelta Dd L x₀ h n (iBeta p) * v (iBeta p)| * Real.log (1 / h n) ≤ 2 :=
    ((lt_div_iff₀ hLpos).1 hvβ').le
  have h2L : 2 / Real.log (1 / h n) < cmEps d x₀ / 2 := by
    rw [div_lt_iff₀ hLpos]
    rw [div_lt_iff₀ he] at hL4
    linarith
  have hmem : M.pt n (WithLp.toLp 2 v) ∈ M.Θ' n := hΘ' hvU
  intro x
  obtain ⟨hb1, hb2⟩ := hR n v hmem (hvβ'.trans h2L) hβL x
  have hE0 : ∀ a, 0 ≤ centDelta Dd L x₀ h n a * centEnv γ (h n) a (WithLp.ofLp x.1) := fun a =>
    mul_nonneg (hΔ n a).le (centEnv_nonneg _ a _)
  refine ⟨centModelU_r_hasFDerivAt hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1 hm
    _ _ ρ n v hmem x, fun a => centModelU_DrN_hasFDerivAt hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m
    hΔ hh hh1 hm n v hmem x a, fun a => ?_, fun a b => ?_⟩
  · refine (hb1 a).trans ?_
    show Cb * (centDelta Dd L x₀ h n a * centEnv γ (h n) a (WithLp.ofLp x.1)) ≤
      Cs * (centDelta Dd L x₀ h n a * centEnv γ (h n) a (WithLp.ofLp x.1))
    exact mul_le_mul_of_nonneg_right hCbs (hE0 a)
  · refine (hb2 a b).trans ?_
    show Cb * ((centDelta Dd L x₀ h n a * centEnv γ (h n) a (WithLp.ofLp x.1)) *
        (centDelta Dd L x₀ h n b * centEnv γ (h n) b (WithLp.ofLp x.1))) ≤
      (Cs * (centDelta Dd L x₀ h n a * centEnv γ (h n) a (WithLp.ofLp x.1))) *
        (Cs * (centDelta Dd L x₀ h n b * centEnv γ (h n) b (WithLp.ofLp x.1)))
    have hab := mul_nonneg (hE0 a) (hE0 b)
    have : Cb ≤ Cs * Cs := hCbs.trans (le_mul_of_one_le_left (by linarith) hCs1)
    nlinarith [mul_le_mul_of_nonneg_right this hab]

/-- **`lem:pc-local`, E–G case, local part with any `C_s ≥ max(C_b,1)`** (as the last clause of
`P3_lem_pc_local_S`, with `centModel_localM_Cs` in place of `centModel_localM_paper`): under `Γₙ → Γ ≻ 0`,
(F2)–(F4), (E) on balls, (F5) and (B) at `η₀` for the atoms read on the `L²(C_h)` representation with envelopes
`M_a = C_sΔ_aaM^h_a` and radius `|ω|_∞` (no noise coordinate). -/
theorem P3_lem_pc_local_S_CsU (hnoise : noise = none) (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0))
    (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • GaussianLean.Poisson.zE (m n j) ∈ Dd)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    (nobs : ℕ → ℝ) {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ} (hΓ : Γ.PosDef) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs : ℝ, max Cb 1 ≤ Cs →
      ∀ A0 : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N,
      let M := cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ
      let R := M.l2Rep M.DrN (M.D2rN (centD2N L x₀ h))
        (fun n a x => Cs * (centDelta Dd L x₀ h n a *
          P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x)) (fun _ x => ‖WithLp.ofLp x.1‖)
      let P := M.toFoldCov.toCovData.toModel ((A0.withL2Spec R).withL2Local R d M.toFoldCov.toCovData.SigU)
      Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) → P.Local nobs ∧ P.HypF5 ∧ P.baseB P.η0 := by
  obtain ⟨CG, hCG⟩ := hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔ hcD (fun n a => rfl) hCG
  obtain ⟨Cb, hCb, hLoc⟩ := centModelU_localM_Cs hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m hΔ hh
    hh1 hm hDd hDd0 hgrid hES
  refine ⟨Cb, hCb, fun Cs hCs A0 => ?_⟩
  intro M R P hΓn
  have hCs1 : 1 ≤ Cs := (le_max_right _ _).trans hCs
  have hMm : ∀ (n : ℕ) (a : Fin (p + 2)), Measurable (fun ω : Fin d → ℝ => centEnv γ (h n) a ω) :=
    fun n a => (continuous_centEnv (hh n) a).measurable
  have hReg : R.Reg := M.l2Rep_reg_env Cs hMm (fun n a ω => centEnv_nonneg _ a ω)
    (fun n a => (centEnv_bdd (fun j => (hF.order j).1) (hh n) (hh1 n)).imp fun B hB ω => hB a ω)
  obtain ⟨c0, C0, hc0, -, hb⟩ := hE.bounds
  obtain ⟨Aω, hAω, hg⟩ := hasFDerivAt_f0 hF
  have hf0 : ∀ n, M.fθ n M.ϑ0 = fun ω => Real.exp (L x₀ ω) := fun n => by
    funext ω
    show Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω) = _
    rw [cent_ofJet]
  obtain ⟨C₀, hC₀, hchr⟩ := M.l2Rep_chrW_bounded hf0 hc0 (s := 2 * x₀.2.2)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).1)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).2) (by linarith [hE.decay])
    hDd hDd0 hgrid hAω (fun η => (hg η).1) (fun η => (hg η).2.2)
  have hof : Measurable fun x : EuclideanSpace ℝ (Fin d) × Fin 2 => WithLp.ofLp x.1 :=
    (WithLp.measurable_ofLp _ _).comp measurable_fst
  have h5 : R.HF5 (C₀ * max (2 * 2 ^ d) 1) d := R.hF5_of_chrW hC₀ d (fun n => hof.norm)
    (Eventually.of_forall fun n x => hchr _ _ _ _ n x)
    (Eventually.of_forall fun n A hA => M.l2Rep_vol_norm _ _ _ n (zero_le_one.trans hA))
  have hW : R.WhitensCov M.toFoldCov.toCovData.SigU M.sqrtW :=
    P3FoldCov.l2Rep_whitens (hpos := M.F_zero_pos) (hmeas := M.F_zero_meas) (hW := M.sqrtW_unit)
      (hWW := M.sqrtW_mul)
  have hMm' : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n) := fun n a =>
    (measurable_const.mul (measurable_const.mul
      ((hMm n a).comp ((WithLp.measurable_ofLp _ _).comp measurable_fst)))).aestronglyMeasurable
  exact P3CovData.l2Local_of_localM (A0.withL2Spec R) rfl hnoise hW (hLoc Cs hCs _) hReg hMm' h5 nobs hΓ hΓn

/-- On `P3near(2, centU Θ')` (`Θ' ⊆ U ∩ B(ϑ₀,1)`), for small `h`: `ϑ₀ + Δₙu ∈ Θ'ₙ` (the domain of `centModel`) and
`|Δ_ββu_β|log(1/h) ≤ 2`. Any atoms. -/
lemma centNear_memU (htend : Tendsto h atTop (𝓝 0)) {Θ' : Set (Jet p)}
    (hΘ' : Θ' ⊆ U)
    (A1 : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N) :
    ∀ᶠ n in atTop, ∀ u ∈ P3near ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel
        A1) (iBeta p) (fun n => Real.log (1 / h n)) (2 * 1) (centU x₀ Θ' h (centDelta Dd L x₀ h)) n,
      (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).pt n u ∈
        (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).Θ' n ∧
      |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| * Real.log (1 / h n) ≤ 2 := by
  set M := cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ
  have he : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
  have hLev := (tendsto_log_inv_atTop hh htend).eventually_gt_atTop (max 0 (4 / cmEps d x₀))
  filter_upwards [hLev] with n hn u hu
  have hLpos : 0 < Real.log (1 / h n) := lt_of_le_of_lt (le_max_left _ _) hn
  have hL4 : 4 / cmEps d x₀ < Real.log (1 / h n) := lt_of_le_of_lt (le_max_right _ _) hn
  obtain ⟨hvU, hvβ⟩ := hu
  have hvβ' : |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| < 2 / Real.log (1 / h n) := by
    rw [mul_one] at hvβ; exact hvβ
  have h2L : 2 / Real.log (1 / h n) < cmEps d x₀ / 2 := by
    rw [div_lt_iff₀ hLpos]
    rw [div_lt_iff₀ he] at hL4
    linarith
  exact ⟨hΘ' hvU, ((lt_div_iff₀ hLpos).1 hvβ').le⟩

/-- **The nuisance atoms of the centred grid** (no nuisance: the region of (N) is `η = η₀`, `ϑ₀ + Δₙu ∈ Θ'ₙ`,
`|Δ_ββu_β|log(1/h) ≤ 2`, where `r_u` is `C²` in `u` with the bounds of `lem:pc-symb`(b)). -/
def centNuisAtomsU (A0 : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N) :
    P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N :=
  { A0 with
    nuis1 := fun n u η => η = η0 ∧ (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).pt n u ∈
        (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).Θ' n ∧
      |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| * Real.log (1 / h n) ≤ 2
    nuis2 := fun n u η => η = η0 ∧ (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).pt n u ∈
        (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).Θ' n ∧
      |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| * Real.log (1 / h n) ≤ 2 }

/-- **The global verification on the near set for the centred grid** (`HypGlobalVerif` on `P3near(2, centU Θ')`
at `H = {η₀}`; `lem:pc-local` on the near set): (F1) (`centHypF1Near`), (F2) and (B) (`P3_lem_pc_local_S_Cs`,
under `Γₙ → Γ ≻ 0`), (E) (`centHypENear`), (N) (the region of `centNuisAtoms`, `centNear_mem`), for the atoms read
on the `L²(C_h)` representation with envelopes `M_a = C_sΔ_aaM^h_a`, any `C_s ≥ max(C_b,1)`. Hypotheses besides
the paper's: `Θ' ⊆ U ∩ B(ϑ₀,1)`, no noise coordinate. -/
theorem centHypGlobalVerifU (hnoise : noise = none) (hN : ∀ n, 0 < N n) (hd : 1 ≤ d)
    (htend : Tendsto h atTop (𝓝 0))
    (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • GaussianLean.Poisson.zE (m n j) ∈ Dd)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    {Θ' : Set (Jet p)} (hΘ' : Θ' ⊆ U)
    (nobs : ℕ → ℝ) {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ} (hΓ : Γ.PosDef) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs : ℝ, max Cb 1 ≤ Cs →
      ∀ A0 : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N,
      let M := cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ
      let R := M.l2Rep M.DrN (M.D2rN (centD2N L x₀ h))
        (fun n a x => Cs * (centDelta Dd L x₀ h n a *
          P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x)) (fun _ x => ‖WithLp.ofLp x.1‖)
      let A := ((centNuisAtomsU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ A0).withL2Spec R).withL2Local R d
        M.toFoldCov.toCovData.SigU
      let P := M.toFoldCov.toCovData.toModel A
      Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) →
        (centGridU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Θ A).HypGlobalVerif nobs
          (P3near P (iBeta p) (fun n => Real.log (1 / h n)) (2 * 1) (centU x₀ Θ' h (centDelta Dd L x₀ h))) {η0} := by
  obtain ⟨Cb1, hCb1, hLoc⟩ := P3_lem_pc_local_S_CsU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ hnoise hd htend
    hDd hDd0 hgrid hG nobs hΓ
  obtain ⟨Cb2, hCb2, hEn⟩ := centHypENearU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ htend hΘ'
  refine ⟨max Cb1 Cb2, le_max_of_le_left hCb1, fun Cs hCs A0 => ?_⟩
  intro M R A P hΓn _ _
  have hCs1 : max Cb1 1 ≤ Cs := le_trans (max_le_max (le_max_left _ _) le_rfl) hCs
  have hCs2 : max Cb2 1 ≤ Cs := le_trans (max_le_max (le_max_right _ _) le_rfl) hCs
  obtain ⟨hL, -, hB⟩ := hLoc Cs hCs1 (centNuisAtomsU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ A0) hΓn
  refine ⟨centHypF1NearU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ htend hN
      (centNuisAtomsU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ A0) _ _ _ _ _,
    hL.1, hEn Cs hCs2 _ (centNuisAtomsU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ A0), ?_,
    fun η hη => by rw [Set.mem_singleton_iff.1 hη]; exact hB⟩
  filter_upwards [centNear_memU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ htend hΘ' A] with n hn u hu η hη
  rw [Set.mem_singleton_iff.1 hη]
  exact ⟨⟨rfl, hn u hu⟩, ⟨rfl, hn u hu⟩⟩

end CentU

end MLEJets.Bridge

import MLEJets.GaussianMorrey
import MLEJets.Bridge.MorreyWithinCond
import MLEJets.AffineParam

/-!
# Step 2 of (d) with derivatives within cubes of `𝒰ₙ × Hc` (Morrey route, local form)

`LkTailMatD1` (`MLEJets.GaussianMorrey`) asks for **global** first partials of the chaos matrix, through a
parametrization `φ` of the nuisance, on all of `ℝ^{q+r}` for every `n`; the paper's hypotheses only give regularity on
`𝒰ₙ × H` for large `n` (and `Nₙ(u,η) = E(I+E)⁻¹` is pinned down by the model), so that form is not derivable from them.
This file gives the local form, in the format of `LkSupMatCondWithin`: the nuisance ranges over a convex compact
`Hc ⊇ H₁` with nonempty interior (Haar measure `ν`, no parametrization), the chaos matrix is `C¹` **within** each
cylinder `Kⱼ = (cⱼ + [-½,½]^q) × Hc` (`AsymptoticStats.MatC1On`), eventually in `n`, and the tail condition is on the
moments over the `Kⱼ` (paper, proof of (d), Step 2: `lem:lk-sup` with `K = P × H`).

## Main results

* `measure_exists_whitenedQuad_within_le`: the **non-asymptotic** Morrey–Markov bound for a whitened Gaussian chaos
  field `C¹` within a convex `K`: `P(∃ w ∈ K, t ≤ |F(y,w)|) ≤ A_K (∫_K mom + ∫_K ∑ᵢ mom(∂ᵢ)) / t^s`.
* `cubeMomW`, `LkTailMatCondWithin`, `far_chaos_le_within`: the local condition ⇒ the far-region chaos bound (the
  conclusion of `far_chaos_le_D1`).
* `LkTailMatWithin`, `lkFarChaos_of_lkTailMatWithin`: for every admissible `H₁` ⇒ `LkFarChaos` (hence `LkRate`,
  `LkD2` via `lkRate_of_cov_far`, `lkD2_of_cov_far`).
* `tail_of_hs_growth`: Hilbert–Schmidt growth bounds and a lattice tail ⇒ the tail field of `LkTailMatCondWithin`.
* `CovData.comp_wh_base`, `CovData.comp_chaosMat`: the chaos matrix of the reparametrized data `C.comp ψ p₀`.
* `LkTailHS`, `lkFarChaos_of_lkTailHS`, `lkRate_lkD2_of_paperHyps_tailHS`: Step 2 in Hilbert–Schmidt growth form **in
  the affine hull of `H`** (through an affine parametrization `ψ(p) = Lp + η₀` of `H` by `ℝ^{r_H}`, `r_H = 0`
  allowed; `MLEJets.AffineParam`) ⇒ `LkFarChaos` (the bound for `C.comp ψ 0` on `H₁' ⊆ ℝ^{r_H}` is the bound for `C`
  on `ψ(H₁') ⊇ H₁`) ⇒ `LkRate`, `LkD2`. `LkTailHS` is derived from the paper's hypotheses in
  `MLEJets.DeriveTailHS` (`lkTailHS_of_paperHyps`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set Function
open AsymptoticStats (chaosMom dirMat MatC1On whMomConst basisConst)
open scoped ENNReal

section NonAsymptotic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] {k : ℕ}

/-- The constant of the non-asymptotic Morrey–Markov bound for whitened chaos fields on a set of measure `V`,
diameter `≤ d`, basis constant `C_b`: `2^{s-1} V⁻¹ whMomConst s · max(1, (ds/(s-k))^s C_b^s |ι|^{s-1})`. -/
noncomputable def morreyChaosConst (V : ℝ≥0∞) (d s kE Cb : ℝ) (card : ℕ) : ℝ≥0∞ :=
  2 ^ (s - 1) * V⁻¹ * whMomConst s *
    (1 + ENNReal.ofReal (d * (s / (s - kE))) ^ s * ENNReal.ofReal Cb ^ s * (card : ℝ≥0∞) ^ (s - 1))

/-- **Non-asymptotic Morrey–Markov bound for a whitened chaos field `C¹` within a convex set.** Let `y ~ N(0,Σ)`,
`BΣBᵀ = I`, `K ⊆ E` convex measurable with `0 < μ K < ∞` and diameter `≤ d`, and
`F(y,w) = ½((By)ᵀM(w)(By) - tr M(w)) + c(w)` with `(M, c)` `MatC1On K`. Then for `s > max 1 (dim E)`, `t > 0`:
`P(∃ w ∈ K, t ≤ |F(y,w)|) ≤ A (∫_K chaosMom s M c + ∫_K ∑ᵢ chaosMom s (∂_{bᵢ}M) (∂_{bᵢ}c)) / t^s`. -/
theorem measure_exists_whitenedQuad_within_le (bE : Module.Basis ι ℝ E)
    {Sg B : Matrix (Fin k) (Fin k) ℝ} (hSg : Sg.PosSemidef) (hB : B * Sg * Bᵀ = 1)
    {M : E → Matrix (Fin k) (Fin k) ℝ} {M' : E → Fin k → Fin k → E →L[ℝ] ℝ}
    {c : E → ℝ} {c' : E → E →L[ℝ] ℝ} {K : Set E} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hK0 : μ K ≠ 0) (hKt : μ K ≠ ⊤) {d : ℝ} (hd : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ d)
    (hreg : MatC1On K M M' c c') {s : ℝ} (hs1 : 1 < s) (hsk : (Module.finrank ℝ E : ℝ) < s) {t : ℝ} (ht : 0 < t) :
    multivariateGaussian 0 Sg {y | ∃ w ∈ K, t ≤ |(1 / 2) * (quadForm (Bᵀ * M w * B) y - (M w).trace) + c w|} ≤
      morreyChaosConst (μ K) d s (Module.finrank ℝ E) (basisConst bE) (Fintype.card ι) *
        ((∫⁻ w in K, chaosMom s (M w) (c w) ∂μ) +
          ∫⁻ w in K, ∑ i, chaosMom s (dirMat (M' w) (bE i)) (c' w (bE i)) ∂μ) / ENNReal.ofReal t ^ s := by
  classical
  have hs1' : 1 ≤ s := hs1.le
  set Mt : E → Matrix (Fin k) (Fin k) ℝ := fun w => if w ∈ K then M w else 0 with hMt
  set ct : E → ℝ := fun w => if w ∈ K then c w else 0 with hct
  set Mdt : ι → E → Matrix (Fin k) (Fin k) ℝ := fun i w => if w ∈ K then dirMat (M' w) (bE i) else 0 with hMdt
  set cdt : ι → E → ℝ := fun i w => if w ∈ K then c' w (bE i) else 0 with hcdt
  set X : EuclideanSpace ℝ (Fin k) → E → ℝ := fun y w =>
    (1 / 2) * (quadForm (Bᵀ * Mt w * B) y - (Mt w).trace) + ct w with hXdef
  set coef : EuclideanSpace ℝ (Fin k) → Fin k → Fin k → ℝ := fun y a b =>
    (1 / 2) * ((B *ᵥ y.ofLp) a * (B *ᵥ y.ofLp) b - if a = b then 1 else 0) with hcoef
  set D : EuclideanSpace ℝ (Fin k) → E → E →L[ℝ] ℝ := fun y w =>
    (∑ a, ∑ b, coef y a b • M' w a b) + c' w with hDdef
  set Db : EuclideanSpace ℝ (Fin k) → E → ℝ≥0∞ := fun y w => ENNReal.ofReal (basisConst bE) *
    ∑ i, ‖(1 / 2) * (quadForm (Bᵀ * Mdt i w * B) y - (Mdt i w).trace) + cdt i w‖ₑ with hDbdef
  have hXK : ∀ y, ∀ w ∈ K, X y w = (1 / 2) * (quadForm (Bᵀ * M w * B) y - (M w).trace) + c w := by
    intro y w hw; simp only [X, Mt, ct, hw, ↓reduceIte]
  have hXsum : ∀ y, ∀ w ∈ K, X y w = (∑ a, ∑ b, coef y a b * M w a b) + c w := by
    intro y w hw; rw [hXK y w hw, AsymptoticStats.half_quadForm_sub_trace_eq]
  have hDdir : ∀ y w i, w ∈ K → D y w (bE i) =
      (1 / 2) * (quadForm (Bᵀ * Mdt i w * B) y - (Mdt i w).trace) + cdt i w := by
    intro y w i hw
    simp only [Mdt, cdt, hw, ↓reduceIte]
    rw [AsymptoticStats.half_quadForm_sub_trace_eq]
    simp [D, coef, dirMat]
  have hX : ∀ y, ∀ w ∈ K, HasFDerivWithinAt (X y) (D y w) K w := by
    intro y w hw
    have hf : HasFDerivWithinAt (fun w => (∑ a, ∑ b, coef y a b * M w a b) + c w) (D y w) K w :=
      (HasFDerivWithinAt.fun_sum fun a _ => HasFDerivWithinAt.fun_sum fun b _ =>
        (hreg.deriv_mat a b w hw).const_mul (coef y a b)).add (hreg.deriv_const w hw)
    exact hf.congr (fun w' hw' => hXsum y w' hw') (hXsum y w hw)
  have hD : ∀ y, ContinuousOn (D y) K := fun y =>
    (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
      (hreg.cont_mat a b).const_smul (coef y a b)).add hreg.cont_const
  have hDb : ∀ y, ∀ w ∈ K, ‖D y w‖ₑ ≤ Db y w := by
    intro y w hw
    refine (AsymptoticStats.enorm_le_basisConst_mul_sum bE _).trans (le_of_eq ?_)
    simp only [Db]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hDdir y w i hw]
  have hXm : Measurable (uncurry X) := by
    refine AsymptoticStats.measurable_whitenedQuad_param (M := Mt) (c := ct) (fun a b => ?_) ?_ B
    · have : (fun w => Mt w a b) = fun w => if w ∈ K then M w a b else 0 := by
        funext w; by_cases hw : w ∈ K <;> simp [Mt, hw]
      rw [this]
      exact AsymptoticStats.measurable_ite_of_continuousOn
        (fun w hw => (hreg.deriv_mat a b w hw).continuousWithinAt) hKm
    · exact AsymptoticStats.measurable_ite_of_continuousOn
        (fun w hw => (hreg.deriv_const w hw).continuousWithinAt) hKm
  have hDbm : Measurable (uncurry Db) := by
    refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _
    refine (AsymptoticStats.measurable_whitenedQuad_param (M := Mdt i) (c := cdt i) (fun a b => ?_) ?_ B).eNorm
    · have : (fun w => Mdt i w a b) = fun w => if w ∈ K then M' w a b (bE i) else 0 := by
        funext w; by_cases hw : w ∈ K <;> simp [Mdt, dirMat, hw]
      rw [this]
      exact AsymptoticStats.measurable_ite_of_continuousOn ((hreg.cont_mat a b).clm_apply continuousOn_const) hKm
    · exact AsymptoticStats.measurable_ite_of_continuousOn (hreg.cont_const.clm_apply continuousOn_const) hKm
  have h0' : ∫⁻ w in K, ∫⁻ y, ‖X y w‖ₑ ^ s ∂multivariateGaussian 0 Sg ∂μ ≤
      whMomConst s * ∫⁻ w in K, chaosMom s (M w) (c w) ∂μ := by
    rw [← lintegral_const_mul' _ _ (AsymptoticStats.whMomConst_ne_top hs1')]
    refine setLIntegral_mono' hKm fun w hw => ?_
    have hrw : ∀ y, X y w = (1 / 2) * (quadForm (Bᵀ * M w * B) y - (M w).trace) + c w := fun y => hXK y w hw
    simp only [hrw]
    exact AsymptoticStats.lintegral_enorm_whitenedQuad_rpow_le hSg hB (hreg.symm w hw) _ hs1'
  set Cst : ℝ≥0∞ := ENNReal.ofReal (basisConst bE) ^ s * ((Fintype.card ι : ℝ≥0∞) ^ (s - 1) * whMomConst s)
  have h1' : ∫⁻ w in K, ∫⁻ y, Db y w ^ s ∂multivariateGaussian 0 Sg ∂μ ≤
      Cst * ∫⁻ w in K, ∑ i, chaosMom s (dirMat (M' w) (bE i)) (c' w (bE i)) ∂μ := by
    have hCst : Cst ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _))
          (AsymptoticStats.whMomConst_ne_top hs1'))
    rw [← lintegral_const_mul' _ _ hCst]
    refine setLIntegral_mono' hKm fun w hw => ?_
    have hrw : ∀ y, Db y w ^ s = ENNReal.ofReal (basisConst bE) ^ s * (∑ i,
        ‖(1 / 2) * (quadForm (Bᵀ * dirMat (M' w) (bE i) * B) y - (dirMat (M' w) (bE i)).trace) +
          c' w (bE i)‖ₑ) ^ s := fun y => by
      simp only [Db, Mdt, cdt, hw, ↓reduceIte]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
    simp only [hrw]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)]
    calc _ ≤ ENNReal.ofReal (basisConst bE) ^ s * ((Fintype.card ι : ℝ≥0∞) ^ (s - 1) * whMomConst s *
          ∑ i, chaosMom s (dirMat (M' w) (bE i)) (c' w (bE i))) := by
          gcongr
          exact AsymptoticStats.lintegral_sum_enorm_whitenedQuad_rpow_le hSg hB
            (fun i => hreg.dirMat_symm hw (bE i)) _ hs1'
      _ = _ := by simp only [Cst]; ring
  have hmain := AsymptoticStats.measure_exists_le_morrey_within μ (P := multivariateGaussian 0 Sg) hK hKm hK0 hKt
    (fun y => hX y) hD hDb hXm hDbm hd hs1 hsk ht
  refine (measure_mono fun y hy => ?_).trans (hmain.trans ?_)
  · obtain ⟨w, hw, h⟩ := hy
    exact ⟨w, hw, by rw [hXK y w hw]; exact h⟩
  set I0 := ∫⁻ w in K, chaosMom s (M w) (c w) ∂μ
  set I1 := ∫⁻ w in K, ∑ i, chaosMom s (dirMat (M' w) (bE i)) (c' w (bE i)) ∂μ
  set cK := ENNReal.ofReal (d * (s / (s - Module.finrank ℝ E))) ^ s
  refine ENNReal.div_le_div_right ?_ _
  calc 2 ^ (s - 1) * (μ K)⁻¹ * (∫⁻ y in K, ∫⁻ ω, ‖X ω y‖ₑ ^ s ∂multivariateGaussian 0 Sg ∂μ +
        cK * ∫⁻ y in K, ∫⁻ ω, Db ω y ^ s ∂multivariateGaussian 0 Sg ∂μ)
      ≤ 2 ^ (s - 1) * (μ K)⁻¹ * (whMomConst s * I0 + cK * (Cst * I1)) := by gcongr
    _ ≤ morreyChaosConst (μ K) d s (Module.finrank ℝ E) (basisConst bE) (Fintype.card ι) * (I0 + I1) := by
        simp only [morreyChaosConst, Cst]
        have e : 2 ^ (s - 1) * (μ K)⁻¹ * (whMomConst s * I0 + cK * (ENNReal.ofReal (basisConst bE) ^ s *
            ((Fintype.card ι : ℝ≥0∞) ^ (s - 1) * whMomConst s) * I1)) =
            2 ^ (s - 1) * (μ K)⁻¹ * whMomConst s * (I0 + cK * ENNReal.ofReal (basisConst bE) ^ s *
              (Fintype.card ι : ℝ≥0∞) ^ (s - 1) * I1) := by ring
        rw [e, mul_assoc (2 ^ (s - 1) * (μ K)⁻¹ * whMomConst s)]
        refine mul_le_mul_right ?_ _
        calc I0 + cK * ENNReal.ofReal (basisConst bE) ^ s * (Fintype.card ι : ℝ≥0∞) ^ (s - 1) * I1
            ≤ (1 + cK * ENNReal.ofReal (basisConst bE) ^ s * (Fintype.card ι : ℝ≥0∞) ^ (s - 1)) * I0 +
              (1 + cK * ENNReal.ofReal (basisConst bE) ^ s * (Fintype.card ι : ℝ≥0∞) ^ (s - 1)) * I1 := by
              gcongr
              · exact le_mul_of_one_le_left zero_le le_self_add
              · exact le_add_self
          _ = _ := by rw [mul_add]

end NonAsymptotic

section Tail

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N]

/-- The cylinder `(a + [-½,½]^q) × Hc`. -/
noncomputable abbrev cyl (a : Fin q → ℝ) (Hc : Set N) : Set ((Fin q → ℝ) × N) :=
  AsymptoticStats.box (fun i => a i - 1 / 2) 1 ×ˢ Hc

/-- `‖u - a‖ ≤ ½` (sup norm) puts `u` in the unit box centred at `a`. -/
lemma mem_box_of_norm_sub_le {a u : Fin q → ℝ} (h : ‖u - a‖ ≤ 1 / 2) :
    u ∈ AsymptoticStats.box (fun i => a i - 1 / 2) 1 := by
  intro i _
  have hi := (norm_le_pi_norm (u - a) i).trans h
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at hi
  constructor <;> linarith [hi.1, hi.2]

/-- **Geometry of the cylinders**: convex, measurable, `μ = ν(Hc)` (positive, finite), diameter `≤ max 1 D_H`
(uniform in the centre). -/
lemma cyl_props (ν : Measure N) [ν.IsAddHaarMeasure] {Hc : Set N} (hHc : Convex ℝ Hc) (hHk : IsCompact Hc)
    (hHi : (interior Hc).Nonempty) :
    ∃ d : ℝ, ∀ a : Fin q → ℝ, Convex ℝ (cyl a Hc) ∧ MeasurableSet (cyl a Hc) ∧
      ((volume : Measure (Fin q → ℝ)).prod ν) (cyl a Hc) = ν Hc ∧ ν Hc ≠ 0 ∧ ν Hc ≠ ⊤ ∧
      ∀ x ∈ cyl a Hc, ∀ y ∈ cyl a Hc, ‖y - x‖ ≤ d := by
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hHk.isBounded
  refine ⟨max 1 D, fun a => ⟨(AsymptoticStats.convex_box _ _).prod hHc,
    (AsymptoticStats.measurableSet_box _ _).prod hHk.isClosed.measurableSet, ?_,
    (Measure.measure_pos_of_nonempty_interior ν hHi).ne', hHk.measure_lt_top.ne, fun x hx y hy => ?_⟩⟩
  · rw [Measure.prod_prod, AsymptoticStats.volume_box]; simp
  · rw [Prod.norm_def]
    refine max_le_max ?_ ?_
    · exact AsymptoticStats.norm_sub_le_of_mem_box zero_le_one hx.1 hy.1
    · rw [Prod.snd_sub, ← dist_eq_norm]; exact hD hy.2 hx.2

/-- **Cylinder moment** of the chaos matrix and of its directional derivatives along `bE`:
`∫_{(a+[-½,½]^q) × Hc} ((2 tr N²)^{s/2} + ∑ᵢ (2 tr (∂_{bᵢ}N)²)^{s/2}) d(volume ⊗ ν)`. -/
noncomputable def cylMom (C : CovData m q N) (ν : Measure N) {ι : Type*} [Fintype ι]
    (bE : Module.Basis ι ℝ ((Fin q → ℝ) × N)) (Hc : Set N) (s : ℝ) (n : ℕ)
    (Np' : (Fin q → ℝ) × N → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ) (a : Fin q → ℝ) : ℝ≥0∞ :=
  ∫⁻ w in cyl a Hc, (chaosMom s (C.chaosMat n w.1 w.2) 0 +
    ∑ i, chaosMom s (dirMat (Np' w) (bE i)) 0) ∂((volume : Measure (Fin q → ℝ)).prod ν)

/-- **The matrix condition of Step 2, local form** (the input of `lem:lk-sup` on `P × H`, paper's proof of (d)
Step 2): a convex compact `Hc ⊇ H₁` with nonempty interior; eventually in `n`, `Uₙ` is covered by the unit cubes
`cⱼ + [-½,½]^q` and the chaos matrix `(u,η) ↦ Nₙ(u,η)` is `C¹` within every cylinder `(cⱼ + [-½,½]^q) × Hc` with
derivative `Np' n` (`MatC1On`, symmetric); for one `s > max 1 (q + dim N)`,
`∑_{j : ‖cⱼ‖ ≥ T} cylMom / ‖cⱼ‖^{2s}` is small for large `T`, uniformly in large `n`. -/
structure LkTailMatCondWithin (C : CovData m q N) (U : ℕ → Set (Fin q → ℝ)) (H₁ : Set N) (ν : Measure N)
    {ι : Type*} [Fintype ι] (bE : Module.Basis ι ℝ ((Fin q → ℝ) × N)) (Hc : Set N) (s : ℝ)
    (ctr : ℕ → ℕ → Fin q → ℝ)
    (Np' : ∀ n, (Fin q → ℝ) × N → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ) : Prop where
  /-- `H₁ ⊆ Hc`. -/
  cover_H : H₁ ⊆ Hc
  /-- `Hc` is convex. -/
  convex : Convex ℝ Hc
  /-- `Hc` is compact. -/
  compact : IsCompact Hc
  /-- `Hc` has nonempty interior. -/
  interior_nonempty : (interior Hc).Nonempty
  /-- eventually, every `u ∈ Uₙ` lies in some cube `cⱼ + [-½,½]^q`. -/
  cover_U : ∀ᶠ n in atTop, ∀ u ∈ U n, ∃ j, ‖u - ctr n j‖ ≤ 1 / 2
  /-- eventually, `C¹` within every cylinder. -/
  reg : ∀ᶠ n in atTop, ∀ j, MatC1On (cyl (ctr n j) Hc) (fun w => C.chaosMat n w.1 w.2) (Np' n) (fun _ => 0)
    (fun _ => 0)
  /-- `s > 1`. -/
  one_lt : 1 < s
  /-- `s > q + dim N` (Morrey). -/
  dim_lt : ((q + Module.finrank ℝ N : ℕ) : ℝ) < s
  /-- the summed tail of the cylinder moments against `‖cⱼ‖^{2s}` is small, uniformly in large `n`. -/
  tail : ∀ ε > (0 : ℝ≥0∞), ∃ T : ℝ, ∀ᶠ n in atTop,
    ∑' j, (if T ≤ ‖ctr n j‖ then
      cylMom C ν bE Hc s n (Np' n) (ctr n j) / ENNReal.ofReal (‖ctr n j‖ ^ 2) ^ s else 0) ≤ ε

/-- **The chaos part is small against `c‖u‖²` on the far region, local form** (the conclusion of `far_chaos_le_D1`):
under `LkTailMatCondWithin`, for every `c > 0`, `ε > 0` there is `T` with, eventually,
`P₀(∃ u ∈ Uₙ, ‖u‖ > T, ∃ η ∈ H₁, c‖u‖² ≤ |½((By)ᵀNₙ(u,η)(By) - tr Nₙ(u,η))|) ≤ ε`. -/
theorem far_chaos_le_within {C : CovData m q N} {U : ℕ → Set (Fin q → ℝ)} {H₁ : Set N} {ν : Measure N}
    [ν.IsAddHaarMeasure] {ι : Type*} [Fintype ι] {bE : Module.Basis ι ℝ ((Fin q → ℝ) × N)} {Hc : Set N} {s : ℝ}
    {ctr : ℕ → ℕ → Fin q → ℝ}
    {Np' : ∀ n, (Fin q → ℝ) × N → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ}
    (h : LkTailMatCondWithin C U H₁ ν bE Hc s ctr Np') {c : ℝ} (hc : 0 < c) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ᶠ n in atTop, multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ U n, T < ‖u‖ ∧ ∃ η ∈ H₁,
      c * ‖u‖ ^ 2 ≤ |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
        (C.chaosMat n u η).trace)|} ≤ ε := by
  have hp0 : 0 < s := by linarith [h.one_lt]
  obtain ⟨d, hgeo⟩ := cyl_props (q := q) ν h.convex h.compact h.interior_nonempty
  have hν0 := (hgeo 0).2.2.2.1
  have hνt := (hgeo 0).2.2.2.2.1
  have hsk : (Module.finrank ℝ ((Fin q → ℝ) × N) : ℝ) < s := by
    rw [AsymptoticStats.finrank_fun_prod]; exact h.dim_lt
  set A : ℝ≥0∞ := morreyChaosConst (ν Hc) d s (Module.finrank ℝ ((Fin q → ℝ) × N)) (basisConst bE)
    (Fintype.card ι) with hA
  have hA_top : A ≠ ⊤ := by
    simp only [hA, morreyChaosConst]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by linarith [h.one_lt]) (by simp)) (ENNReal.inv_ne_top.2 hν0))
      (AsymptoticStats.whMomConst_ne_top h.one_lt.le)) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ?_⟩)
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg (by linarith [h.one_lt]) (ENNReal.natCast_ne_top _))
  set a : ℝ≥0∞ := ENNReal.ofReal (c / 4) ^ s with ha
  have ha0 : a ≠ 0 := by
    simp [ha, ENNReal.rpow_eq_zero_iff, hc, hp0, not_lt.2 hp0.le]
  have ha_top : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  have hk_top : A / a ≠ ⊤ := ENNReal.div_ne_top hA_top ha0
  obtain ⟨T, hT⟩ := h.tail (ε / (A / a)) (ENNReal.div_pos hε.ne' hk_top)
  set T' := max T 1 with hT'
  refine ⟨T' + 1 / 2, ?_⟩
  filter_upwards [hT, h.cover_U, h.reg] with n hn hcov hreg
  set B := C.wh n C.η₀ with hB
  set P := multivariateGaussian 0 (C.Sig n 0 C.η₀) with hPdef
  set E : ℕ → Set (EuclideanSpace ℝ (Fin (m n))) := fun j =>
    {y | T' ≤ ‖ctr n j‖ ∧ ∃ w ∈ cyl (ctr n j) Hc,
      c / 4 * ‖ctr n j‖ ^ 2 ≤ |(1 / 2) * (quadForm (Bᵀ * C.chaosMat n w.1 w.2 * B) y -
        (C.chaosMat n w.1 w.2).trace) + (fun _ => (0 : ℝ)) w|} with hE
  have hsub : {y | ∃ u ∈ U n, T' + 1 / 2 < ‖u‖ ∧ ∃ η ∈ H₁,
      c * ‖u‖ ^ 2 ≤ |(1 / 2) * (quadForm (Bᵀ * C.chaosMat n u η * B) y - (C.chaosMat n u η).trace)|} ⊆
      ⋃ j, E j := by
    rintro y ⟨u, hu, hTu, η, hη, hcu⟩
    obtain ⟨j, hj⟩ := hcov u hu
    have h1 : ‖u‖ - ‖ctr n j‖ ≤ 1 / 2 := (norm_sub_norm_le u (ctr n j)).trans hj
    have h2 : ‖ctr n j‖ - ‖u‖ ≤ 1 / 2 := by
      have := norm_sub_norm_le (ctr n j) u; rw [norm_sub_rev] at this; linarith
    have hT1 : 1 ≤ T' := le_max_right _ _
    refine mem_iUnion.2 ⟨j, by linarith, (u, η), ⟨mem_box_of_norm_sub_le hj, h.cover_H hη⟩, ?_⟩
    simp only [add_zero]
    refine le_trans ?_ hcu
    have hcn : 0 ≤ ‖ctr n j‖ := norm_nonneg _
    have : ‖ctr n j‖ ≤ 2 * ‖u‖ := by linarith
    calc c / 4 * ‖ctr n j‖ ^ 2 ≤ c / 4 * (2 * ‖u‖) ^ 2 := by gcongr
      _ = c * ‖u‖ ^ 2 := by ring
  have hEj : ∀ j, P (E j) ≤ (if T ≤ ‖ctr n j‖ then
      A / a * (cylMom C ν bE Hc s n (Np' n) (ctr n j) / ENNReal.ofReal (‖ctr n j‖ ^ 2) ^ s) else 0) := by
    intro j
    by_cases hj : T' ≤ ‖ctr n j‖
    · have hTj : T ≤ ‖ctr n j‖ := (le_max_left _ _).trans hj
      simp only [hTj, ↓reduceIte]
      have hc1 : 1 ≤ ‖ctr n j‖ := (le_max_right _ _).trans hj
      have ht : 0 < c / 4 * ‖ctr n j‖ ^ 2 := by positivity
      set b : ℝ≥0∞ := ENNReal.ofReal (‖ctr n j‖ ^ 2) ^ s with hb
      obtain ⟨hKc, hKm, hKμ, -, -, hKd⟩ := hgeo (ctr n j)
      have hMorrey := measure_exists_whitenedQuad_within_le ((volume : Measure (Fin q → ℝ)).prod ν) bE
        (C.Sig_pd n 0 C.η₀).posSemidef (C.wh_whiten n C.η₀) hKc hKm (by rw [hKμ]; exact hν0)
        (by rw [hKμ]; exact hνt) hKd (hreg j) h.one_lt hsk ht
      rw [hKμ] at hMorrey
      have hJ : (∫⁻ w in cyl (ctr n j) Hc, chaosMom s (C.chaosMat n w.1 w.2) 0
            ∂((volume : Measure (Fin q → ℝ)).prod ν)) +
          ∫⁻ w in cyl (ctr n j) Hc, ∑ i, chaosMom s (dirMat (Np' n w) (bE i))
            ((fun _ => (0 : ((Fin q → ℝ) × N) →L[ℝ] ℝ)) w (bE i)) ∂((volume : Measure (Fin q → ℝ)).prod ν) ≤
          cylMom C ν bE Hc s n (Np' n) (ctr n j) := by
        rw [cylMom]
        simpa using le_lintegral_add (μ := ((volume : Measure (Fin q → ℝ)).prod ν).restrict (cyl (ctr n j) Hc))
          (fun w => chaosMom s (C.chaosMat n w.1 w.2) 0) (fun w => ∑ i, chaosMom s (dirMat (Np' n w) (bE i)) 0)
      calc P (E j) ≤ _ := measure_mono fun y hy => hy.2
        _ ≤ _ := hMorrey
        _ ≤ A * cylMom C ν bE Hc s n (Np' n) (ctr n j) / ENNReal.ofReal (c / 4 * ‖ctr n j‖ ^ 2) ^ s := by
            gcongr
        _ = A * cylMom C ν bE Hc s n (Np' n) (ctr n j) / (a * b) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        _ = A / a * (cylMom C ν bE Hc s n (Np' n) (ctr n j) / b) :=
            ENNReal.mul_div_mul_comm (Or.inl ha0) (Or.inl ha_top)
    · have : E j = ∅ := by
        ext y; simp only [hE, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h'; exact absurd h' hj
      rw [this, measure_empty]; exact zero_le
  calc P {y | ∃ u ∈ U n, T' + 1 / 2 < ‖u‖ ∧ ∃ η ∈ H₁,
        c * ‖u‖ ^ 2 ≤ |(1 / 2) * (quadForm (Bᵀ * C.chaosMat n u η * B) y - (C.chaosMat n u η).trace)|}
      ≤ ∑' j, P (E j) := (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' j, A / a * (if T ≤ ‖ctr n j‖ then
          cylMom C ν bE Hc s n (Np' n) (ctr n j) / ENNReal.ofReal (‖ctr n j‖ ^ 2) ^ s else 0) := by
        refine CompleteLattice.summable.tsum_le_tsum (fun j => (hEj j).trans ?_) CompleteLattice.summable
        split_ifs <;> simp
    _ = A / a * ∑' j, (if T ≤ ‖ctr n j‖ then
          cylMom C ν bE Hc s n (Np' n) (ctr n j) / ENNReal.ofReal (‖ctr n j‖ ^ 2) ^ s else 0) :=
        ENNReal.tsum_mul_left
    _ ≤ A / a * (ε / (A / a)) := by gcongr
    _ ≤ ε := ENNReal.mul_div_le

/-- **Step 2 matrix condition, local form, for every admissible `H₁`** (replaces `LkTailMatD1`): under `AllHyp`, a
Haar measure `ν` on `N`, a basis `bE`, a convex compact `Hc ⊇ H₁`, `s`, cube centres and derivative fields satisfying
`LkTailMatCondWithin`. -/
def LkTailMatWithin {d : ℕ} (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d)
    (C : CovData m q N) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
    ∃ (ν : Measure N) (_ : ν.IsAddHaarMeasure)
      (bE : Module.Basis (Fin (q + Module.finrank ℝ N)) ℝ ((Fin q → ℝ) × N)) (Hc : Set N) (s : ℝ)
      (ctr : ℕ → ℕ → Fin q → ℝ)
      (Np' : ∀ n, (Fin q → ℝ) × N → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ),
      LkTailMatCondWithin C U H₁ ν bE Hc s ctr Np'

variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N} {d : ℕ}

/-- The local condition gives the far-region bound (`far_chaos_le_within`). -/
theorem lkFarChaos_of_lkTailMatWithin {R : Rep q N d} (h : LkTailMatWithin X R C) : LkFarChaos X R C := by
  intro U 𝒰 H H₁ hAll c hc ε hε
  obtain ⟨ν, hν, bE, Hc, s, ctr, Np', hcond⟩ := h U 𝒰 H H₁ hAll
  exact far_chaos_le_within hcond hc hε

/-- **`LkRate` from the paper's hypotheses and `LkTailMatWithin`** (replaces `lkRate_of_paperHyps_D1`). -/
theorem lkRate_of_paperHyps_within (hX : IsCovExper X C) {F : FinRep q N m}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (h0 : PaperHyp0 C F V) {R : Rep q N d} (hM : RepMatches X R C F)
    (hkl : LkKLMat X R C) (htail : LkTailMatWithin X R C) : LkRate X R :=
  lkRate_of_paperHyps_far hX h0 hM hkl (lkFarChaos_of_lkTailMatWithin htail)

/-- **`LkD2` from the paper's hypotheses and `LkTailMatWithin`** (replaces `lkD2_of_paperHyps_D1`). -/
theorem lkD2_of_paperHyps_within (hX : IsCovExper X C) {F : FinRep q N m}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (h0 : PaperHyp0 C F V) {R : Rep q N d} (hM : RepMatches X R C F)
    (hA : AllMatches X R C F) (htail : LkTailMatWithin X R C) : LkD2 X R :=
  lkD2_of_paperHyps_far hX h0 hM hA (lkFarChaos_of_lkTailMatWithin htail)

/-- `chaosMom s M 0 ≤ (√(2L))^s` if `tr M² ≤ L`, `s > 0`. -/
lemma chaosMom_zero_le {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {s L : ℝ} (hs : 0 < s) (h : (M * M).trace ≤ L) :
    chaosMom s M 0 ≤ ENNReal.ofReal (Real.sqrt (2 * L)) ^ s := by
  simp only [chaosMom, eNorm_zero, ENNReal.zero_rpow_of_pos hs, add_zero]
  gcongr

omit [FiniteDimensional ℝ N] [BorelSpace N] in
/-- **Tail condition from Hilbert–Schmidt growth bounds and a lattice tail** (paper, proof of (d) Step 2: kernels of
`𝒱`, `∇𝒱` with Hilbert–Schmidt norms `≤ C(1+|u|)`, `≤ C`, and `∑_{|u_P| ≥ T}|u_P|^{-s} ≤ CT^{q-s}`): if eventually, on
every cylinder, `tr N² ≤ C_g(1+‖u‖)²` and `tr (∂_{bᵢ}N)² ≤ C_g`, and the centres satisfy
`∑_{‖cⱼ‖ ≥ T} ‖cⱼ‖^{-s} → 0` as `T → ∞` uniformly in large `n`, then the tail field of `LkTailMatCondWithin` holds. -/
theorem tail_of_hs_growth {C : CovData m q N} {ν : Measure N} {ι : Type*} [Fintype ι]
    {bE : Module.Basis ι ℝ ((Fin q → ℝ) × N)} [SFinite ν] {Hc : Set N} (hνt : ν Hc ≠ ⊤) {s : ℝ} (hs : 0 < s)
    {ctr : ℕ → ℕ → Fin q → ℝ}
    {Np' : ∀ n, (Fin q → ℝ) × N → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ} {Cg : ℝ}
    (hg : ∀ᶠ n in atTop, ∀ j, ∀ w ∈ cyl (ctr n j) Hc,
      (C.chaosMat n w.1 w.2 * C.chaosMat n w.1 w.2).trace ≤ Cg * (1 + ‖w.1‖) ^ 2 ∧
      ∀ i, (dirMat (Np' n w) (bE i) * dirMat (Np' n w) (bE i)).trace ≤ Cg)
    (hlat : ∀ ε > (0 : ℝ≥0∞), ∃ T : ℝ, 1 ≤ T ∧ ∀ᶠ n in atTop,
      ∑' j, (if T ≤ ‖ctr n j‖ then (ENNReal.ofReal ‖ctr n j‖ ^ s)⁻¹ else 0) ≤ ε) :
    ∀ ε > (0 : ℝ≥0∞), ∃ T : ℝ, ∀ᶠ n in atTop,
      ∑' j, (if T ≤ ‖ctr n j‖ then
        cylMom C ν bE Hc s n (Np' n) (ctr n j) / ENNReal.ofReal (‖ctr n j‖ ^ 2) ^ s else 0) ≤ ε := by
  set K0 : ℝ≥0∞ := (1 + Fintype.card ι) * ENNReal.ofReal (Real.sqrt (18 * |Cg|)) ^ s with hK0
  set Kt : ℝ≥0∞ := ν Hc * K0 with hKt
  have hKt_top : Kt ≠ ⊤ := ENNReal.mul_ne_top hνt (ENNReal.mul_ne_top (by simp)
    (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top))
  intro ε hε
  have hKpos : 0 < ε / Kt := ENNReal.div_pos hε.ne' hKt_top
  obtain ⟨T, hT1, hT⟩ := hlat (ε / Kt) hKpos
  refine ⟨T, ?_⟩
  filter_upwards [hT, hg] with n hn hgn
  have hterm : ∀ j, (if T ≤ ‖ctr n j‖ then
      cylMom C ν bE Hc s n (Np' n) (ctr n j) / ENNReal.ofReal (‖ctr n j‖ ^ 2) ^ s else 0) ≤
      Kt * (if T ≤ ‖ctr n j‖ then (ENNReal.ofReal ‖ctr n j‖ ^ s)⁻¹ else 0) := by
    intro j
    split_ifs with hj
    · set x := ‖ctr n j‖ with hx
      have hx1 : 1 ≤ x := hT1.trans hj
      set G : ℝ≥0∞ := ENNReal.ofReal x ^ s with hG
      have hG0 : G ≠ 0 := by
        simp [hG, ENNReal.rpow_eq_zero_iff, hs, not_lt.2 hs.le]; linarith
      have hGt : G ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top
      have hpt : ∀ w ∈ cyl (ctr n j) Hc, chaosMom s (C.chaosMat n w.1 w.2) 0 +
          ∑ i, chaosMom s (dirMat (Np' n w) (bE i)) 0 ≤ K0 * G := by
        intro w hw
        have hw1 : ‖w.1‖ ≤ x + 1 / 2 := by
          have hb := hw.1
          have hd' : ‖w.1 - ctr n j‖ ≤ 1 / 2 := by
            refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
            have hi := hb i (Set.mem_univ i)
            rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
            constructor <;> linarith [hi.1, hi.2]
          have hins := norm_le_insert' w.1 (ctr n j)
          linarith
        have hb : ∀ L : ℝ, L ≤ 9 * |Cg| * x ^ 2 →
            ENNReal.ofReal (Real.sqrt (2 * L)) ^ s ≤ ENNReal.ofReal (Real.sqrt (18 * |Cg|)) ^ s * G := by
          intro L hL
          rw [hG, ← ENNReal.mul_rpow_of_nonneg _ _ hs.le, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
          gcongr
          rw [show Real.sqrt (18 * |Cg|) * x = Real.sqrt (18 * |Cg| * x ^ 2) by
            rw [Real.sqrt_mul' _ (sq_nonneg x), Real.sqrt_sq (by linarith)]]
          exact Real.sqrt_le_sqrt (by linarith)
        have h0 := (hgn j w hw).1
        have hm : chaosMom s (C.chaosMat n w.1 w.2) 0 ≤ ENNReal.ofReal (Real.sqrt (18 * |Cg|)) ^ s * G := by
          have h1 : Cg * (1 + ‖w.1‖) ^ 2 ≤ |Cg| * (1 + ‖w.1‖) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
          refine (chaosMom_zero_le hs (h0.trans h1)).trans (hb _ ?_)
          have h2 : (1 + ‖w.1‖) ^ 2 ≤ (3 * x) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith [hw1, hx1]) 2
          nlinarith [abs_nonneg Cg]
        have hd : ∀ i, chaosMom s (dirMat (Np' n w) (bE i)) 0 ≤ ENNReal.ofReal (Real.sqrt (18 * |Cg|)) ^ s * G :=
          fun i => (chaosMom_zero_le hs (((hgn j w hw).2 i).trans (le_abs_self Cg))).trans (hb _ (by
            have hx2 : (1 : ℝ) ≤ x ^ 2 := one_le_pow₀ hx1
            have h3 := mul_le_mul_of_nonneg_left hx2 (abs_nonneg Cg)
            have h4 : 0 ≤ |Cg| * x ^ 2 := by positivity
            calc |Cg| = |Cg| * 1 := (mul_one _).symm
              _ ≤ |Cg| * x ^ 2 := h3
              _ ≤ 9 * |Cg| * x ^ 2 := by linarith))
        calc chaosMom s (C.chaosMat n w.1 w.2) 0 + ∑ i, chaosMom s (dirMat (Np' n w) (bE i)) 0
            ≤ ENNReal.ofReal (Real.sqrt (18 * |Cg|)) ^ s * G +
              ∑ _i : ι, ENNReal.ofReal (Real.sqrt (18 * |Cg|)) ^ s * G := add_le_add hm (Finset.sum_le_sum
                fun i _ => hd i)
          _ = K0 * G := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hK0]; ring
      have hcyl : cylMom C ν bE Hc s n (Np' n) (ctr n j) ≤ Kt * G := by
        calc cylMom C ν bE Hc s n (Np' n) (ctr n j) ≤ ∫⁻ _ in cyl (ctr n j) Hc, K0 * G
              ∂((volume : Measure (Fin q → ℝ)).prod ν) :=
              setLIntegral_mono_ae measurable_const.aemeasurable (Eventually.of_forall fun w hw => hpt w hw)
          _ = Kt * G := by
              rw [setLIntegral_const, Measure.prod_prod, AsymptoticStats.volume_box]
              simp [hKt]; ring
      have hden : ENNReal.ofReal (x ^ 2) ^ s = G * G := by
        rw [hG, ← ENNReal.mul_rpow_of_nonneg _ _ hs.le, ← ENNReal.ofReal_mul (by linarith), sq]
      rw [hden]
      calc cylMom C ν bE Hc s n (Np' n) (ctr n j) / (G * G) ≤ Kt * G / (G * G) := by gcongr
        _ = Kt * G⁻¹ := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hG0) (Or.inl hGt)]
            calc G⁻¹ * G⁻¹ * (Kt * G) = Kt * G⁻¹ * (G * G⁻¹) := by ring
              _ = Kt * G⁻¹ := by rw [ENNReal.mul_inv_cancel hG0 hGt, mul_one]
    · simp
  calc _ ≤ ∑' j, Kt * (if T ≤ ‖ctr n j‖ then (ENNReal.ofReal ‖ctr n j‖ ^ s)⁻¹ else 0) :=
        CompleteLattice.summable.tsum_le_tsum hterm CompleteLattice.summable
    _ = Kt * ∑' j, (if T ≤ ‖ctr n j‖ then (ENNReal.ofReal ‖ctr n j‖ ^ s)⁻¹ else 0) := ENNReal.tsum_mul_left
    _ ≤ Kt * (ε / Kt) := by gcongr
    _ ≤ ε := ENNReal.mul_div_le

/-! ### The chaos matrix in the affine parameter -/

omit [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] in
/-- The whitening at the base point is unchanged by the reparametrization `Σ'(u,p) = Σ(u,ψ p)`, `ψ p₀ = η₀`. -/
lemma CovData.comp_wh_base {P : Type*} (C : CovData m q N) (ψ : P → N) {p₀ : P} (hψ : ψ p₀ = C.η₀) (n : ℕ) :
    (C.comp ψ p₀).wh n (C.comp ψ p₀).η₀ = C.wh n C.η₀ := by
  unfold CovData.wh; simp only [CovData.comp, hψ]

omit [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] in
/-- The chaos matrix in the parameter `p`: `N'ₙ(u,p) = Nₙ(u,ψ p)`. -/
lemma CovData.comp_chaosMat {P : Type*} (C : CovData m q N) (ψ : P → N) {p₀ : P} (hψ : ψ p₀ = C.η₀) (n : ℕ)
    (u : Fin q → ℝ) (p : P) : (C.comp ψ p₀).chaosMat n u p = C.chaosMat n u (ψ p) := by
  unfold CovData.chaosMat CovData.Ef
  rw [C.comp_wh_base ψ hψ]; rfl

/-- **Step 2 in Hilbert–Schmidt growth form, in the affine hull of `H`, for every admissible `H₁`** (the
matrix-level content of the paper's Step 2: `‖N‖_HS ≤ C(1+|u|)`, `‖∂N‖_HS ≤ C` on `𝒰ₙ × H` and the lattice tail).
Under `AllHyp`: an affine parametrization `ψ(p) = L p + η₀` of the nuisance by `ℝ^r` (`r = r_H`, possibly `0`: the
paper's (P) gives a nonempty interior only in the affine hull of `H`, and derivatives in `η` are taken there), a set
`H₁' ⊆ ℝ^r` with `H₁ ⊆ ψ(H₁')`, a convex compact `Hc ⊇ H₁'` with nonempty interior in `ℝ^r`, `s > max 1 (q + r)`,
centres `cⱼ` whose unit cubes cover `Uₙ` (eventually), the chaos matrix of the reparametrized data `C.comp ψ 0`
(`N'(u,p) = N(u,ψ p)`) `C¹` within every cylinder `(cⱼ + [-½,½]^q) × Hc` (eventually), the growth bounds
`tr N'² ≤ C_g(1+‖u‖)²`, `tr (∂ᵢN')² ≤ C_g` along the standard basis of `ℝ^q × ℝ^r` on the cylinders (eventually),
and the lattice tail `∑_{‖cⱼ‖ ≥ T}‖cⱼ‖^{-s} → 0` uniformly in large `n`. **No interior condition on `H` in `N`.** -/
def LkTailHS {d : ℕ} (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d)
    (C : CovData m q N) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
    ∃ (r : ℕ) (L : EuclideanSpace ℝ (Fin r) →L[ℝ] N) (H₁' Hc : Set (EuclideanSpace ℝ (Fin r))) (s : ℝ)
      (ctr : ℕ → ℕ → Fin q → ℝ)
      (Np' : ∀ n, (Fin q → ℝ) × EuclideanSpace ℝ (Fin r) → Fin (m n) → Fin (m n) →
        ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ) (Cg : ℝ),
      H₁ ⊆ (fun p => L p + C.η₀) '' H₁' ∧ H₁' ⊆ Hc ∧ Convex ℝ Hc ∧ IsCompact Hc ∧ (interior Hc).Nonempty ∧
      1 < s ∧ ((q + r : ℕ) : ℝ) < s ∧
      (∀ᶠ n in atTop, ∀ u ∈ U n, ∃ j, ‖u - ctr n j‖ ≤ 1 / 2) ∧
      (∀ᶠ n in atTop, ∀ j, MatC1On (cyl (ctr n j) Hc)
        (fun w => (C.comp (fun p => L p + C.η₀) 0).chaosMat n w.1 w.2) (Np' n) (fun _ => 0) (fun _ => 0)) ∧
      (∀ᶠ n in atTop, ∀ j, ∀ w ∈ cyl (ctr n j) Hc,
        ((C.comp (fun p => L p + C.η₀) 0).chaosMat n w.1 w.2 *
          (C.comp (fun p => L p + C.η₀) 0).chaosMat n w.1 w.2).trace ≤ Cg * (1 + ‖w.1‖) ^ 2 ∧
        ∀ i, (dirMat (Np' n w) (stdBasis q r i) * dirMat (Np' n w) (stdBasis q r i)).trace ≤ Cg) ∧
      (∀ ε > (0 : ℝ≥0∞), ∃ T : ℝ, 1 ≤ T ∧ ∀ᶠ n in atTop,
        ∑' j, (if T ≤ ‖ctr n j‖ then (ENNReal.ofReal ‖ctr n j‖ ^ s)⁻¹ else 0) ≤ ε)

omit [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] in
/-- **`LkTailHS ⇒ LkFarChaos`**: the reparametrized data satisfy `LkTailMatCondWithin` on `H₁'` (`tail_of_hs_growth`,
Lebesgue measure and the standard basis on `ℝ^q × ℝ^r`), so `far_chaos_le_within` bounds the far-region chaos for
`C.comp ψ 0` on `H₁'`; this is the bound for `C` on `ψ(H₁') ⊇ H₁` (same base law, same whitening, `N'(u,p) = N(u,ψ p)`). -/
theorem lkFarChaos_of_lkTailHS {R : Rep q N d} (h : LkTailHS X R C) : LkFarChaos X R C := by
  intro U 𝒰 H H₁ hAll c hc ε hε
  obtain ⟨r, L, H₁', Hc, s, ctr, Np', Cg, hH₁, hH₁c, hcv, hcp, hint, hs1, hsk, hcov, hreg, hg, hlat⟩ :=
    h U 𝒰 H H₁ hAll
  have hψ : (fun p : EuclideanSpace ℝ (Fin r) => L p + C.η₀) 0 = C.η₀ := by simp
  set C' := C.comp (fun p => L p + C.η₀) 0 with hC'
  have hcond : LkTailMatCondWithin C' U H₁' (volume : Measure (EuclideanSpace ℝ (Fin r))) (stdBasis q r) Hc s ctr
      Np' :=
    { cover_H := hH₁c, convex := hcv, compact := hcp, interior_nonempty := hint, cover_U := hcov, reg := hreg,
      one_lt := hs1, dim_lt := by simpa using hsk,
      tail := tail_of_hs_growth hcp.measure_lt_top.ne (by linarith) hg hlat }
  obtain ⟨T, hT⟩ := far_chaos_le_within hcond hc hε
  refine ⟨T, ?_⟩
  filter_upwards [hT] with n hn
  have hS : C'.Sig n 0 C'.η₀ = C.Sig n 0 C.η₀ := by simp only [hC', CovData.comp, hψ]
  rw [hS] at hn
  refine le_trans (measure_mono ?_) hn
  rintro y ⟨u, hu, hTu, η, hη, hcu⟩
  obtain ⟨p, hp, rfl⟩ := hH₁ hη
  refine ⟨u, hu, hTu, p, hp, ?_⟩
  rwa [hC', C.comp_wh_base (fun p => L p + C.η₀) hψ, C.comp_chaosMat (fun p => L p + C.η₀) hψ]

/-- **`LkRate` and `LkD2` from the paper's hypotheses and `LkTailHS`**. -/
theorem lkRate_lkD2_of_paperHyps_tailHS (hX : IsCovExper X C) {F : FinRep q N m}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (h0 : PaperHyp0 C F V) {R : Rep q N d} (hM : RepMatches X R C F)
    (hA : AllMatches X R C F) (htail : LkTailHS X R C) : LkRate X R ∧ LkD2 X R :=
  ⟨lkRate_of_paperHyps_far hX h0 hM (lkKLMat_of_paperHyps hX h0 hM hA) (lkFarChaos_of_lkTailHS htail),
    lkD2_of_paperHyps_far hX h0 hM hA (lkFarChaos_of_lkTailHS htail)⟩

end Tail

end MLEJets.Bridge

import MLEJets.Bridge.P1FieldThmIv
import MLEJets.Bridge.L2TailHS
import GaussianLean.Lattice.FoldSumV

/-!
# Part 1: joint `C¹`, mixed (N) and measurable derivative fields of the `L²` representation

The paper's `ass:score`(a) asks that "`log f` is twice continuously differentiable in the parameters" on `U × H'`.
`P1ScoreFamily` records only the partial derivatives (`d1`, `d2`, `dη`, `dηd`) and their bounds; the joint `C²`
is recorded here as `P1ScoreFamily.JointC2` (`U`, `H'` open, `(ϑ,η) ↦ log f_{ϑ,η}(ω)` `C²` on `U × H'`).

From it, for the `L²` representation `(P.cov K x Δ).l2Rep Wh (P.DrE Δ) (P.D2rE Δ) (envP1 Δ P.m P.Cs)`:

* `Dl`, `D2l`: the first and second joint derivatives; `Dl_inl` (`= Dℓ`), `Dl_inr` (`= Dηℓ`),
  `D2l_single_inr` (`∂_{ϑ_a}∂_η log f = DηDℓ`, symmetry of the second derivative), `norm_Dl_le`;
* `l2Rep_HC1on`: **`HC1on`** (joint differentiation, continuity, measurability, bound);
* `l2Rep_HNmixOn`: **`HNmixOn (wN γ') … LηP`** (`C_b ≤ C_*`);
* `l2Rep_RegDer`: **`RegDer … LηP`** (no `JointC2` needed);
* `l2Rep_HN1on`, `l2Rep_BddOn`, `l2Rep_RegEnv`: (N) first order, bounded symbols, envelopes.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK GaussianLean.L2Compression
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P1ScoreFamily

variable (P : P1ScoreFamily q N d)

/-- **`ass:score`(a), regularity clause**: "`log f` is twice continuously differentiable in the parameters" on the
open set `U × H'`. -/
def JointC2 : Prop :=
  IsOpen P.U ∧ IsOpen P.H' ∧ ∀ ω : E, ContDiffOn ℝ 2 (fun p : (Fin q → ℝ) × N => P.ℓ p.1 p.2 ω) (P.U ×ˢ P.H')

/-- The joint derivative `D_{(ϑ,η)} log f_{ϑ,η}(ω)`. -/
noncomputable def Dl (ω : E) (p : (Fin q → ℝ) × N) : ((Fin q → ℝ) × N) →L[ℝ] ℝ :=
  fderiv ℝ (fun p' : (Fin q → ℝ) × N => P.ℓ p'.1 p'.2 ω) p

/-- The joint second derivative. -/
noncomputable def D2l (ω : E) (p : (Fin q → ℝ) × N) :
    ((Fin q → ℝ) × N) →L[ℝ] ((Fin q → ℝ) × N) →L[ℝ] ℝ :=
  fderiv ℝ (fun p' => P.Dl ω p') p

/-- The chart `(u,η) ↦ (ϑ₀ + Δₙu, η)`. -/
def chP (Δ : ℕ → Fin q → ℝ) (n : ℕ) (w : (Fin q → ℝ) × N) : (Fin q → ℝ) × N :=
  (p3Loc P.θ0 (Δ n) w.1, w.2)

/-- Its derivative. -/
noncomputable def chPL (Δ : ℕ → Fin q → ℝ) (n : ℕ) : ((Fin q → ℝ) × N) →L[ℝ] (Fin q → ℝ) × N :=
  ((diagCLM (Δ n)).comp (ContinuousLinearMap.fst ℝ (Fin q → ℝ) N)).prod (ContinuousLinearMap.snd ℝ (Fin q → ℝ) N)

lemma hasFDerivAt_chP (Δ : ℕ → Fin q → ℝ) (n : ℕ) (w : (Fin q → ℝ) × N) :
    HasFDerivAt (P.chP Δ n) (chPL Δ n) w :=
  ((hasFDerivAt_p3Loc P.θ0 (Δ n) w.1).comp w hasFDerivAt_fst).prodMk hasFDerivAt_snd

lemma continuous_chP (Δ : ℕ → Fin q → ℝ) (n : ℕ) : Continuous (P.chP Δ n) :=
  continuous_iff_continuousAt.2 fun w => (P.hasFDerivAt_chP Δ n w).continuousAt

lemma chPL_single (Δ : ℕ → Fin q → ℝ) (n : ℕ) (b : Fin q) :
    chPL (N := N) Δ n (Pi.single b 1, 0) = Δ n b • ((Pi.single b 1 : Fin q → ℝ), (0 : N)) := by
  ext c
  · simp only [chPL, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', diagCLM_single, Prod.smul_fst]
  · simp [chPL]

/-- `‖Dℓ‖ ≤ qC_ℓ` on `U × H'`. -/
lemma norm_Dℓ_le {θ : Fin q → ℝ} (hθ : θ ∈ P.U) {η : N} (hη : η ∈ P.H') (ω : E) :
    ‖P.Dℓ θ η ω‖ ≤ q * P.Cℓ :=
  norm_clm_le_of_single fun a => (P.b1 θ hθ η hη a ω).trans (by
    simpa using mul_le_mul_of_nonneg_left (wN_le_one (P.γ_nonneg a) ‖ω‖) P.Cℓ_nonneg)

lemma γ'_nonneg : 0 ≤ P.γ' := by
  have := P.γ'_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith

/-- `‖Dηℓ‖ ≤ C_ℓ` on `U × H'`. -/
lemma norm_Dηℓ_le {θ : Fin q → ℝ} (hθ : θ ∈ P.U) {η : N} (hη : η ∈ P.H') (ω : E) :
    ‖P.Dηℓ θ η ω‖ ≤ P.Cℓ :=
  (P.bη θ hθ η hη ω).trans (by
    simpa using mul_le_mul_of_nonneg_left (wN_le_one P.γ'_nonneg ‖ω‖) P.Cℓ_nonneg)

/-- Measurability of `ω ↦ ∂_ηlog f_{ϑ,η}(ω)v`. -/
lemma measurable_Dηℓ_apply {θ : Fin q → ℝ} (hθ : θ ∈ P.U) {η : N} (hη : η ∈ P.H') (v : N) :
    Measurable fun ω => P.Dηℓ θ η ω v :=
  measurable_apply_of_hasFDerivAt (g := fun e ω => P.ℓ θ e ω) (fun ω => P.dη θ hθ η hη ω)
    (Eventually.of_forall fun e => P.meas θ e) v

/-- Measurability of `ω ↦ ∂_ϑlog f_{ϑ,η}(ω)v`. -/
lemma measurable_Dℓ_apply (θ : Fin q → ℝ) (η : N) (v : Fin q → ℝ) :
    Measurable fun ω => P.Dℓ θ η ω v :=
  measurable_apply_of_hasFDerivAt (g := fun t ω => P.ℓ t η ω) (fun ω => P.d1 θ η ω)
    (Eventually.of_forall fun t => P.meas t η) v

section C2

variable {P} (hJ : P.JointC2)
include hJ

lemma isOpen_UH : IsOpen (P.U ×ˢ P.H') := hJ.1.prod hJ.2.1

lemma hasFDerivAt_Dl {p : (Fin q → ℝ) × N} (hp : p ∈ P.U ×ˢ P.H') (ω : E) :
    HasFDerivAt (fun p' : (Fin q → ℝ) × N => P.ℓ p'.1 p'.2 ω) (P.Dl ω p) p :=
  (((hJ.2.2 ω).contDiffAt ((isOpen_UH hJ).mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt

lemma hasFDerivAt_D2l {p : (Fin q → ℝ) × N} (hp : p ∈ P.U ×ˢ P.H') (ω : E) :
    HasFDerivAt (fun p' => P.Dl ω p') (P.D2l ω p) p := by
  have h := (hJ.2.2 ω).contDiffAt ((isOpen_UH hJ).mem_nhds hp)
  exact ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt

lemma continuousOn_Dl (ω : E) : ContinuousOn (fun p => P.Dl ω p) (P.U ×ˢ P.H') :=
  (hJ.2.2 ω).continuousOn_fderiv_of_isOpen (isOpen_UH hJ) (by norm_num)

lemma continuousOn_ℓ (ω : E) :
    ContinuousOn (fun p : (Fin q → ℝ) × N => P.ℓ p.1 p.2 ω) (P.U ×ˢ P.H') :=
  (hJ.2.2 ω).continuousOn

/-- `D log f ∘ inl = Dℓ`. -/
lemma Dl_inl {θ : Fin q → ℝ} {η : N} (hp : (θ, η) ∈ P.U ×ˢ P.H') (ω : E) :
    (P.Dl ω (θ, η)).comp (ContinuousLinearMap.inl ℝ (Fin q → ℝ) N) = P.Dℓ θ η ω :=
  by
    have h := (hasFDerivAt_Dl hJ hp ω).comp θ (hasFDerivAt_prodMk_left θ η)
    exact h.unique (P.d1 θ η ω)

/-- `D log f ∘ inr = Dηℓ`. -/
lemma Dl_inr {θ : Fin q → ℝ} {η : N} (hp : (θ, η) ∈ P.U ×ˢ P.H') (ω : E) :
    (P.Dl ω (θ, η)).comp (ContinuousLinearMap.inr ℝ (Fin q → ℝ) N) = P.Dηℓ θ η ω :=
  ((hasFDerivAt_Dl hJ hp ω).comp η (hasFDerivAt_prodMk_right θ η)).unique (P.dη θ hp.1 η hp.2 ω)

lemma Dl_apply {θ : Fin q → ℝ} {η : N} (hp : (θ, η) ∈ P.U ×ˢ P.H') (ω : E) (v : (Fin q → ℝ) × N) :
    P.Dl ω (θ, η) v = P.Dℓ θ η ω v.1 + P.Dηℓ θ η ω v.2 := by
  rw [← Dl_inl hJ hp ω, ← Dl_inr hJ hp ω, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← map_add]
  congr 1
  ext <;> simp

lemma norm_Dl_le {θ : Fin q → ℝ} {η : N} (hp : (θ, η) ∈ P.U ×ˢ P.H') (ω : E) :
    ‖P.Dl ω (θ, η)‖ ≤ q * P.Cℓ + P.Cℓ := by
  have h0 : 0 ≤ q * P.Cℓ + P.Cℓ := by have := P.Cℓ_nonneg; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun v => ?_
  rw [Dl_apply hJ hp ω v, Real.norm_eq_abs]
  have h1 : |P.Dℓ θ η ω v.1| ≤ q * P.Cℓ * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact ((P.Dℓ θ η ω).le_opNorm v.1).trans (mul_le_mul (P.norm_Dℓ_le hp.1 hp.2 ω) (norm_fst_le v)
      (norm_nonneg _) (by have := P.Cℓ_nonneg; positivity))
  have h2 : |P.Dηℓ θ η ω v.2| ≤ P.Cℓ * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact ((P.Dηℓ θ η ω).le_opNorm v.2).trans (mul_le_mul (P.norm_Dηℓ_le hp.1 hp.2 ω) (norm_snd_le v)
      (norm_nonneg _) P.Cℓ_nonneg)
  calc |P.Dℓ θ η ω v.1 + P.Dηℓ θ η ω v.2| ≤ |P.Dℓ θ η ω v.1| + |P.Dηℓ θ η ω v.2| := abs_add_le _ _
    _ ≤ q * P.Cℓ * ‖v‖ + P.Cℓ * ‖v‖ := add_le_add h1 h2
    _ = (q * P.Cℓ + P.Cℓ) * ‖v‖ := by ring

/-- Measurability of `ω ↦ D log f_p(ω)v`. -/
lemma measurable_Dl_apply {p : (Fin q → ℝ) × N} (hp : p ∈ P.U ×ˢ P.H') (v : (Fin q → ℝ) × N) :
    Measurable fun ω => P.Dl ω p v :=
  measurable_apply_of_hasFDerivAt (g := fun p' ω => P.ℓ p'.1 p'.2 ω) (fun ω => hasFDerivAt_Dl hJ hp ω)
    (Eventually.of_forall fun p' => P.meas p'.1 p'.2) v

/-- `∂_η∂_{ϑ_a}log f = DηDℓ` (the order `D²((0,w),(e_a,0))`). -/
lemma D2l_mixed {θ : Fin q → ℝ} {η : N} (hp : (θ, η) ∈ P.U ×ˢ P.H') (a : Fin q) (ω : E) (w : N) :
    P.D2l ω (θ, η) (0, w) ((Pi.single a 1 : Fin q → ℝ), (0 : N)) = P.DηDℓ a θ η ω w := by
  set v : (Fin q → ℝ) × N := ((Pi.single a 1 : Fin q → ℝ), (0 : N))
  have hφ : HasFDerivAt (fun p' => P.Dl ω p' v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (P.D2l ω (θ, η))) (θ, η) :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (θ, η) (hasFDerivAt_D2l hJ hp ω)
  have h2 := hφ.comp η (hasFDerivAt_prodMk_right θ η)
  have hev : (fun e => P.Dl ω (θ, e) v) =ᶠ[𝓝 η] fun e => P.Dℓ θ e ω (Pi.single a 1) := by
    filter_upwards [hJ.2.1.mem_nhds hp.2] with e he
    rw [Dl_apply hJ (θ := θ) (η := e) ⟨hp.1, he⟩ ω v]
    simp [v]
  have h3 := (P.dηd a θ hp.1 η hp.2 ω).congr_of_eventuallyEq hev
  have := congrArg (fun T => T w) (h2.unique h3)
  simpa using this

/-- Symmetry of `D² log f` on the open `U × H'`. -/
lemma D2l_symm {p : (Fin q → ℝ) × N} (hp : p ∈ P.U ×ˢ P.H') (ω : E) (v w : (Fin q → ℝ) × N) :
    P.D2l ω p v w = P.D2l ω p w v :=
  second_derivative_symmetric_of_eventually (f := fun p' : (Fin q → ℝ) × N => P.ℓ p'.1 p'.2 ω)
    (f' := fun p' => P.Dl ω p')
    (Filter.mem_of_superset ((isOpen_UH hJ).mem_nhds hp) fun _ hy => hasFDerivAt_Dl hJ hy ω)
    (hasFDerivAt_D2l hJ hp ω) v w

/-- `∂_{ϑ_a}∂_η log f = DηDℓ` on `U × H'`. -/
lemma D2l_single_inr {θ : Fin q → ℝ} {η : N} (hp : (θ, η) ∈ P.U ×ˢ P.H') (a : Fin q) (ω : E) :
    (P.D2l ω (θ, η) ((Pi.single a 1 : Fin q → ℝ), (0 : N))).comp
      (ContinuousLinearMap.inr ℝ (Fin q → ℝ) N) = P.DηDℓ a θ η ω := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, D2l_symm hJ hp]
  exact D2l_mixed hJ hp a ω w

end C2


/-! ### The `L²` representation with envelopes `M_a = C_*Δ_am_a` -/

section Rep

variable (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin q → ℝ)

/-- The `L²` representation of the family's data with envelopes `M_a = C_*Δ_am_a`. -/
noncomputable abbrev rep (Wh : (P.cov K x Δ).Whitening) :=
  (P.cov K x Δ).l2Rep Wh (P.DrE Δ) (P.D2rE Δ) (envP1 Δ P.m P.Cs)

lemma rep_r (Wh : (P.cov K x Δ).Whitening) (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin d) × Fin 2) :
    (P.rep K x Δ Wh).r n u η y =
      Real.exp (P.ℓ (P.chP Δ n (u, η)).1 (P.chP Δ n (u, η)).2 y.1) * (Real.exp (P.ℓ P.θ0 P.η0 y.1))⁻¹ - 1 := by
  show Real.exp _ / Real.exp _ - 1 = _
  rw [div_eq_mul_inv]; rfl

/-- `∂_{(u,η)}r_{u,η}(y) = (f/f₀)·D log f ∘ chartL`. -/
noncomputable def DjP (n : ℕ) (w : (Fin q → ℝ) × N) (y : EuclideanSpace ℝ (Fin d) × Fin 2) : ((Fin q → ℝ) × N) →L[ℝ] ℝ :=
  (Real.exp (P.ℓ (P.chP Δ n w).1 (P.chP Δ n w).2 y.1) * (Real.exp (P.ℓ P.θ0 P.η0 y.1))⁻¹) •
    (P.Dl y.1 (P.chP Δ n w)).comp (chPL Δ n)

/-- `∂_ηr_{u,η}(y) = (f/f₀)·∂_η log f`. -/
noncomputable def LηP (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin d) × Fin 2) : N →L[ℝ] ℝ :=
  (Real.exp (P.ℓ (p3Loc P.θ0 (Δ n) u) η y.1) * (Real.exp (P.ℓ P.θ0 P.η0 y.1))⁻¹) •
    P.Dηℓ (p3Loc P.θ0 (Δ n) u) η y.1

variable [FiniteDimensional ℝ N] (Wh : (P.cov K x Δ).Whitening) {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
  (h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, u ∈ P.locSet Δ P.U n) (hH : H ⊆ P.H')

include h𝒰 hH in
/-- **Joint `C¹` of the symbol on `𝒰ₙ × H`** (`HC1on`), from `JointC2`. -/
theorem rep_HC1on (hJ : P.JointC2) : (P.rep K x Δ Wh).HC1on 𝒰 H := by
  filter_upwards [h𝒰] with n hn
  set S := P.chP Δ n ⁻¹' (P.U ×ˢ P.H') with hS
  have hsub : 𝒰 n ×ˢ H ⊆ S := fun w hw => ⟨hn w.1 hw.1, hH hw.2⟩
  have hd : ∀ (ω : EuclideanSpace ℝ (Fin d)), ∀ w ∈ S, HasFDerivAt (fun w => P.ℓ (P.chP Δ n w).1 (P.chP Δ n w).2 ω)
      ((P.Dl ω (P.chP Δ n w)).comp (chPL Δ n)) w := fun ω w hw =>
    (hasFDerivAt_Dl hJ hw ω).comp w (P.hasFDerivAt_chP Δ n w)
  refine ⟨P.DjP Δ n, Real.exp P.Kr * ((q * P.Cℓ + P.Cℓ) * ‖chPL (N := N) Δ n‖), fun y w hw => ?_,
    fun y => ?_, fun w hw => ?_, fun y w hw => ?_⟩
  · have h := ((hd y.1 w (hsub hw)).exp.mul_const (Real.exp (P.ℓ P.θ0 P.η0 y.1))⁻¹).sub_const 1
    refine (h.congr_fderiv ?_).hasFDerivWithinAt.congr (fun v _ => P.rep_r K x Δ Wh n v.1 v.2 y)
      (P.rep_r K x Δ Wh n w.1 w.2 y)
    rw [DjP, smul_smul, mul_comm]
  · have h1 : ContinuousOn (fun w => Real.exp (P.ℓ (P.chP Δ n w).1 (P.chP Δ n w).2 y.1) *
        (Real.exp (P.ℓ P.θ0 P.η0 y.1))⁻¹) S :=
      (Real.continuous_exp.comp_continuousOn ((continuousOn_ℓ hJ y.1).comp
        (P.continuous_chP Δ n).continuousOn fun w hw => hw)).mul continuousOn_const
    have h2 : ContinuousOn (fun w => (P.Dl y.1 (P.chP Δ n w)).comp (chPL Δ n)) S :=
      ((ContinuousLinearMap.compL ℝ ((Fin q → ℝ) × N) ((Fin q → ℝ) × N) ℝ).flip
        (chPL Δ n)).continuous.comp_continuousOn
        ((continuousOn_Dl hJ y.1).comp (P.continuous_chP Δ n).continuousOn fun w hw => hw)
    exact (h1.smul h2).mono hsub
  · have hp := hsub hw
    refine aestronglyMeasurable_clm_of_apply fun v => ?_
    have e : (fun y : EuclideanSpace ℝ (Fin d) × Fin 2 => P.DjP Δ n w y v) = fun y =>
        Real.exp (P.ℓ (P.chP Δ n w).1 (P.chP Δ n w).2 y.1) * (Real.exp (P.ℓ P.θ0 P.η0 y.1))⁻¹ *
          P.Dl y.1 (P.chP Δ n w) (chPL Δ n v) := by
      funext y; simp only [DjP, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    rw [e]
    exact ((((Real.measurable_exp.comp (P.meas _ _)).mul (Real.measurable_exp.comp (P.meas _ _)).inv).mul
      (measurable_Dl_apply hJ hp _)).comp measurable_fst).aestronglyMeasurable
  · have hp := hsub hw
    have hr := (P.ratio_bd hp.1 hp.2 y.1).2
    rw [DjP, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    refine mul_le_mul ?_ ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_Dl_le hJ hp y.1) (norm_nonneg _))) (norm_nonneg _) (Real.exp_pos _).le
    rw [← div_eq_mul_inv]; exact hr

include h𝒰 hH in
/-- **Mixed (N) on `𝒰ₙ × H`** (`HNmixOn (wN γ') … LηP`), from `JointC2`: `∂_η r = (f/f₀)∂_η log f`, whose
`u_a`-derivative is `(f/f₀)Δₐ(∂_{ϑ_a}∂_η log f + ∂_{ϑ_a}log f ∂_η log f)` (symmetry of the second derivative), of
norm `≤ C_bΔₐw_{γ_a}w_{γ'} ≤ M_a w_{γ'}(ρ)`. -/
theorem rep_HNmixOn (hJ : P.JointC2) (hΔ : ∀ n a, 0 ≤ Δ n a) :
    (P.rep K x Δ Wh).HNmixOn (wN P.γ') 𝒰 H (P.LηP Δ) := by
  filter_upwards [h𝒰] with n hn u hu η hη y
  set ω := y.1
  set c := (Real.exp (P.ℓ P.θ0 P.η0 ω))⁻¹ with hc
  set θ := p3Loc P.θ0 (Δ n) u with hθdef
  have hθ : θ ∈ P.U := hn u hu
  have hηH : η ∈ P.H' := hH hη
  constructor
  · have h := (((P.dη θ hθ η hηH ω).exp).mul_const c).sub_const 1
    refine (h.congr_fderiv ?_).hasFDerivWithinAt.congr (fun e _ => P.rep_r K x Δ Wh n u e y)
      (P.rep_r K x Δ Wh n u η y)
    rw [LηP, smul_smul, mul_comm]
  · set Pinr : (((Fin q → ℝ) × N) →L[ℝ] ℝ) →L[ℝ] (N →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ N ((Fin q → ℝ) × N) ℝ).flip (ContinuousLinearMap.inr ℝ (Fin q → ℝ) N)
      with hPinr
    have hP : ∀ T, Pinr T = T.comp (ContinuousLinearMap.inr ℝ (Fin q → ℝ) N) := fun T => rfl
    set g : (Fin q → ℝ) → (Fin q → ℝ) × N := fun v => P.chP Δ n (v, η) with hg
    set gL := (chPL (N := N) Δ n).comp (ContinuousLinearMap.inl ℝ (Fin q → ℝ) N) with hgL
    have hgd : ∀ v, HasFDerivAt g gL v := fun v => by
      have h := (P.hasFDerivAt_chP Δ n (v, η)).comp v (hasFDerivAt_prodMk_left (𝕜 := ℝ) v η)
      exact h
    have hgu : g u ∈ P.U ×ˢ P.H' := ⟨hθ, hηH⟩
    have hf := (hasFDerivAt_Dl hJ hgu ω).comp u (hgd u)
    have hA := Pinr.hasFDerivAt.comp u ((hasFDerivAt_D2l hJ hgu ω).comp u (hgd u))
    have hG := ((hf.exp).smul hA).const_smul c
    have hO : ∀ᶠ v in 𝓝 u, g v ∈ P.U ×ˢ P.H' :=
      ((isOpen_UH hJ).preimage ((P.continuous_chP Δ n).comp (continuous_id.prodMk continuous_const))).mem_nhds
        hgu
    have hev : (fun v => P.LηP Δ n v η y) =ᶠ[𝓝 u]
        fun v => c • (Real.exp (P.ℓ (g v).1 (g v).2 ω) • Pinr (P.Dl ω (g v))) := by
      filter_upwards [hO] with v hv
      rw [hP, Dl_inr hJ (θ := (g v).1) (η := (g v).2) hv ω, smul_smul, mul_comm]
      rfl
    refine ⟨_, (hG.congr_of_eventuallyEq hev).hasFDerivWithinAt, fun a => ?_⟩
    have e1 : gL (Pi.single a 1) = Δ n a • ((Pi.single a 1 : Fin q → ℝ), (0 : N)) := by
      rw [hgL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, chPL_single]
    have e2 : Pinr (P.D2l ω (g u) ((Pi.single a 1 : Fin q → ℝ), (0 : N))) = P.DηDℓ a θ η ω :=
      D2l_single_inr hJ (θ := θ) (η := η) hgu a ω
    have e3 : P.Dl ω (g u) ((Pi.single a 1 : Fin q → ℝ), (0 : N)) = P.Dℓ θ η ω (Pi.single a 1) := by
      show P.Dl ω (θ, η) _ = _
      rw [Dl_apply hJ (θ := θ) (η := η) hgu]; simp
    have e4 : Pinr (P.Dl ω (g u)) = P.Dηℓ θ η ω := Dl_inr hJ (θ := θ) (η := η) hgu ω
    set Ex := Real.exp (P.ℓ θ η ω) with hEx
    have hr := (P.ratio_bd hθ hηH ω).2
    have hcE : c * Ex ≤ Real.exp P.Kr := by rw [mul_comm, ← div_eq_mul_inv]; exact hr
    have hc0 : 0 ≤ c := (inv_pos.2 (Real.exp_pos _)).le
    have hE0 : 0 ≤ Ex := (Real.exp_pos _).le
    have hΔa := hΔ n a
    have hC := P.Cℓ_nonneg
    have hwa := wN_nonneg (P.γ a) ‖ω‖
    have hw' := wN_nonneg P.γ' ‖ω‖
    have h1 := P.bηd a θ hθ η hηH ω
    have h2 := P.b1 θ hθ η hηH a ω
    have h3 := P.bη θ hθ η hηH ω
    have hCb : P.Cb ≤ P.Cs := le_max_right _ _
    calc _ = ‖c • (Ex • (Δ n a • P.DηDℓ a θ η ω) + (Ex * (Δ n a * P.Dℓ θ η ω (Pi.single a 1))) •
            P.Dηℓ θ η ω)‖ := by
          congr 1
          change c • (Ex • Pinr (P.D2l ω (g u) (gL (Pi.single a 1))) +
            (Ex * P.Dl ω (g u) (gL (Pi.single a 1))) • Pinr (P.Dl ω (g u))) = _
          rw [e1, map_smul, map_smul, e2, map_smul, smul_eq_mul, e3, e4]
      _ ≤ c * (Ex * (Δ n a * ‖P.DηDℓ a θ η ω‖) + Ex * (Δ n a * |P.Dℓ θ η ω (Pi.single a 1)|) *
            ‖P.Dηℓ θ η ω‖) := by
          rw [norm_smul, Real.norm_of_nonneg hc0]
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (le_of_eq ?_)) hc0
          rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hE0, Real.norm_of_nonneg hΔa,
            Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hE0, abs_of_nonneg hΔa]
      _ ≤ c * (Ex * (Δ n a * (P.Cℓ * (wN (P.γ a) ‖ω‖ * wN P.γ' ‖ω‖))) +
            Ex * (Δ n a * (P.Cℓ * wN (P.γ a) ‖ω‖)) * (P.Cℓ * wN P.γ' ‖ω‖)) := by gcongr
      _ = (c * Ex) * (P.Cℓ + P.Cℓ ^ 2) * (Δ n a * wN (P.γ a) ‖ω‖ * wN P.γ' ‖ω‖) := by ring
      _ ≤ Real.exp P.Kr * (P.Cℓ + P.Cℓ ^ 2) * (Δ n a * wN (P.γ a) ‖ω‖ * wN P.γ' ‖ω‖) := by gcongr
      _ = P.Cb * (Δ n a * wN (P.γ a) ‖ω‖ * wN P.γ' ‖ω‖) := by rw [Cb]
      _ ≤ P.Cs * (Δ n a * wN (P.γ a) ‖ω‖ * wN P.γ' ‖ω‖) := by gcongr
      _ = P.Cs * (Δ n a * P.m a ω) * wN P.γ' ‖ω‖ := by rw [m]; ring

include h𝒰 hH in
/-- **Measurable derivative fields** (`RegDer … LηP`); no `JointC2` needed. -/
theorem rep_RegDer : (P.rep K x Δ Wh).RegDer 𝒰 H (P.LηP Δ) := by
  filter_upwards [h𝒰] with n hn u hu η hη
  have hθ := hn u hu
  have hηH := hH hη
  refine ⟨aestronglyMeasurable_clm_of_apply fun v => ?_, aestronglyMeasurable_clm_of_apply fun v => ?_⟩
  · have e : (fun y : EuclideanSpace ℝ (Fin d) × Fin 2 => (P.rep K x Δ Wh).Dr n u η y v) = fun y =>
        Real.exp (P.ℓ (p3Loc P.θ0 (Δ n) u) η y.1) / Real.exp (P.ℓ P.θ0 P.η0 y.1) *
          P.Dℓ (p3Loc P.θ0 (Δ n) u) η y.1 (diagCLM (Δ n) v) := by
      funext y; rfl
    rw [e]
    exact ((((Real.measurable_exp.comp (P.meas _ _)).div (Real.measurable_exp.comp (P.meas _ _))).mul
      (P.measurable_Dℓ_apply _ _ _)).comp measurable_fst).aestronglyMeasurable
  · have e : (fun y : EuclideanSpace ℝ (Fin d) × Fin 2 => P.LηP Δ n u η y v) = fun y =>
        Real.exp (P.ℓ (p3Loc P.θ0 (Δ n) u) η y.1) * (Real.exp (P.ℓ P.θ0 P.η0 y.1))⁻¹ *
          P.Dηℓ (p3Loc P.θ0 (Δ n) u) η y.1 v := by
      funext y; rfl
    rw [e]
    exact ((((Real.measurable_exp.comp (P.meas _ _)).mul (Real.measurable_exp.comp (P.meas _ _)).inv).mul
      (P.measurable_Dηℓ_apply hθ hηH v)).comp measurable_fst).aestronglyMeasurable

include h𝒰 hH in
/-- **First-order (N) on `𝒰ₙ × H`** (`HN1on (wN γ')`), from `hN1_locSet`. -/
theorem rep_HN1on : (P.rep K x Δ Wh).HN1on (wN P.γ') 𝒰 H := by
  obtain ⟨Cn, hCn⟩ := P.hN1_locSet K x Δ Wh (P.D2rE Δ)
  refine ⟨Cn, ?_⟩
  filter_upwards [hCn, h𝒰] with n hn hn' u hu y
  obtain ⟨L, hL⟩ := hn u (hn' u hu) y
  exact ⟨L, fun η hη => ⟨(hL η (hH hη)).1.hasFDerivWithinAt, (hL η (hH hη)).2⟩⟩

include h𝒰 hH in
/-- **Bounded symbols on `𝒰ₙ × H`** (`BddOn`), from `ratio_bd`. -/
theorem rep_BddOn : (P.rep K x Δ Wh).BddOn 𝒰 H := by
  obtain ⟨cr, Cr, hrev⟩ := P.range_locSet K x Δ
  filter_upwards [hrev, h𝒰] with n hn h𝒰n u hu η hη
  refine ⟨|cr - 1| + |Cr - 1|, ((((P.cov K x Δ).F_meas n u η).div (P.cov K x Δ).f0_meas).sub_const 1).comp
    measurable_fst |>.aestronglyMeasurable, Eventually.of_forall fun p => ?_⟩
  obtain ⟨h1, h2⟩ := hn u (h𝒰n u hu) η (hH hη) p.1
  show |(P.cov K x Δ).rE n u η p.1| ≤ _
  rw [abs_le]
  constructor <;> cases abs_cases (cr - 1) <;> cases abs_cases (Cr - 1) <;> linarith

omit [FiniteDimensional ℝ N] in
/-- **`RegEnv (wN γ')`** for the envelopes `M_a = C_*Δ_am_a`. -/
theorem rep_RegEnv : (P.rep K x Δ Wh).RegEnv (wN P.γ') := by
  have hρ : ∀ n, Measurable ((P.rep K x Δ Wh).ρ n) := fun n =>
    show Measurable fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => ‖p.1‖ from measurable_fst.norm
  refine ⟨hρ, fun n => ?_, fun n a => ?_, Eventually.of_forall fun n a => ⟨P.Cs * |Δ n a|, fun y => ?_⟩⟩
  · exact (((measurable_const.add (hρ n).abs).pow_const (-P.γ'))).aestronglyMeasurable
  · exact ((measurable_const.mul (measurable_const.mul (P.measurable_m a))).comp
      measurable_fst).aestronglyMeasurable
  · show P.Cs * (Δ n a * P.m a y.1) ≤ P.Cs * |Δ n a|
    have hCs : 0 ≤ P.Cs := zero_le_one.trans (le_max_left _ _)
    refine mul_le_mul_of_nonneg_left ?_ hCs
    have := P.m_bd a y.1
    calc Δ n a * P.m a y.1 ≤ |Δ n a| * P.m a y.1 := mul_le_mul_of_nonneg_right (le_abs_self _) this.1
      _ ≤ |Δ n a| := mul_le_of_le_one_right (abs_nonneg _) this.2

end Rep

end P1ScoreFamily

end MLEJets.Bridge

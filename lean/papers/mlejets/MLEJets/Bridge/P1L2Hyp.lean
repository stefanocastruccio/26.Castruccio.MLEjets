import MLEJets.Bridge.P1L2Lik
import MLEJets.Bridge.P3L2RepLocal
import GaussianLean.Traces.SpecCovDeriv
import GaussianLean.Matrices.CsBasisCompare
import MLEJets.Bridge.P3L2RepNuis

/-!
# Part 1, `L²` route: faithfulness of `Σ'` and the hypotheses of `sec:lk-hyp` from the paper's inputs

For the Part 1 covariance data on an arbitrary design (`P1CovData`, representation `C.l2Rep` on `L²(f₀dω)`):

* `P1CovData.hasDerivAt_Sig`, `isDeriv_toCovData`: **`Σ'ₐ = specCov(f₀∂_{u_a}r)` is the derivative of
  `u ↦ Σₙ(u,η)`** (`CovData.IsDeriv`), by differentiation under the integral (`hasDerivAt_specCov`) from the `C¹`
  regularity of the symbol in `u` and the domination `|∂_{u_a}r_{teₐ,η}|f₀ ≤ b ∈ L¹` near `t = 0`
  (`isDeriv_toCovData_of_bdd`: a bounded score symbol suffices, as in `ass:score`(a), `|∂ log f| ≤ C`).
  The same domination gives the integrability `hdri` of `f₀∂ₐr_{0,η}` (`integrable_dSig_of_dom`).
* `P1CovData.sqrtWhitening`: a whitening `WWᵀ = Σₙ(0,η₀)` exists (`W = Σ^{1/2}`).
* `P1CovData.chrW_le_of_dens`, `csMeas_ball_le`, `l2Rep_HF5`: (F5) of `C.l2Rep` from the density bound
  `k_{T_n}f₀ ≤ C₀` (`hdens`, `dens_of_christ`).
* `l2Rep_Reg`, `l2Rep_LocalM`, `l2Rep_RegC`, `l2Rep_HSpec`: `Reg`, `LocalM` (via `L2Rep.localM_of_bounds`,
  `integral_chrW_eq_μT` turning the `μ_T` bound `L2` into the `chrW` form), `RegC`, `HSpec` of `C.l2Rep` with
  `Mₐ = C_*Δₐm_a`, from `P1SymbInputs` at a set `H ∋ η₀`, the `C²` regularity `hC2`, `hdr`, measurable envelopes and
  `Δ → 0` (`Norming`).
* `l2Rep_hypCM`: `HypCM` at every `η ∈ H` from these and the nuisance inputs (N) `HW w`, `HN1seg w η`.
* `genlan_P1L2_symb`: `thm:genlan` on the concrete Part 1 model with `HypCM` replaced by (N) only, `hdri` derived.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.Skeleton.LK
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} {d : ℕ}

namespace P1CovData

variable {C : P1CovData q N d}

/-! ### Step 0: `Σ'` is the derivative of `Σ` -/

/-- **`∂_{u_a}Σₙ(u,η)|_{u=0} = specCov(f₀∂_{u_a}r_{0,η})`** (differentiation under the integral, `hasDerivAt_specCov`):
from the `C¹` regularity of `r_{u,η} = f_{u,η}/f₀ − 1` in `u`, measurability of `∂ₐr_{0,η}` and the domination
`|∂_{u_a}r_{teₐ,η}(ω)|f₀(ω) ≤ b(ω)`, `b ∈ L¹`, for `|t| < ε`. -/
theorem hasDerivAt_Sig (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (hC1 : ∀ n u η ω, HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u)
    (hdr0 : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    {n : ℕ} {η : N} {a : Fin q} {ε : ℝ} (hε : 0 < ε) {b : EuclideanSpace ℝ (Fin d) → ℝ} (hb : Integrable b)
    (hdom : ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      |DrE n (t • Pi.single a 1) η ω (Pi.single a 1)| * C.f0 ω ≤ b ω) :
    HasDerivAt (fun t : ℝ => C.Sig n (t • Pi.single a 1) η) (C.dSigE DrE n η a) 0 := by
  have hg : ∀ ω t, HasDerivAt (fun s : ℝ => C.F n (s • Pi.single a 1) η ω)
      (DrE n (t • Pi.single a 1) η ω (Pi.single a 1) * C.f0 ω) t := by
    intro ω t
    have h1 : HasDerivAt (fun s : ℝ => s • (Pi.single a 1 : Fin q → ℝ)) (Pi.single a 1) t := by
      simpa using (hasDerivAt_id t).smul_const (Pi.single a (1 : ℝ) : Fin q → ℝ)
    have h2 := (hC1 n (t • Pi.single a 1) η ω).comp_hasDerivAt t h1
    have h3 := (h2.add_const 1).mul_const (C.f0 ω)
    have he : (fun s : ℝ => C.F n (s • Pi.single a 1) η ω) =
        fun s => ((C.F n (s • Pi.single a 1) η ω / C.f0 ω - 1) + 1) * C.f0 ω := by
      funext s; rw [sub_add_cancel, div_mul_cancel₀ _ (C.f0_pos ω).ne']
    rw [he]; exact h3
  have hz : ((0 : ℝ) • (Pi.single a 1 : Fin q → ℝ)) = 0 := zero_smul _ _
  show HasDerivAt (fun t : ℝ => specCov volume (C.x n) (C.F n (t • Pi.single a 1) η))
    (specCov volume (C.x n) (fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)) 0
  refine hasDerivAt_specCov (C.x n) (w := fun t => C.F n (t • Pi.single a 1) η) (b := b) hε
    (fun t _ => (C.F_meas n _ η).aestronglyMeasurable) (C.F_int n _ η)
    ((hdr0 n η a).mul C.f0_meas).aestronglyMeasurable hb (ae_of_all _ fun ω t ht => ?_)
    (ae_of_all _ fun ω => ?_)
  · have := (convex_ball (0 : ℝ) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => C.F n (s • Pi.single a 1) η ω) (fun s _ => (hg ω s).hasDerivWithinAt)
      (fun s hs => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (C.f0_pos ω)]; exact hdom ω s hs)
      (Metric.mem_ball_self hε) ht
    simpa [Real.norm_eq_abs] using this
  · have := hg ω 0
    rw [hz] at this
    exact this

/-- **Faithfulness of `Σ'`**: under the domination `hdom`, `C.toCovData`'s `Σ'ₐ` are the derivatives of `Σₙ`
(`CovData.IsDeriv`). -/
theorem isDeriv_toCovData [NormedAddCommGroup N] [NormedSpace ℝ N] (hx : ∀ n, Function.Injective (C.x n))
    (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (hC1 : ∀ n u η ω, HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u)
    (hdr0 : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdom : ∀ n η a, ∃ ε > 0, ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧ ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      |DrE n (t • Pi.single a 1) η ω (Pi.single a 1)| * C.f0 ω ≤ b ω) :
    (C.toCovData hx hpos DrE).IsDeriv := fun n η a => by
  obtain ⟨ε, hε, b, hb, h⟩ := hdom n η a
  exact hasDerivAt_Sig DrE hC1 hdr0 hε hb h

/-- **Faithfulness of `Σ'` for a bounded score symbol** (`|∂_{u_a}r| ≤ C_d`, e.g. `ass:score`(a) with the range
bound): the domination holds with `b = C_d f₀`. -/
theorem isDeriv_toCovData_of_bdd [NormedAddCommGroup N] [NormedSpace ℝ N] (hx : ∀ n, Function.Injective (C.x n))
    (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (hC1 : ∀ n u η ω, HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u)
    (hdr0 : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hbdd : ∀ n η a, ∃ Cd : ℝ, ∀ u ω, |DrE n u η ω (Pi.single a 1)| ≤ Cd) :
    (C.toCovData hx hpos DrE).IsDeriv := by
  refine isDeriv_toCovData hx hpos DrE hC1 hdr0 fun n η a => ?_
  obtain ⟨Cd, hCd⟩ := hbdd n η a
  exact ⟨1, one_pos, fun ω => Cd * C.f0 ω, C.f0_int.const_mul Cd, fun ω t _ =>
    mul_le_mul_of_nonneg_right (hCd _ ω) (C.f0_pos ω).le⟩

/-- The domination of `isDeriv_toCovData` gives the integrability of `f₀∂ₐr_{0,η}` (input `hdri`). -/
theorem integrable_dSig_of_dom
    (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (hdr0 : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdom : ∀ n η a, ∃ ε > 0, ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧ ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      |DrE n (t • Pi.single a 1) η ω (Pi.single a 1)| * C.f0 ω ≤ b ω) :
    ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω := fun n η a => by
  obtain ⟨ε, hε, b, hb, h⟩ := hdom n η a
  refine hb.mono' ((hdr0 n η a).mul C.f0_meas).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have := h ω 0 (Metric.mem_ball_self hε)
  rw [zero_smul] at this
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (C.f0_pos ω)]
  exact this

/-! ### A whitening exists -/

variable (C) in
/-- **The symmetric square-root whitening** `W = Σₙ(0,η₀)^{1/2}` (designs with distinct points). -/
noncomputable def sqrtWhitening (hx : ∀ n, Function.Injective (C.x n)) : C.Whitening where
  W n := CFC.sqrt (C.Sig n 0 C.η0)
  unit n := isUnit_det_sqrt (specCov_posDef (hx n) (C.F_int n 0 C.η0) (fun ω => by
    rw [C.F_zero n]; exact C.f0_pos ω))
  eq n := by
    rw [transpose_sqrt]
    exact cfcSqrt_mul_cfcSqrt (specCov_posDef (hx n) (C.F_int n 0 C.η0) (fun ω => by
      rw [C.F_zero n]; exact C.f0_pos ω))

/-! ### (F5): the Christoffel bound and the volume of balls -/

variable {Wh : C.Whitening}

/-- `Π((ω,ε)) ≤ D_n(ω)`: each Christoffel weight is at most the design density. -/
lemma chrW_le_gramDens (n : ℕ) (p : EuclideanSpace ℝ (Fin d) × Fin 2) :
    chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) p ≤ gramDens volume (C.x n) C.f0 p.1 := by
  rw [← chrW_add_eq_DT (Wh := Wh) n p.1]
  have h0 := chrW_nonneg (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (p.1, 0)
  have h1 := chrW_nonneg (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (p.1, 1)
  obtain ⟨ω, i⟩ := p
  fin_cases i
  · simp only [Fin.zero_eta]; linarith
  · simp only [Fin.mk_one]; linarith

/-- **`Π ≤ C₀`** from the density bound `D_n = k_{T_n}f₀ ≤ C₀`. -/
lemma chrW_le_of_dens {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (h : ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀) (n : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × Fin 2) : chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) p ≤ C₀ :=
  (chrW_le_gramDens (Wh := Wh) n p).trans ((ENNReal.ofReal_le_ofReal_iff hC₀).1 (h n p.1))

/-- `ν{ρ ≤ A} = 2|B_A| ≤ 2C_vA^d` for `ν = dω ⊗ count`, `ρ(ω,ε) = |ω|`. -/
lemma csMeas_ball_le (d : ℕ) : ∃ Cv : ℝ, ∀ A : ℝ, 1 ≤ A →
    csMeas (volume : Measure (EuclideanSpace ℝ (Fin d))) {p | ‖p.1‖ ≤ A} ≤ ENNReal.ofReal (Cv * A ^ d) := by
  obtain ⟨Cv, hCv⟩ := vol_ball_le d
  refine ⟨2 * max Cv 0, fun A hA => ?_⟩
  have hS : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × Fin 2 | ‖p.1‖ ≤ A} :=
    measurableSet_le (measurable_norm.comp measurable_fst) measurable_const
  have hpre : ∀ i : Fin 2, (fun ω : EuclideanSpace ℝ (Fin d) => (ω, i)) ⁻¹' {p | ‖p.1‖ ≤ A} =
      Metric.closedBall 0 A := fun i => by ext ω; simp
  have hb : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) A) ≤ ENNReal.ofReal (max Cv 0 * A ^ d) :=
    (hCv A hA).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (zero_le_one.trans hA) d)))
  rw [csMeas, FunLike.coe_add, Pi.add_apply, Measure.map_apply measurable_prodMk_right hS,
    Measure.map_apply measurable_prodMk_right hS, hpre, hpre]
  have h0 : 0 ≤ max Cv 0 * A ^ d := mul_nonneg (le_max_right _ _) (pow_nonneg (zero_le_one.trans hA) d)
  calc volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) A) +
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) A)
      ≤ ENNReal.ofReal (max Cv 0 * A ^ d) + ENNReal.ofReal (max Cv 0 * A ^ d) := add_le_add hb hb
    _ = ENNReal.ofReal (2 * max Cv 0 * A ^ d) := by rw [← ENNReal.ofReal_add h0 h0]; ring_nf

end P1CovData

open P1CovData

/-! ### Step 1: the hypotheses of `sec:lk-hyp` for `C.l2Rep` -/

section Hyps

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [NormedAddCommGroup N] [NormedSpace ℝ N]
  {C : P1CovData q N d} {Wh : C.Whitening}
  {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
  {M : Model Ω q N d}

/-- The envelope `Mₐ = C_*Δₐm_a` of `C.l2Rep`. -/
noncomputable abbrev envP1 (Δ : ℕ → Fin q → ℝ) (m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (Cs : ℝ) :
    ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun n a ω => Cs * (Δ n a * m a ω)

/-- **(F5) for `C.l2Rep`** from the density bound. -/
theorem l2Rep_HF5 (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀) (Me) :
    ∃ C₀ : ℝ, (C.l2Rep Wh DrE D2rE Me).HF5 C₀ d := by
  obtain ⟨C₀, hC₀, h⟩ := hdens
  obtain ⟨Cv, hCv⟩ := csMeas_ball_le d
  exact ⟨_, (C.l2Rep Wh DrE D2rE Me).hF5_of_chrW hC₀ d (fun _ => measurable_norm.comp measurable_fst)
    (Eventually.of_forall fun n p => chrW_le_of_dens (Wh := Wh) hC₀ h n p)
    (Eventually.of_forall fun _ A hA => hCv A hA)⟩

/-- `RegC` holds for `C.l2Rep` at every `η` given measurable `∂ₐr`. -/
theorem l2Rep_RegC (hdr : ∀ n a u η, Measurable fun ω => DrE n u η ω (Pi.single a 1)) (Me) (η : N) :
    (C.l2Rep Wh DrE D2rE Me).RegC η :=
  ⟨fun _ => measurable_norm.comp measurable_fst,
    fun n => ((((C.F_meas n 0 η).div C.f0_meas).sub_const 1).comp measurable_fst).aestronglyMeasurable,
    fun n a => ((hdr n a 0 η).comp measurable_fst).aestronglyMeasurable⟩

lemma abs_envP1_le (hm : ∀ a ω, 0 ≤ m a ω ∧ m a ω ≤ 1) (Δ : ℕ → Fin q → ℝ) (n : ℕ) (a : Fin q)
    (ω : EuclideanSpace ℝ (Fin d)) : |envP1 Δ m Cs n a ω| ≤ |Cs| * |Δ n a| := by
  simp only [envP1, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_nonneg (hm a ω).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hm a ω).2

/-- **`Reg` for `C.l2Rep`** with `Mₐ = C_*Δₐm_a`, `m_a ∈ [0,1]` measurable. -/
theorem l2Rep_Reg (hdr : ∀ n a u η, Measurable fun ω => DrE n u η ω (Pi.single a 1))
    (hmm : ∀ a, Measurable (m a)) (hm : ∀ a ω, 0 ≤ m a ω ∧ m a ω ≤ 1) (Δ : ℕ → Fin q → ℝ) :
    (C.l2Rep Wh DrE D2rE (envP1 Δ m Cs)).Reg := by
  set R := C.l2Rep Wh DrE D2rE (envP1 Δ m Cs)
  refine ⟨fun n u => ((((C.F_meas n u C.η0).div C.f0_meas).sub_const 1).comp measurable_fst).aestronglyMeasurable,
    fun n a => ((hdr n a 0 C.η0).comp measurable_fst).aestronglyMeasurable,
    Eventually.of_forall fun n a => ⟨⟨|Cs| * |Δ n a|, fun p => (le_abs_self _).trans (abs_envP1_le hm Δ n a p.1)⟩,
      ?_, ?_⟩⟩
  · have hmeas : Measurable fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => R.M n a p ^ 2 :=
      ((measurable_const.mul (measurable_const.mul (hmm a))).comp measurable_fst).pow_const 2
    refine integrable_bdd_mul_chrW (R.ortho n) (B := (|Cs| * |Δ n a|) ^ 2)
      ⟨hmeas.aestronglyMeasurable, ae_of_all _ fun p => ?_⟩
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_envP1_le hm Δ n a p.1) 2
  · have hmeas : Measurable fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => R.M n a p ^ 4 :=
      ((measurable_const.mul (measurable_const.mul (hmm a))).comp measurable_fst).pow_const 4
    refine integrable_bdd_mul_chrW (R.ortho n) (B := (|Cs| * |Δ n a|) ^ 4)
      ⟨hmeas.aestronglyMeasurable, ae_of_all _ fun p => ?_⟩
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_envP1_le hm Δ n a p.1) 4

/-- **`LocalM` for `C.l2Rep`** with `Mₐ = C_*Δₐm_a`, from `P1SymbInputs` on `𝒰 × H` with `η₀ ∈ H`, the `C²`
regularity of the symbol, measurable `∂ₐr`, measurable envelopes and `Δₐ → 0` (`Norming`). The `μ_T` bound `L2`
is turned into the `chrW` form by `integral_chrW_eq_μT`. -/
theorem l2Rep_LocalM (I : P1SymbInputs M C DrE D2rE m Cs 𝒰 H) (hη₀ : C.η0 ∈ H)
    (hdr : ∀ n a u η, Measurable fun ω => DrE n u η ω (Pi.single a 1))
    (hC2 : ∀ n u η ω, HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u ∧
      ∀ a, HasFDerivAt (fun v => DrE n v η ω (Pi.single a 1)) (D2rE n a u η ω) u)
    (hmm : ∀ a, Measurable (m a)) (hΔ0 : ∀ a, Tendsto (fun n => M.Δ n a) atTop (𝓝 0)) :
    (C.l2Rep Wh DrE D2rE (envP1 M.Δ m Cs)).LocalM := by
  set R := C.l2Rep Wh DrE D2rE (envP1 M.Δ m Cs)
  obtain ⟨Cb, hCb, hCbs, hsymb⟩ := I.symb
  have hΔm : ∀ n a (p : EuclideanSpace ℝ (Fin d) × Fin 2), 0 ≤ M.Δ n a * m a p.1 :=
    fun n a p => mul_nonneg (I.Δ_nonneg n a) (I.m_bd a p.1).1
  have hsqb : ∀ n a ω, |(M.Δ n a * m a ω) ^ 2| ≤ M.Δ n a ^ 2 := fun n a ω => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (mul_nonneg (I.Δ_nonneg n a) (I.m_bd a ω).1)
      (mul_le_of_le_one_right (I.Δ_nonneg n a) (I.m_bd a ω).2) 2
  have hsqm : ∀ n a, Measurable fun ω => (M.Δ n a * m a ω) ^ 2 := fun n a =>
    (measurable_const.mul (hmm a)).pow_const 2
  refine R.localM_of_bounds (mₑ := fun _ a p => m a p.1) (Δ := M.Δ) (Cb := Cb) (Cs := Cs) I.balls hCb
    (max_le hCbs I.one_le_Cs) (fun _ _ _ => rfl) hΔm
    (fun n a u => ((hdr n a u C.η0).comp measurable_fst).aestronglyMeasurable) ?_ ?_ ?_ ?_
  · filter_upwards [hsymb] with n hn u hu p
    exact ⟨(hC2 n u C.η0 p.1).1, (hC2 n u C.η0 p.1).2, fun a => (hn u hu C.η0 hη₀).1 a p.1,
      fun a b => (hn u hu C.η0 hη₀).2 a b p.1⟩
  · intro n a
    exact integrable_bdd_mul_chrW (R.ortho n) (B := M.Δ n a ^ 2)
      ⟨((hsqm n a).comp measurable_fst).aestronglyMeasurable, ae_of_all _ fun p => hsqb n a p.1⟩
  · obtain ⟨C', hC'⟩ := I.L2
    refine ⟨max C' 0, hC'.mono fun n hn a => ?_⟩
    have he := integral_chrW_eq_μT (Wh := Wh) n (hsqm n a) (hsqb n a)
    show ∫ p, (M.Δ n a * m a p.1) ^ 2 * chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) p ∂csMeas volume ≤ max C' 0
    rw [he, μT, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
      (hsqm n a).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      ((hn a).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  · intro a ε hε
    filter_upwards [(hΔ0 a).eventually (gt_mem_nhds hε)] with n hn p
    exact (mul_le_of_le_one_right (I.Δ_nonneg n a) (I.m_bd a p.1).2).trans hn.le

/-- **`HSpec` at `η ∈ H`** for `C.l2Rep` from the range bound of `P1SymbInputs` (`0 ∈ 𝒰ₙ` eventually). -/
theorem l2Rep_HSpec (I : P1SymbInputs M C DrE D2rE m Cs 𝒰 H) (Me) {η : N} (hη : η ∈ H) :
    (C.l2Rep Wh DrE D2rE Me).HSpec η := by
  obtain ⟨c, C', hc, hev⟩ := I.range
  refine ⟨c, C', hc, ?_⟩
  filter_upwards [hev, I.balls 0] with n hn hb i
  have h0 : (0 : Fin q → ℝ) ∈ 𝒰 n := hb (Metric.mem_closedBall_self le_rfl)
  have hb' : BddSymb (csMeas volume) (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => C.rE n 0 η p.1)
      (|c - 1| + |C' - 1|) := by
    refine ⟨((((C.F_meas n 0 η).div C.f0_meas).sub_const 1).comp measurable_fst).aestronglyMeasurable,
      Eventually.of_forall fun p => ?_⟩
    obtain ⟨h1, h2⟩ := hn 0 h0 η hη p.1
    rw [abs_le]
    constructor <;> cases abs_cases (c - 1) <;> cases abs_cases (C' - 1) <;> linarith
  exact (C.l2Rep Wh DrE D2rE Me).eigen_of_range (u := 0) (η := η) hb'
    (Eventually.of_forall fun p => hn 0 h0 η hη p.1) i

/-- **`HypCM` for `C.l2Rep` at every `η ∈ H`**: `LocalM`, `Reg`, `RegC`, `HF5`, `HSpec` derived; the nuisance
inputs (N) `HW w`, `HN1seg w η` kept. -/
theorem l2Rep_hypCM (I : P1SymbInputs M C DrE D2rE m Cs 𝒰 H) (hη₀ : C.η0 ∈ H)
    (hdr : ∀ n a u η, Measurable fun ω => DrE n u η ω (Pi.single a 1))
    (hC2 : ∀ n u η ω, HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u ∧
      ∀ a, HasFDerivAt (fun v => DrE n v η ω (Pi.single a 1)) (D2rE n a u η ω) u)
    (hmm : ∀ a, Measurable (m a)) (hΔ0 : ∀ a, Tendsto (fun n => M.Δ n a) atTop (𝓝 0))
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀) {w : ℝ → ℝ}
    (hW : (C.l2Rep Wh DrE D2rE (envP1 M.Δ m Cs)).HW w)
    (hN : ∀ η ∈ H, (C.l2Rep Wh DrE D2rE (envP1 M.Δ m Cs)).HN1seg w η) :
    ∃ C₀ : ℝ, ∀ η ∈ H, (C.l2Rep Wh DrE D2rE (envP1 M.Δ m Cs)).HypCM w C₀ d η := by
  obtain ⟨C₀, h5⟩ := l2Rep_HF5 (Wh := Wh) (DrE := DrE) (D2rE := D2rE) hdens (envP1 M.Δ m Cs)
  exact ⟨C₀, fun η hη => ⟨l2Rep_LocalM I hη₀ hdr hC2 hmm hΔ0, l2Rep_Reg hdr hmm I.m_bd M.Δ,
    l2Rep_RegC hdr _ η, h5, hW, l2Rep_HSpec I _ hη, hN η hη⟩⟩

end Hyps


/-! ### Step 2: (B) at `η` from the same inputs -/

section Base

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [NormedAddCommGroup N] [NormedSpace ℝ N]
  {C : P1CovData q N d}
  {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
  {M : Model Ω q N d}

/-- The density ratio at a nuisance value of `H`: `c f₀ ≤ f_{ϑ₀,η} ≤ C f₀` (range bound of `P1SymbInputs` at
`u = 0`, `f_{ϑ₀,η}` independent of `n`). -/
lemma ratio_of_range (I : P1SymbInputs M C DrE D2rE m Cs 𝒰 H) {η : N} (hη : η ∈ H)
    (hFη : ∀ n, C.F n 0 η = C.F 0 0 η) :
    ∃ c Cu : ℝ, 0 < c ∧ c ≤ Cu ∧ (∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η' ∈ H, ∀ ω,
      c ≤ 1 + C.rE n u η' ω ∧ 1 + C.rE n u η' ω ≤ Cu) ∧
      ∀ ω, c * C.f0 ω ≤ C.F 0 0 η ω ∧ C.F 0 0 η ω ≤ Cu * C.f0 ω := by
  obtain ⟨c, Cu, hc, hev⟩ := I.range
  obtain ⟨n₀, hn₀, hb⟩ := (hev.and (I.balls 0)).exists
  have h0 : (0 : Fin q → ℝ) ∈ 𝒰 n₀ := hb (Metric.mem_closedBall_self le_rfl)
  have key : ∀ ω, c ≤ C.F 0 0 η ω / C.f0 ω ∧ C.F 0 0 η ω / C.f0 ω ≤ Cu := fun ω => by
    have := hn₀ 0 h0 η hη ω
    simp only [rE, hFη n₀, add_sub_cancel] at this
    exact this
  refine ⟨c, Cu, hc, (key 0).1.trans (key 0).2, hev, fun ω => ?_⟩
  have hp := C.f0_pos ω
  obtain ⟨h1, h2⟩ := key ω
  rw [le_div_iff₀ hp] at h1; rw [div_le_iff₀ hp] at h2
  exact ⟨h1, h2⟩

/-- **(B) at `η ∈ H`** (`BaseB`) from the same inputs as `HypCM`: `f_{ϑ₀,η}` independent of `n`, `P1SymbInputs` on
`𝒰 × H`, the `C²` regularity, measurable `∂ₐr`, measurable envelopes, `Δ → 0`, distinct design points. The
re-based representation (`f₀ ↦ f_{ϑ₀,η}`, `∂r ↦ (f₀/f_{ϑ₀,η})∂r`) satisfies `P1SymbInputs` with the constants
`c/C, C/c, C_b/c`, its design density being at most `(C/c)k_{T_n}f₀` (`gramDens_le_ratio`); `LocalM` and `Reg` then
follow from `l2Rep_LocalM`, `l2Rep_Reg`. -/
theorem baseB_of_symb (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    (I : P1SymbInputs M C DrE D2rE m Cs 𝒰 H) {η : N} (hη : η ∈ H) (hFη : ∀ n, C.F n 0 η = C.F 0 0 η)
    (hdr : ∀ n a u η, Measurable fun ω => DrE n u η ω (Pi.single a 1))
    (hC2 : ∀ n u η ω, HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u ∧
      ∀ a, HasFDerivAt (fun v => DrE n v η ω (Pi.single a 1)) (D2rE n a u η ω) u)
    (hmm : ∀ a, Measurable (m a)) (hΔ0 : ∀ a, Tendsto (fun n => M.Δ n a) atTop (𝓝 0)) :
    BaseB C DrE D2rE η := by
  set fη := C.F 0 0 η
  have hp : ∀ ω, 0 < fη ω := hpos 0 0 η
  have hm : Measurable fη := C.F_meas 0 0 η
  set C' := C.rebase η fη hFη hp hm
  obtain ⟨c, Cu, hc, hcC, hev, hrat⟩ := ratio_of_range I hη hFη
  have hCu : 0 < Cu := hc.trans_le hcC
  obtain ⟨Cb, hCb, hCbs, hsymb⟩ := I.symb
  set DrE' := fun n => scaleD C.f0 fη (DrE n)
  set D2rE' := fun n a => scaleD C.f0 fη (D2rE n a)
  have hk : ∀ ω, 0 ≤ C.f0 ω / fη ω ∧ C.f0 ω / fη ω ≤ 1 / c := fun ω => by
    refine ⟨div_nonneg (C.f0_pos ω).le (hp ω).le, ?_⟩
    rw [div_le_div_iff₀ (hp ω) hc, one_mul, mul_comm]; exact (hrat ω).1
  have hdr' : ∀ n a u η', Measurable fun ω => DrE' n u η' ω (Pi.single a 1) := fun n a u η' =>
    (C.f0_meas.div hm).mul (hdr n a u η')
  have hC2' : ∀ n u η' ω, HasFDerivAt (fun v => C'.F n v η' ω / C'.f0 ω - 1) (DrE' n u η' ω) u ∧
      ∀ a, HasFDerivAt (fun v => DrE' n v η' ω (Pi.single a 1)) (D2rE' n a u η' ω) u := by
    intro n u η' ω
    refine ⟨?_, fun a => ((hC2 n u η' ω).2 a).const_smul (C.f0 ω / fη ω)⟩
    have h := ((hC2 n u η' ω).1.const_smul (C.f0 ω / fη ω)).add_const (C.f0 ω / fη ω - 1)
    have he : (fun v => (C.f0 ω / fη ω) • (C.F n v η' ω / C.f0 ω - 1) + (C.f0 ω / fη ω - 1)) =
        fun v => C'.F n v η' ω / C'.f0 ω - 1 := by
      funext v
      show C.f0 ω / fη ω * (C.F n v η' ω / C.f0 ω - 1) + (C.f0 ω / fη ω - 1) = C.F n v η' ω / fη ω - 1
      field_simp [(hp ω).ne', (C.f0_pos ω).ne']
      ring
    rw [← he]
    exact h
  set Cs' := max (Cb / c) 1
  have I' : P1SymbInputs M C' DrE' D2rE' m Cs' 𝒰 H := by
    refine ⟨I.balls, ⟨c / Cu, Cu / c, div_pos hc hCu, ?_⟩, le_max_right _ _,
      ⟨Cb / c, div_nonneg hCb hc.le, le_max_left _ _, ?_⟩, I.m_bd, I.Δ_nonneg, ?_, I.nuis, I.base⟩
    · filter_upwards [hev] with n hn u hu η' hη' ω
      obtain ⟨h1, h2⟩ := hn u hu η' hη' ω
      obtain ⟨g1, g2⟩ := hrat ω
      have hp0 := C.f0_pos ω
      have hpη := hp ω
      show c / Cu ≤ 1 + (C.F n u η' ω / fη ω - 1) ∧ 1 + (C.F n u η' ω / fη ω - 1) ≤ Cu / c
      simp only [rE, add_sub_cancel] at h1 h2 ⊢
      rw [le_div_iff₀ hp0] at h1; rw [div_le_iff₀ hp0] at h2
      constructor
      · rw [div_le_div_iff₀ hCu hpη]; nlinarith
      · rw [div_le_div_iff₀ hpη hc]; nlinarith
    · filter_upwards [hsymb] with n hn u hu η' hη'
      obtain ⟨h1, h2⟩ := hn u hu η' hη'
      refine ⟨fun a ω => ?_, fun a b ω => ?_⟩
      · show |C.f0 ω / fη ω * DrE n u η' ω (Pi.single a 1)| ≤ Cb / c * (M.Δ n a * m a ω)
        rw [abs_mul, abs_of_nonneg (hk ω).1]
        calc C.f0 ω / fη ω * |DrE n u η' ω (Pi.single a 1)| ≤ 1 / c * (Cb * (M.Δ n a * m a ω)) :=
              mul_le_mul (hk ω).2 (h1 a ω) (abs_nonneg _) (by positivity)
          _ = Cb / c * (M.Δ n a * m a ω) := by ring
      · show |C.f0 ω / fη ω * D2rE n a u η' ω (Pi.single b 1)| ≤
          Cb / c * ((M.Δ n a * m a ω) * (M.Δ n b * m b ω))
        rw [abs_mul, abs_of_nonneg (hk ω).1]
        calc C.f0 ω / fη ω * |D2rE n a u η' ω (Pi.single b 1)| ≤
              1 / c * (Cb * ((M.Δ n a * m a ω) * (M.Δ n b * m b ω))) :=
              mul_le_mul (hk ω).2 (h2 a b ω) (abs_nonneg _) (by positivity)
          _ = Cb / c * ((M.Δ n a * m a ω) * (M.Δ n b * m b ω)) := by ring
    · obtain ⟨C₁, hC₁⟩ := I.L2
      refine ⟨Cu / c * max C₁ 0, hC₁.mono fun n hn a => ?_⟩
      set W₀ := (sqrtWhitening C hx).W n
      set W₁ := (sqrtWhitening C' hx).W n
      have hD : ∀ ω, C'.DT n ω ≤ ENNReal.ofReal (Cu / c) * C.DT n ω := fun ω => by
        rw [DT, DT, ← ENNReal.ofReal_mul (div_nonneg hCu.le hc.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        exact gramDens_le_ratio C.f0_pos hp C.f0_meas hm C.f0_int (C.F_int 0 0 η) (C.x n) W₀ W₁
          ((sqrtWhitening C hx).unit n) ((sqrtWhitening C' hx).unit n) ((sqrtWhitening C hx).eq_f0 n)
          ((sqrtWhitening C' hx).eq_f0 n) hc hCu.le (fun ω => (hrat ω).1) (fun ω => (hrat ω).2) ω
      have hle : volume.withDensity (C'.DT n) ≤ ENNReal.ofReal (Cu / c) • volume.withDensity (C.DT n) := by
        rw [← withDensity_smul _ (C.measurable_DT n)]
        exact withDensity_mono (Eventually.of_forall fun ω => hD ω)
      calc ∫⁻ ω, ENNReal.ofReal ((M.Δ n a * m a ω) ^ 2) ∂(volume.withDensity (C'.DT n))
          ≤ ∫⁻ ω, ENNReal.ofReal ((M.Δ n a * m a ω) ^ 2) ∂(ENNReal.ofReal (Cu / c) • volume.withDensity (C.DT n)) :=
            lintegral_mono' hle le_rfl
        _ = ENNReal.ofReal (Cu / c) * ∫⁻ ω, ENNReal.ofReal ((M.Δ n a * m a ω) ^ 2) ∂(volume.withDensity (C.DT n)) :=
            lintegral_smul_measure _ _
        _ ≤ ENNReal.ofReal (Cu / c) * ENNReal.ofReal (max C₁ 0) :=
            mul_le_mul_right ((hn a).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _
        _ = ENNReal.ofReal (Cu / c * max C₁ 0) := (ENNReal.ofReal_mul (div_nonneg hCu.le hc.le)).symm
  exact ⟨fη, hFη, hp, hm, sqrtWhitening C' hx, envP1 M.Δ m Cs',
    l2Rep_LocalM (C := C') I' hη hdr' hC2' hmm hΔ0, l2Rep_Reg (C := C') hdr' hmm I.m_bd M.Δ⟩

end Base



/-! ### (N), envelope part: `HW` for `w' = (1+t)^{-γ'}`, `2γ' > d` -/

section HWsec

variable {C : P1CovData q N d} {Wh : C.Whitening}
  {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}

lemma wN_sq_eq (γ' : ℝ) {t : ℝ} (ht : 0 ≤ t) : wN γ' t ^ 2 = (1 + t) ^ (-(2 * γ')) := by
  rw [wN, abs_of_nonneg ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; push_cast; ring

/-- **`HW` for `C.l2Rep` and the nuisance envelope `w' = (1+t)^{-γ'}`, `2γ' > d`**:
`∫_{ρ>A}w'(ρ)²dν = 2∫_{|ω|>A}(1+|ω|)^{-2γ'}dω → 0`. -/
theorem l2Rep_HW {γ' : ℝ} (hγ' : (d : ℝ) < 2 * γ') (Me : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ) :
    (C.l2Rep Wh DrE D2rE Me).HW (wN γ') := by
  have hpos : 0 < γ' := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith
  have hr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 * γ' := by
    rwa [finrank_euclideanSpace_fin]
  set G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun A => Set.indicator {ω | A < ‖ω‖} (fun ω => (1 + ‖ω‖) ^ (-(2 * γ'))) with hG
  refine ⟨fun t => ⟨wN_nonneg γ' t, wN_le_one hpos.le t⟩, (tendsto_rpow_neg_atTop hpos).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop), fun A => 2 * ∫ ω, G A ω, ?_,
      Eventually.of_forall fun n A _ => ?_⟩
  · simpa using (tendsto_integral_tail_one_add_norm (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hr).const_mul 2
  have hS : MeasurableSet {x : EuclideanSpace ℝ (Fin d) × Fin 2 | A < ‖x.1‖} :=
    measurableSet_lt measurable_const (measurable_norm.comp measurable_fst)
  have hI := integrable_one_add_norm (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hr
  have hfull : Integrable (fun x : EuclideanSpace ℝ (Fin d) × Fin 2 => wN γ' ‖x.1‖ ^ 2) (csMeas volume) := by
    have e : ∀ i : Fin 2, (fun ω : EuclideanSpace ℝ (Fin d) => wN γ' ‖(ω, i).1‖ ^ 2) =
        fun ω => (1 + ‖ω‖) ^ (-(2 * γ')) := fun i => by funext ω; exact wN_sq_eq γ' (norm_nonneg _)
    exact integrable_csMeas (by rw [e]; exact hI) (by rw [e]; exact hI)
  refine ⟨hfull.restrict, le_of_eq ?_⟩
  show ∫ x in {x : EuclideanSpace ℝ (Fin d) × Fin 2 | A < ‖x.1‖}, wN γ' ‖x.1‖ ^ 2 ∂csMeas volume = _
  have e2 : ∀ i : Fin 2, (fun ω : EuclideanSpace ℝ (Fin d) =>
      Set.indicator {x : EuclideanSpace ℝ (Fin d) × Fin 2 | A < ‖x.1‖} (fun x => wN γ' ‖x.1‖ ^ 2) (ω, i)) = G A :=
    fun i => by
      funext ω
      show _ = Set.indicator {ω : EuclideanSpace ℝ (Fin d) | A < ‖ω‖} (fun ω => (1 + ‖ω‖) ^ (-(2 * γ'))) ω
      by_cases hω : A < ‖ω‖
      · rw [Set.indicator_of_mem (show (ω, i) ∈ {x : EuclideanSpace ℝ (Fin d) × Fin 2 | A < ‖x.1‖} from hω),
          Set.indicator_of_mem (show ω ∈ {ω : EuclideanSpace ℝ (Fin d) | A < ‖ω‖} from hω)]
        exact wN_sq_eq γ' (norm_nonneg _)
      · rw [Set.indicator_of_notMem (show (ω, i) ∉ {x : EuclideanSpace ℝ (Fin d) × Fin 2 | A < ‖x.1‖} from hω),
          Set.indicator_of_notMem (show ω ∉ {ω : EuclideanSpace ℝ (Fin d) | A < ‖ω‖} from hω)]
  have hGi : Integrable (G A) := hI.indicator (measurableSet_lt measurable_const measurable_norm)
  have h0 : Integrable (fun ω : EuclideanSpace ℝ (Fin d) =>
      Set.indicator {x : EuclideanSpace ℝ (Fin d) × Fin 2 | A < ‖x.1‖} (fun x => wN γ' ‖x.1‖ ^ 2) (ω, 0)) := by
    rw [e2]; exact hGi
  have h1 : Integrable (fun ω : EuclideanSpace ℝ (Fin d) =>
      Set.indicator {x : EuclideanSpace ℝ (Fin d) × Fin 2 | A < ‖x.1‖} (fun x => wN γ' ‖x.1‖ ^ 2) (ω, 1)) := by
    rw [e2]; exact hGi
  rw [← integral_indicator hS, integral_csMeas h0 h1, integral_add h0 h1, e2, e2]
  show _ = 2 * ∫ ω, G A ω
  ring

end HWsec

/-! ### `thm:genlan` with `HypCM` derived up to (N) -/

section Main

variable [NormedAddCommGroup N] [NormedSpace ℝ N]
  {C : P1CovData q N d} {hx : ∀ n, Function.Injective (C.x n)} {hpos : ∀ n u η ω, 0 < C.F n u η ω}
  {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Wh : C.Whitening} {m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)}
  {Hs : Set N} {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (C.K n))) q N d)

/-- **`thm:genlan` for the Part 1 model on an arbitrary design, `L²` route, `HypCM` derived**: as `genlan_P1L2`,
with the hypotheses `LocalM`, `Reg`, `RegC`, `HF5`, `HSpec` of `C.l2Rep` (`Mₐ = C_*Δₐm_a`) derived from the
`pa-lem:verify` inputs on the compact `Hc` (`hmain`, `hdens`, `hC2`, `hdr`, measurable envelopes `hmm`) and
`ass:info` (`Δ → 0`), and `hdri` derived from the domination `hdom` (which also gives `CovData.IsDeriv`,
`isDeriv_toCovData`). Remaining likelihood inputs: (N) `HW w`, `HN1seg w η` on `Hc`, and (B) at `η ∈ H₂`. -/
theorem genlan_P1L2_symb (hR : M.R = C.toRep Wh DrE D2rE M.Δ m Cs 𝒰 Hs kl₁ kl₂)
    (hX : IsCovExper M.E (C.toCovData hx hpos DrE))
    (hdr : ∀ n a u η, Measurable fun ω => DrE n u η ω (Pi.single a 1))
    (hC2 : ∀ n u η ω, HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u ∧
      ∀ a, HasFDerivAt (fun v => DrE n v η ω (Pi.single a 1)) (D2rE n a u η ω) u)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀)
    (hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1SymbInputs M C DrE D2rE m Cs M.𝒰 Hc)
    (hglob : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀ ∧ P1SymbInputs M C DrE D2rE m Cs M.𝒰θ H)
    (hdom : ∀ n η a, ∃ ε > 0, ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
      ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε, |DrE n (t • Pi.single a 1) η ω (Pi.single a 1)| * C.f0 ω ≤ b ω)
    (hmm : ∀ a, Measurable (m a)) {w : ℝ → ℝ} {H₂ Hc : Set N}
    (hW : (C.l2Rep Wh DrE D2rE (envP1 M.Δ m Cs)).HW w)
    (hN : ∀ η ∈ Hc, (C.l2Rep Wh DrE D2rE (envP1 M.Δ m Cs)).HN1seg w η)
    (hBase : ∀ η ∈ H₂, BaseB C DrE D2rE η)
    (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H₂)
    (hFH : M.Ellip → M.ScoreA → M.Equiv H₂) :
    (LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧
      LamAt M.E M.E.η₀) ∧
    (∀ η ∈ H₂, (∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧
      MutContig (Pb M.E M.E.η₀) (Pb M.E η)) ∧
    (M.Dense → M.O.indep ∧ M.O.expConv H₂) := by
  have hnorm := info_norming M hΓ hΔ hpsd hJ hinfo
  have hη₀c : M.E.η₀ ∈ Hc := hHc.2.2.1 hη₀
  have I := hmain Hc hHc.1 hHc.2.1 hη₀c hHc.2.2.2 hel hsc hnorm
  have hC0 : C.η0 ∈ Hc := by
    have := hX.η₀_eq; simp only [toCovData] at this; rw [← this]; exact hη₀c
  obtain ⟨C₀, hC⟩ := l2Rep_hypCM (Wh := Wh) I hC0 hdr hC2 hmm hnorm.2.1 hdens hW hN
  exact genlan_P1L2 M hR hX hdr hC2 hdens hmain hglob
    (integrable_dSig_of_dom DrE (fun n η a => hdr n a 0 η) hdom) hC hHc.2.2.1 hBase hF hΓ hΔ hpsd hJ hel hsc
    hinfo hHc hη₀ hFH

/-- **`thm:genlan` for the Part 1 model on an arbitrary design, `L²` route, `HypCM` and (B) derived**: as
`genlan_P1L2_symb`, with (B) at every `η ∈ H₂` derived (`baseB_of_symb`) from `f_{ϑ₀,η}` being independent of `n`.
Remaining likelihood inputs: (N) `HW w`, `HN1seg w η` on `Hc`. -/
theorem genlan_P1L2_full (hR : M.R = C.toRep Wh DrE D2rE M.Δ m Cs 𝒰 Hs kl₁ kl₂)
    (hX : IsCovExper M.E (C.toCovData hx hpos DrE))
    (hdr : ∀ n a u η, Measurable fun ω => DrE n u η ω (Pi.single a 1))
    (hC2 : ∀ n u η ω, HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u ∧
      ∀ a, HasFDerivAt (fun v => DrE n v η ω (Pi.single a 1)) (D2rE n a u η ω) u)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀)
    (hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1SymbInputs M C DrE D2rE m Cs M.𝒰 Hc)
    (hglob : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀ ∧ P1SymbInputs M C DrE D2rE m Cs M.𝒰θ H)
    (hdom : ∀ n η a, ∃ ε > 0, ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
      ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε, |DrE n (t • Pi.single a 1) η ω (Pi.single a 1)| * C.f0 ω ≤ b ω)
    (hmm : ∀ a, Measurable (m a)) {w : ℝ → ℝ} {H₂ Hc : Set N}
    (hW : (C.l2Rep Wh DrE D2rE (envP1 M.Δ m Cs)).HW w)
    (hN : ∀ η ∈ Hc, (C.l2Rep Wh DrE D2rE (envP1 M.Δ m Cs)).HN1seg w η)
    (hFη : ∀ η ∈ H₂, ∀ n, C.F n 0 η = C.F 0 0 η)
    (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H₂)
    (hFH : M.Ellip → M.ScoreA → M.Equiv H₂) :
    (LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧
      LamAt M.E M.E.η₀) ∧
    (∀ η ∈ H₂, (∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧
      MutContig (Pb M.E M.E.η₀) (Pb M.E η)) ∧
    (M.Dense → M.O.indep ∧ M.O.expConv H₂) := by
  have hnorm := info_norming M hΓ hΔ hpsd hJ hinfo
  have I := hmain Hc hHc.1 hHc.2.1 (hHc.2.2.1 hη₀) hHc.2.2.2 hel hsc hnorm
  exact genlan_P1L2_symb M hR hX hdr hC2 hdens hmain hglob hdom hmm hW hN
    (fun η hη => baseB_of_symb hx hpos I (hHc.2.2.1 hη) (hFη η hη) hdr hC2 hmm hnorm.2.1)
    hF hΓ hΔ hpsd hJ hel hsc hinfo hHc hη₀ hFH

/-- **`thm:genlan`, nuisance envelope `w' = (1+|ω|)^{-γ'}`, `2γ' > d`** (`ass:score`(a), `w_{γ'}`): as
`genlan_P1L2_full` with `HW` derived (`l2Rep_HW`). Remaining likelihood input: the first-order nuisance bounds
`HN1seg (wN γ') η` on `Hc`. -/
theorem genlan_P1L2_wN (hR : M.R = C.toRep Wh DrE D2rE M.Δ m Cs 𝒰 Hs kl₁ kl₂)
    (hX : IsCovExper M.E (C.toCovData hx hpos DrE))
    (hdr : ∀ n a u η, Measurable fun ω => DrE n u η ω (Pi.single a 1))
    (hC2 : ∀ n u η ω, HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u ∧
      ∀ a, HasFDerivAt (fun v => DrE n v η ω (Pi.single a 1)) (D2rE n a u η ω) u)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀)
    (hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1SymbInputs M C DrE D2rE m Cs M.𝒰 Hc)
    (hglob : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀ ∧ P1SymbInputs M C DrE D2rE m Cs M.𝒰θ H)
    (hdom : ∀ n η a, ∃ ε > 0, ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
      ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε, |DrE n (t • Pi.single a 1) η ω (Pi.single a 1)| * C.f0 ω ≤ b ω)
    (hmm : ∀ a, Measurable (m a)) {γ' : ℝ} (hγ' : (d : ℝ) < 2 * γ') {H₂ Hc : Set N}
    (hN : ∀ η ∈ Hc, (C.l2Rep Wh DrE D2rE (envP1 M.Δ m Cs)).HN1seg (wN γ') η)
    (hFη : ∀ η ∈ H₂, ∀ n, C.F n 0 η = C.F 0 0 η)
    (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H₂)
    (hFH : M.Ellip → M.ScoreA → M.Equiv H₂) :
    (LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧
      LamAt M.E M.E.η₀) ∧
    (∀ η ∈ H₂, (∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧
      MutContig (Pb M.E M.E.η₀) (Pb M.E η)) ∧
    (M.Dense → M.O.indep ∧ M.O.expConv H₂) :=
  genlan_P1L2_full M hR hX hdr hC2 hdens hmain hglob hdom hmm (l2Rep_HW hγ' _) hN hFη hF hΓ hΔ hpsd hJ hel hsc
    hinfo hHc hη₀ hFH

end Main

end MLEJets.Bridge

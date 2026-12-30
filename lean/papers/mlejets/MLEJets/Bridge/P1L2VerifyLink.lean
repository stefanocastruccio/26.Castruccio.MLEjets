import MLEJets.Bridge.ComposePart1Verify
import MLEJets.Bridge.L2LkVerify
import MLEJets.GdhsPaper
import GaussianLean.Traces.CsBasisGramDens

/-!
# Part 1: `P1VerifyLink` on an arbitrary design through the `L²(f₀dω)` representation (gap M2)

`P1VerifyLink` (`MLEJets.Bridge.ComposePart1Verify`) asks that the skeleton's measure be the design measure
`μ_T = D_n dω`, `D_n = k_{T_n}f₀`, which no finite representation `FinRep` can satisfy. As for Part 3
(`P3FoldCov.l2Rep`, `MLEJets.Bridge.P3L2RepFold`), the paper's representation is an `L²` one: for the Part 1
covariance data on an **arbitrary design** `Tₙ = {x_{n,s}}` (`P1CovData`, `Σₙ(u,η)_{st} = ∫cos⟨ω,x_s−x_t⟩f_{u,η}dω`),

* `P1CovData.l2Rep`: `X = ℝ^d × Fin 2`, `ν = dω ⊗ count`, `φᵢ = f₀^{1/2}(cos,sin)`-trigonometric polynomials with
  coefficients `W⁻ᵀeᵢ` (`WWᵀ = Σₙ(0,η₀)`), symbol `r_{u,η} = f_{u,η}/f₀ − 1`; `l2Rep_whitens`:
  `W⁻¹Σₙ(u,η)W⁻ᵀ = I + Eₙ(u,η)`;
* `chrW_add_eq_DT`: the Christoffel weight `Π((ω,0)) + Π((ω,1))` **is** the design density `D_n = k_{T_n}f₀`
  (`gramDens`), so `μ_T = volume.withDensity D_n` (`P1CovData.μT`);
* `trace_eq_integral_μT`, `hs_le_integral_μT`: the **trace link** `tr(ΠgΠ) = ∫g dμ_T` and
  `‖ΠgΠ‖²_HS ≤ ∫g² dμ_T` for bounded measurable symbols `g` on the frequency space;
* `P1CovData.toRep`: the skeleton representation whose measure is `μ_T`, envelopes `M_a = C_*Δ_{aa}m_a`, (F1) the
  spectrum of `I + Eₙ(u,η)`, `σ(∂_{u_a}R) = ‖Π∂_{u_a}rΠ‖`, (F3) the trace link, (E) the pointwise envelope bounds of
  the `C²` symbol; the (N)/(B) atoms are membership in `𝒰ₙ × H` as in `FinRep.toRep` (their content is in the
  representation hypotheses of the likelihood route, not in `pa-lem:verify`'s pointwise statement);
* **`p1VerifyLink_toRep`**: `P1VerifyLink` holds for every model whose representation is `toRep` (all fields
  proved; satisfiable, `μ_eq`/`M_eq` hold by definition);
* `P1VerifyInputs` fields discharged: `D_meas`, `vol_ball` (`vol_ball_le`), `dens` (`gd-lem:christ` for designs in a
  bounded set, `P1CovData.dens_of_christ`), `L2` (`lem:gdhs`(d) with the norming bound, radial envelopes,
  `P1CovData.L2_of_gdhs`), (N)/(B) for the sets of the construction (`nuis_base_toRep`); `P1SymbInputs` collects
  the rest ((V2) symbol bounds); `p1VerifyInputs_of`, **`verifyLemma_p1L2`** (`pa-lem:verify` for this model).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.Skeleton.LK
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

/-- **Part 1 covariance data on an arbitrary design**: points `x n s`, spectral densities `F n u η = f_{ϑ₀+Δₙu,η}`
with `F n 0 η₀ = f₀ > 0`, integrable and measurable. -/
structure P1CovData (q : ℕ) (N : Type*) (d : ℕ) where
  K : ℕ → ℕ
  x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)
  η0 : N
  F : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ
  f0 : EuclideanSpace ℝ (Fin d) → ℝ
  F_zero : ∀ n, F n 0 η0 = f0
  f0_pos : ∀ ω, 0 < f0 ω
  f0_meas : Measurable f0
  F_int : ∀ n u η, Integrable (F n u η)
  F_meas : ∀ n u η, Measurable (F n u η)

namespace P1CovData

variable {q : ℕ} {N : Type*} {d : ℕ} (C : P1CovData q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `Σₙ(u,η) = (∫cos⟨ω,x_s−x_t⟩f_{u,η}(ω)dω)_{st}`. -/
noncomputable def Sig (n : ℕ) (u : Fin q → ℝ) (η : N) : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ :=
  specCov volume (C.x n) (C.F n u η)

lemma f0_int : Integrable C.f0 := C.F_zero 0 ▸ C.F_int 0 0 C.η0

/-- The design density `D_n = k_{T_n}f₀` (`gramDens`). -/
noncomputable def DT (n : ℕ) (ω : E) : ℝ≥0∞ := ENNReal.ofReal (gramDens volume (C.x n) C.f0 ω)

/-- The design measure `μ_T = D_n dω`. -/
noncomputable def μT (n : ℕ) : Measure E := volume.withDensity (C.DT n)

lemma measurable_DT (n : ℕ) : Measurable (C.DT n) :=
  ENNReal.measurable_ofReal.comp (measurable_gramDens _ C.f0_meas)

/-- Whitening factors `W n`, `WWᵀ = Σₙ(0,η₀)`. -/
structure Whitening where
  W : ∀ n, Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ
  unit : ∀ n, IsUnit (W n).det
  eq : ∀ n, W n * (W n)ᵀ = C.Sig n 0 C.η0

variable {C}

lemma Whitening.eq_f0 (Wh : C.Whitening) (n : ℕ) : Wh.W n * (Wh.W n)ᵀ = specCov volume (C.x n) C.f0 := by
  rw [Wh.eq n, Sig, C.F_zero n]

lemma Whitening.inv_eq (Wh : C.Whitening) (n : ℕ) :
    (Wh.W n)⁻¹ * specCov volume (C.x n) C.f0 * ((Wh.W n)⁻¹)ᵀ = 1 := by
  rw [← Wh.eq_f0 n, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (Wh.unit n), Matrix.one_mul,
    ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (Wh.unit n), Matrix.transpose_one]

variable (C)

/-- **The `L²(f₀dω)` representation** of the Part 1 covariance data (`ν = dω ⊗ count`). -/
noncomputable def l2Rep (Wh : C.Whitening)
    (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (Me : ℕ → Fin q → E → ℝ) :
    L2Rep q N C.K (E × Fin 2) where
  ν _ := csMeas volume
  φ n := csBasis C.f0 (C.x n) (Wh.W n)⁻¹
  ortho n := l2Ortho_csBasis (fun ω => (C.f0_pos ω).le) C.f0_meas C.f0_int _ _ (Wh.inv_eq n)
  η₀ := C.η0
  r n u η p := C.F n u η p.1 / C.f0 p.1 - 1
  r_zero n p := by rw [C.F_zero n, div_self (C.f0_pos p.1).ne', sub_self]
  Dr n u η p := DrE n u η p.1
  D2r n a u η p := D2rE n a u η p.1
  M n a p := Me n a p.1
  ρ _ p := ‖p.1‖

variable {C}
variable {Wh : C.Whitening}

/-- **Whitening**: `W⁻¹Σₙ(u,η)W⁻ᵀ = I + Eₙ(u,η)`. -/
theorem l2Rep_whitens (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (Me : ℕ → Fin q → E → ℝ) :
    (C.l2Rep Wh DrE D2rE Me).WhitensCov C.Sig Wh.W := fun n =>
  ⟨Wh.unit n, Wh.eq n, fun u η =>
    whiten_csBasis C.f0_pos C.f0_meas C.f0_int _ _ (Wh.unit n) (Wh.eq_f0 n) (C.F_int n u η)⟩

/-- **The Christoffel weight is the design density**: `Π((ω,0)) + Π((ω,1)) = D_n(ω) = k_{T_n}f₀(ω)`. -/
theorem chrW_add_eq_DT (n : ℕ) (ω : E) :
    chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (ω, 0) + chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (ω, 1) =
      gramDens volume (C.x n) C.f0 ω :=
  chrW_csBasis_add_eq_gramDens (fun ω => (C.f0_pos ω).le) _ _ (Wh.eq_f0 n) ω

lemma gramDens_nonneg (Wh : C.Whitening) (n : ℕ) (ω : E) : 0 ≤ gramDens volume (C.x n) C.f0 ω :=
  gramDens_nonneg_of_whiten (fun ω => (C.f0_pos ω).le) _ _ (Wh.eq_f0 n) ω

/-- `∫ g·Π dν = ∫ g dμ_T` for a bounded measurable `g` on the frequency space. -/
theorem integral_chrW_eq_μT (n : ℕ) {g : E → ℝ} {B : ℝ} (hgm : Measurable g) (hg : ∀ ω, |g ω| ≤ B) :
    ∫ p, g p.1 * chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) p ∂csMeas volume = ∫ ω, g ω ∂C.μT n := by
  set R := C.l2Rep Wh 0 0 0
  have hchr : Integrable (chrW (R.φ n)) (csMeas volume) :=
    integrable_finsetSum _ fun i _ => ((R.ortho n).memLp i).integrable_sq
  have hslice : ∀ i : Fin 2, Integrable (fun ω => g ω * chrW (R.φ n) (ω, i)) volume := by
    intro i
    have h1 : Integrable (chrW (R.φ n)) ((volume : Measure E).map fun ω => (ω, i)) := by
      fin_cases i
      · exact hchr.left_of_add_measure
      · exact hchr.right_of_add_measure
    have h2 := (emb (V := E) i).integrable_map_iff.1 h1
    refine h2.bdd_mul hgm.aestronglyMeasurable (c := B) (Eventually.of_forall fun ω => ?_)
    simpa [Real.norm_eq_abs] using hg ω
  rw [integral_csMeas (f := fun p => g p.1 * chrW (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) p) (hslice 0) (hslice 1)]
  rw [μT, integral_withDensity_eq_integral_toReal_smul (C.measurable_DT n)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [DT, smul_eq_mul, ENNReal.toReal_ofReal (gramDens_nonneg Wh n ω)]
  rw [← chrW_add_eq_DT (Wh := Wh) n ω]
  ring

lemma bddSymb_fst {g : E → ℝ} {B : ℝ} (hgm : Measurable g) (hg : ∀ ω, |g ω| ≤ B) :
    BddSymb (csMeas (volume : Measure E)) (fun p : E × Fin 2 => g p.1) B :=
  ⟨(hgm.comp measurable_fst).aestronglyMeasurable, Eventually.of_forall fun p => hg p.1⟩

/-- **Trace link**: `tr(ΠgΠ) = ∫ g dμ_T`. -/
theorem trace_eq_integral_μT (n : ℕ) {g : E → ℝ} {B : ℝ} (hgm : Measurable g) (hg : ∀ ω, |g ω| ≤ B) :
    (l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => g p.1)).trace = ∫ ω, g ω ∂C.μT n := by
  rw [← integral_chrW_eq_μT n hgm hg]
  exact ((C.l2Rep Wh 0 0 0).hF3 n _ B (bddSymb_fst hgm hg)).2

/-- **Hilbert–Schmidt link**: `‖ΠgΠ‖²_HS ≤ ∫ g² dμ_T`. -/
theorem hs_le_integral_μT (n : ℕ) {g : E → ℝ} {B : ℝ} (hgm : Measurable g) (hg : ∀ ω, |g ω| ≤ B) :
    ∑ i, ∑ l, l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => g p.1) i l ^ 2 ≤
      ∫ ω, g ω ^ 2 ∂C.μT n := by
  have hg2 : ∀ ω, |g ω ^ 2| ≤ B ^ 2 := fun ω => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg ω) 2
  rw [← integral_chrW_eq_μT n (hgm.pow_const 2) hg2]
  exact ((C.l2Rep Wh 0 0 0).hF3 n _ B (bddSymb_fst hgm hg)).1

variable (C)

/-- **The skeleton representation of Part 1 on the design** (see the module docstring). -/
noncomputable def toRep (Wh : C.Whitening) (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (Δ : ℕ → Fin q → ℝ) (m : Fin q → E → ℝ)
    (Cs : ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) : Rep q N d where
  μ := C.μT
  M n a ω := Cs * (Δ n a * m a ω)
  w' := 0
  F1pt c C' n u η := ∀ i,
    c ≤ 1 + (l2Mat_isHermitian (ν := csMeas volume) ((C.l2Rep Wh DrE D2rE 0).φ n)
      ((C.l2Rep Wh DrE D2rE 0).r n u η)).eigenvalues i ∧
    1 + (l2Mat_isHermitian (ν := csMeas volume) ((C.l2Rep Wh DrE D2rE 0).φ n)
      ((C.l2Rep Wh DrE D2rE 0).r n u η)).eigenvalues i ≤ C'
  sigDR n a u η := ‖l2Mat (csMeas volume) ((C.l2Rep Wh DrE D2rE 0).φ n) ((C.l2Rep Wh DrE D2rE 0).dr n a u η)‖
  Bessel n := ∀ (g : E → ℝ) (B : ℝ), Measurable g → (∀ ω, |g ω| ≤ B) →
    ∑ i, ∑ l, l2Mat (csMeas volume) ((C.l2Rep Wh DrE D2rE 0).φ n) (fun p => g p.1) i l ^ 2 ≤
      ∫ ω, g ω ^ 2 ∂C.μT n ∧
    (l2Mat (csMeas volume) ((C.l2Rep Wh DrE D2rE 0).φ n) (fun p => g p.1)).trace = ∫ ω, g ω ∂C.μT n
  Ept n u η := ∀ ω,
    HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u ∧
    (∀ a, HasFDerivAt (fun v => DrE n v η ω (Pi.single a 1)) (D2rE n a u η ω) u) ∧
    (∀ a, |DrE n u η ω (Pi.single a 1)| ≤ Cs * (Δ n a * m a ω)) ∧
    ∀ a b, |D2rE n a u η ω (Pi.single b 1)| ≤ Cs * (Δ n a * m a ω) * (Cs * (Δ n b * m b ω))
  N1pt _ n u η := u ∈ 𝒰 n ∧ η ∈ H
  N2pt _ n u η := u ∈ 𝒰 n ∧ η ∈ H
  Bpt η := η ∈ H
  kl₁ := kl₁
  kl₂ := kl₂

/-- The continuous symbol `r_{u,η} = f_{u,η}/f₀ − 1`, as a function of the frequency. -/
noncomputable def rE (n : ℕ) (u : Fin q → ℝ) (η : N) (ω : E) : ℝ := C.F n u η ω / C.f0 ω - 1

end P1CovData

open P1CovData

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  {C : P1CovData q N d} {Wh : C.Whitening}
  {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
  {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ} {M : Model Ω q N d}

/-- **`P1VerifyLink` for the `L²` representation on an arbitrary design**: for a model whose representation is
`C.toRep`, the link holds with `D_n = k_{T_n}f₀` (`μ_T = D_n dω`), `M_a = C_*Δ_{aa}m_a`, the symbol
`r = f_{u,η}/f₀ − 1` and its derivative data, given measurability of `∂_{u_a}r` and the `C²` regularity of the
symbol in `u` (`DrE`, `D2rE` its first and second derivatives). -/
theorem p1VerifyLink_toRep (hR : M.R = C.toRep Wh DrE D2rE M.Δ m Cs 𝒰 H kl₁ kl₂)
    (hdr : ∀ n a u η, Measurable fun ω => DrE n u η ω (Pi.single a 1))
    (hC2 : ∀ n u η ω, HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u ∧
      ∀ a, HasFDerivAt (fun v => DrE n v η ω (Pi.single a 1)) (D2rE n a u η ω) u) :
    P1VerifyLink M C.DT m Cs C.rE (fun n a u η ω => DrE n u η ω (Pi.single a 1))
      (fun n a b u η ω => D2rE n a u η ω (Pi.single b 1)) where
  μ_eq n := by rw [hR]; rfl
  M_eq n a ω := by rw [hR]; rfl
  F1_of_range n u η c C' h := by
    rw [hR]
    intro i
    have hb : BddSymb (csMeas volume) (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => C.rE n u η p.1)
        (|c - 1| + |C' - 1|) := by
      refine ⟨((((C.F_meas n u η).div C.f0_meas).sub_const 1).comp measurable_fst).aestronglyMeasurable,
        Eventually.of_forall fun p => ?_⟩
      obtain ⟨h1, h2⟩ := h p.1
      rw [abs_le]
      constructor <;> cases abs_cases (c - 1) <;> cases abs_cases (C' - 1) <;> linarith
    exact (C.l2Rep Wh DrE D2rE 0).eigen_of_range (u := u) (η := η) hb
      (Eventually.of_forall fun p => h p.1) i
  sigDR_le n a u η B h := by
    rw [hR]
    have hB : 0 ≤ B := (abs_nonneg _).trans (h 0)
    exact norm_l2Mat_le ((C.l2Rep Wh DrE D2rE 0).ortho n)
      ⟨((hdr n a u η).comp measurable_fst).aestronglyMeasurable, Eventually.of_forall fun p => h p.1⟩ hB
  bessel n := by
    rw [hR]
    intro g B hgm hg
    exact ⟨hs_le_integral_μT (Wh := Wh) n hgm hg, trace_eq_integral_μT (Wh := Wh) n hgm hg⟩
  Ept_of n u η h1 h2 := by
    rw [hR] at h1 h2 ⊢
    exact fun ω => ⟨(hC2 n u η ω).1, (hC2 n u η ω).2, fun a => h1 a ω, fun a b => h2 a b ω⟩

/-! ### The inputs `D_meas`, `dens`, `vol_ball` discharged -/

/-- `|B_A| ≤ C_vA^d` for `A ≥ 1` (Lebesgue measure of a ball in `ℝ^d`). -/
theorem vol_ball_le (d : ℕ) : ∃ Cv : ℝ, ∀ A : ℝ, 1 ≤ A →
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) A) ≤ ENNReal.ofReal (Cv * A ^ d) := by
  refine ⟨(volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal, fun A hA => ?_⟩
  rw [Measure.addHaar_closedBall _ _ (by linarith), finrank_euclideanSpace_fin]
  have hv : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      ENNReal.ofReal (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  rw [hv, ← ENNReal.ofReal_mul (by positivity), mul_comm, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

/-- **(V1), density bound, from `gd-lem:christ`**: for designs in a bounded set `D`, an even `f₀` with the ratio
bound `f₀(ω) ≤ C_F(1+|ζ|)^M f₀(ω−ζ)`, and injective designs, `D_n = k_{T_n}f₀ ≤ C₀` uniformly in `n`. -/
theorem P1CovData.dens_of_christ [Nontrivial (EuclideanSpace ℝ (Fin d))] (C : P1CovData q N d)
    {Dset : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded Dset) (CF Mx : ℝ) (hCF : 0 ≤ CF)
    (hratio : ∀ ω ζ, C.f0 ω ≤ CF * (1 + ‖ζ‖) ^ Mx * C.f0 (ω - ζ)) (hfe : ∀ ω, C.f0 (-ω) = C.f0 ω)
    (hx : ∀ n, Function.Injective (C.x n)) (hxD : ∀ n j, C.x n j ∈ Dset) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀ := by
  classical
  obtain ⟨C₀, hC₀, h⟩ := GaussianLean.Christoffel.christDens_le hD CF Mx hCF
  refine ⟨C₀, hC₀, fun n ω => ?_⟩
  exact (MLEJets.Gdhs.gramDens_facts hC₀ C.f0_pos hfe C.f0_meas C.f0_int
    (fun T hT => h C.f0 C.f0_pos C.f0_meas hratio T hT) (C.x n) (hx n) (hxD n)).2.1 ω

/-- **(V3), `Δ²∫m²dμ_T ≤ C`, from `lem:gdhs`(d)** for radial non-increasing envelopes `m_a = ψ_a(|·|) ∈ [0,1]`,
designs in a bounded set (`gd-lem:christ` setting) and the norming bound `Δ_{aa}²J_a ≤ C` of `pa-lem:verify`(iii),
`J_a = ∫_{|ω| < K_n^{1/d}} m_a²`. -/
theorem P1CovData.L2_of_gdhs [Nontrivial (EuclideanSpace ℝ (Fin d))] (C : P1CovData q N d)
    {Dset : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded Dset) (CF Mx : ℝ) (hCF : 0 ≤ CF)
    (hratio : ∀ ω ζ, C.f0 ω ≤ CF * (1 + ‖ζ‖) ^ Mx * C.f0 (ω - ζ)) (hfe : ∀ ω, C.f0 (-ω) = C.f0 ω)
    (hx : ∀ n, Function.Injective (C.x n)) (hxD : ∀ n j, C.x n j ∈ Dset) (hK : ∀ n, 1 ≤ C.K n)
    (ψ : Fin q → ℝ → ℝ) (hψ : ∀ a, Antitone (ψ a)) (hψ0 : ∀ a t, 0 ≤ ψ a t) (hψ1 : ∀ a t, ψ a t ≤ 1)
    (hm : ∀ a ω, m a ω = ψ a ‖ω‖) (Δ : ℕ → Fin q → ℝ) (Jm : ℕ → Fin q → ℝ)
    (hJm : ∀ n a, Jm n a = ∫ ω in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((C.K n : ℝ) ^ ((d : ℝ)⁻¹)),
      m a ω ^ 2)
    (hnorm : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, Δ n a ^ 2 * Jm n a ≤ C') :
    ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a,
      ∫⁻ ω, ENNReal.ofReal ((Δ n a * m a ω) ^ 2) ∂(volume.withDensity (C.DT n)) ≤ ENNReal.ofReal C' := by
  obtain ⟨C₀, -, h⟩ := MLEJets.Gdhs.gdhs_d_paper hD CF Mx hCF
  obtain ⟨Cn, hCn⟩ := hnorm
  set K' : ℝ≥0∞ := max (ENNReal.ofReal C₀) (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹
  have hK' : K' ≠ ⊤ := max_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.2 (Metric.measure_ball_pos volume _ one_pos).ne')
  refine ⟨K'.toReal * Cn, hCn.mono fun n hn a => ?_⟩
  have hanti : Antitone fun t => ENNReal.ofReal (ψ a t ^ 2) := fun s t hst =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hψ0 a t) (hψ a hst) 2)
  have h1 := (h C.f0 C.f0_pos hfe C.f0_meas C.f0_int hratio (C.x n) (hx n) (hxD n) (hK n)).1 _ hanti
  rw [finrank_euclideanSpace_fin] at h1
  have hmeas : Measurable fun ω : EuclideanSpace ℝ (Fin d) => m a ω ^ 2 := by
    simp_rw [hm]; exact (((hψ a).measurable).comp measurable_norm).pow_const 2
  have hint : IntegrableOn (fun ω => m a ω ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((C.K n : ℝ) ^ ((d : ℝ)⁻¹))) volume := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_ball_lt_top.ne hmeas.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [hm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hψ0 a _) (hψ1 a _)
  have hJ : ∫⁻ ω in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((C.K n : ℝ) ^ ((d : ℝ)⁻¹)),
      ENNReal.ofReal (ψ a ‖ω‖ ^ 2) = ENNReal.ofReal (Jm n a) := by
    rw [hJm, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => sq_nonneg _)]
    simp_rw [hm]
  calc ∫⁻ ω, ENNReal.ofReal ((Δ n a * m a ω) ^ 2) ∂(volume.withDensity (C.DT n))
      = ENNReal.ofReal (Δ n a ^ 2) * ∫⁻ ω, ENNReal.ofReal (ψ a ‖ω‖ ^ 2) ∂(volume.withDensity (C.DT n)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ω => ?_
        rw [hm, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    _ ≤ ENNReal.ofReal (Δ n a ^ 2) * (K' * ENNReal.ofReal (Jm n a)) := by
        rw [← hJ]; exact mul_le_mul_right h1 _
    _ = K' * ENNReal.ofReal (Δ n a ^ 2 * Jm n a) := by
        rw [ENNReal.ofReal_mul (sq_nonneg _)]; ring
    _ ≤ K' * ENNReal.ofReal Cn := mul_le_mul_right (ENNReal.ofReal_le_ofReal (hn a)) _
    _ = ENNReal.ofReal (K'.toReal * Cn) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK']

/-- **The remaining inputs of `pa-lem:verify` for the `L²` representation** on `𝒰 × H`: the symbol bounds (V2)
(`range`, `symb`: `1 + r ∈ [c,C]`, `|∂_{u_a}r| ≤ C_bΔ_{aa}m_a`, `|∂²r| ≤ C_bΔΔmm`, from `ass:score`), the envelope
facts (V3) (`m_bd`, `Δ_nonneg`, `L2`: `Δ²∫m²dμ_T ≤ C`, `lem:gdhs`(d)), `1 ≤ C_*`, the balls, and (N), (B) in atom
form. -/
structure P1SymbInputs (M : Model Ω q N d) (C : P1CovData q N d)
    (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (Cs : ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop where
  balls : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n
  range : ∃ c C' : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ ω,
    c ≤ 1 + C.rE n u η ω ∧ 1 + C.rE n u η ω ≤ C'
  one_le_Cs : 1 ≤ Cs
  symb : ∃ Cb : ℝ, 0 ≤ Cb ∧ Cb ≤ Cs ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
    (∀ a ω, |DrE n u η ω (Pi.single a 1)| ≤ Cb * (M.Δ n a * m a ω)) ∧
    ∀ a b ω, |D2rE n a u η ω (Pi.single b 1)| ≤ Cb * ((M.Δ n a * m a ω) * (M.Δ n b * m b ω))
  m_bd : ∀ a ω, 0 ≤ m a ω ∧ m a ω ≤ 1
  Δ_nonneg : ∀ n a, 0 ≤ M.Δ n a
  L2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a,
    ∫⁻ ω, ENNReal.ofReal ((M.Δ n a * m a ω) ^ 2) ∂(volume.withDensity (C.DT n)) ≤ ENNReal.ofReal C'
  nuis : HN1 M.R 𝒰 H ∧ HN2 M.R 𝒰 H
  base : HB M.R H

/-- `P1VerifyInputs` from the density bound and the symbol inputs (`D_meas`, `vol_ball` proved). -/
theorem p1VerifyInputs_of (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀)
    (I : P1SymbInputs M C DrE D2rE m Cs 𝒰 H) :
    P1VerifyInputs M C.DT m Cs C.rE (fun n a u η ω => DrE n u η ω (Pi.single a 1))
      (fun n a b u η ω => D2rE n a u η ω (Pi.single b 1)) 𝒰 H where
  D_meas := C.measurable_DT
  dens := hdens
  vol_ball := vol_ball_le d
  balls := I.balls
  range := I.range
  one_le_Cs := I.one_le_Cs
  symb := I.symb
  m_bd := I.m_bd
  Δ_nonneg := I.Δ_nonneg
  L2 := I.L2
  nuis := I.nuis
  base := I.base

/-- (N), (B) of `P1SymbInputs` hold for the sets of the construction (`toRep … 𝒰 H`). -/
theorem nuis_base_toRep (hR : M.R = C.toRep Wh DrE D2rE M.Δ m Cs 𝒰 H kl₁ kl₂) :
    (HN1 M.R 𝒰 H ∧ HN2 M.R 𝒰 H) ∧ HB M.R H := by
  rw [hR]
  exact ⟨⟨⟨0, Eventually.of_forall fun n u hu η hη => ⟨hu, hη⟩⟩,
    ⟨0, Eventually.of_forall fun n u hu η hη => ⟨hu, hη⟩⟩⟩, fun η hη => hη⟩

/-- **`pa-lem:verify` for the Part 1 model on an arbitrary design, `L²` route**: `VerifyLemma M` for a model whose
representation is `C.toRep`, from the `C²` regularity of the symbol, the density bound (e.g. `dens_of_christ`) and
the symbol inputs on `𝒰ₙ × H_∘` (every admissible `H_∘`) and, under `ass:ident`, on `𝒰ₙ' × H` with (P). -/
theorem verifyLemma_p1L2 (hR : M.R = C.toRep Wh DrE D2rE M.Δ m Cs 𝒰 H kl₁ kl₂)
    (hdr : ∀ n a u η, Measurable fun ω => DrE n u η ω (Pi.single a 1))
    (hC2 : ∀ n u η ω, HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u ∧
      ∀ a, HasFDerivAt (fun v => DrE n v η ω (Pi.single a 1)) (D2rE n a u η ω) u)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀)
    (hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1SymbInputs M C DrE D2rE m Cs M.𝒰 Hc)
    (hglob : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀ ∧ P1SymbInputs M C DrE D2rE m Cs M.𝒰θ H) :
    VerifyLemma M :=
  verifyLemma_of_link (p1VerifyLink_toRep hR hdr hC2)
    (fun Hc h1 h2 h3 h4 h5 h6 h7 => p1VerifyInputs_of hdens (hmain Hc h1 h2 h3 h4 h5 h6 h7))
    (fun H H₁ h1 h2 h3 h4 h5 h6 h7 h8 =>
      ⟨(hglob H H₁ h1 h2 h3 h4 h5 h6 h7 h8).1, p1VerifyInputs_of hdens (hglob H H₁ h1 h2 h3 h4 h5 h6 h7 h8).2⟩)

end MLEJets.Bridge

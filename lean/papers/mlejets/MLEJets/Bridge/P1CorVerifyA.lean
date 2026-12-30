import MLEJets.Bridge.P1InfoWitness
import MLEJets.LowerPaper
import MLEJets.GdhsPaper
import MLEJets.Bridge.P1FieldIvModel

/-!
# `cor:verify`(a) on the concrete Part 1 model: `τ` and one boundary coordinate, on `ass:design` designs

Paper: `supp/part1.tex`, Corollary `cor:verify`(a) (l.243-262), proof via `thm:gdlan`(a) (l.376-385).

General (any `q`):
* `P1CovData.restr C J`: the one-parameter submodel `u ↦ F(u e_J)` of Part 1 covariance data; its information
  is the `(J,J)` entry of the full information (`restr_info`).
* `P1ScoreFamily.sc`: the score `∂_a log f` at the truth; `dSig_truth`, `Sig_truth`: the matrices at the truth.
* `Iθ_cross_of_unit`: for a scale coordinate `a` (`s_a ≡ 1`), `I_{ab} = I_{ba} = ½tr(Σ⁻¹Σ'_b) = ½∫s_b dμ_T`
  (`integral_mul_gramDens`), and `I_{aa} = K/2` (`Iθ_self_of_unit`).
* `Iθ_cross_bound`: `|∫s_b dμ_T| ≤ C√n` for a coordinate of order `d/2` on designs in a bounded `D`
  (`lem:gdhs`(d), `gdhs_d_paper`).
* `Iθ_boundary_limit`: `I_{JJ}/log n → κ` on `ass:design` designs (`gd-cor:universal`, `gd_cor_universal_paper` on
  the submodel `restr`).

Paper-specific:
* `cor_verify_a_boundary`: for `P1ScoreFamily 2`, `τ` (`s_τ ≡ 1`) and one boundary coordinate `θ`
  (`|ω|^d s_θ² → A > 0`), on `ass:design` designs of `n` points: `Iₙ,ττ = n/2`, `Iₙ,θθ/log n → κ`,
  `ΔₙIₙΔₙ → 1` with the paper's `Δₙ = diag((n/2)^{-1/2}, (κ log n)^{-1/2})` (eventually), and `ass:info`
  (`InfoAss`) for the model, through `cor_verify_info` (`infoAss_corDelta`, designs of `n + k` points).
* `P1ScoreLocal'.cor_verify_a_main1b`: the same on the model of `genmle_paper_F5` (`retΘ` extension, designs
  `T_{n+1}`), `ass:info` derived, and the maximum-likelihood clause of `thm:main1`(b); `ass:ident` (`lem:gdkl`) kept
  as the named input `hid`.

Scope: `σ_θ` constant (the radial `gd-ass:boundary` of `gd_cor_universal_paper`), hence one boundary coordinate
(with constant `σ_j`, `𝒜` has rank one, so a second boundary coordinate would violate `𝒜 ≻ 0`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric

set_option linter.unusedSectionVars false

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### The one-parameter submodel along a coordinate -/

/-- `t ↦ t e_J` as a continuous linear map `ℝ¹ → ℝ^q`. -/
noncomputable def embJ {q : ℕ} (J : Fin q) : (Fin 1 → ℝ) →L[ℝ] (Fin q → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight (Pi.single J 1)

@[simp] lemma embJ_apply {q : ℕ} (J : Fin q) (u : Fin 1 → ℝ) : embJ J u = u 0 • Pi.single J 1 := rfl

lemma embJ_single {q : ℕ} (J : Fin q) : embJ J (Pi.single 0 1) = Pi.single J 1 := by simp

lemma embJ_smul_single {q : ℕ} (J : Fin q) (t : ℝ) : embJ J (t • Pi.single 0 1) = t • Pi.single J 1 := by simp

namespace P1CovData

variable {q : ℕ} (C : P1CovData q N d)

/-- **The submodel along `e_J`**: `F'(u) = F(u₀e_J)`. -/
noncomputable def restr (J : Fin q) : P1CovData 1 N d where
  K := C.K
  x := C.x
  η0 := C.η0
  F n u η := C.F n (embJ J u) η
  f0 := C.f0
  F_zero n := by simp only [map_zero]; exact C.F_zero n
  f0_pos := C.f0_pos
  f0_meas := C.f0_meas
  F_int n u η := C.F_int n _ η
  F_meas n u η := C.F_meas n _ η

/-- The derivative symbols of the submodel. -/
noncomputable def restrDrE (J : Fin q) (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) :
    ℕ → (Fin 1 → ℝ) → N → E → ((Fin 1 → ℝ) →L[ℝ] ℝ) :=
  fun n u η ω => (DrE n (embJ J u) η ω).comp (embJ J)

lemma restrDrE_single (J : Fin q) (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (n : ℕ)
    (u : Fin 1 → ℝ) (η : N) (ω : E) (b : Fin 1) :
    restrDrE J DrE n u η ω (Pi.single b 1) = DrE n (embJ J u) η ω (Pi.single J 1) := by
  rw [Subsingleton.elim b 0]; simp [restrDrE]

/-- **The information of the submodel is the `(J,J)` entry.** -/
theorem restr_info (J : Fin q) (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (n : ℕ) (η : N) :
    ((C.restr J).toCovData hx (fun n u η ω => hpos n _ η ω) (restrDrE J DrE)).info n η 0 0 =
      (C.toCovData hx hpos DrE).info n η J J := by
  have hS : (C.restr J).Sig n 0 η = C.Sig n 0 η := by
    simp only [P1CovData.Sig, restr, map_zero]
  have hdS : (C.restr J).dSigE (restrDrE J DrE) n η 0 = C.dSigE DrE n η J := by
    simp only [P1CovData.dSigE, restrDrE_single, map_zero]; rfl
  simp only [CovData.info, of_apply, P1CovData.toCovData]
  rw [hS, hdS]
  rfl

end P1CovData


/-- **`gd-ass:boundary` (score part) for a single coordinate** (the conditions on the other coordinates are void). -/
lemma boundaryScoreAss_one {s : E → ℝ} {A : ℝ} (hdiff : Differentiable ℝ s) (hbdd : ∃ C, ∀ ω, |s ω| ≤ C)
    (hgrad : ∃ C, ∀ ω, ‖fderiv ℝ s ω‖ ≤ C * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * s ω ^ 2 - A| ≤ η) :
    Part1Lower.BoundaryScoreAss d 1 0 (fun _ => s) (fun _ => (d : ℝ) / 2) A where
  diff _ := hdiff
  bdd := let ⟨C, h⟩ := hbdd; ⟨C, fun _ ω => h ω⟩
  γJ := rfl
  γa a ha := (ha (Subsingleton.elim a 0)).elim
  grad := let ⟨C, h⟩ := hgrad; ⟨C, fun _ ω => h ω⟩
  limJ := hlim
  env := ⟨0, fun a ha => (ha (Subsingleton.elim a 0)).elim⟩
  blow := ⟨1, one_pos, Eventually.of_forall fun K a ha => (ha (Subsingleton.elim a 0)).elim⟩
  gram := ⟨1, one_pos, Eventually.of_forall fun K x => by
    have : IsEmpty {i : Fin 1 // i ≠ 0} := ⟨fun i => i.2 (Subsingleton.elim _ _)⟩
    simp [dotProduct, Finset.univ_eq_empty]⟩

namespace P1ScoreFamily

variable {q : ℕ} (P : P1ScoreFamily q N d)

/-- The score `∂_a log f_{ϑ,η}` at the truth. -/
noncomputable def sc (a : Fin q) (ω : E) : ℝ := P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)

lemma DrE_one_truth (n : ℕ) (a : Fin q) (ω : E) : P.DrE one n 0 P.η0 ω (Pi.single a 1) = P.sc a ω := by
  rw [DrE_single, p3Loc_zero, div_self (exp_pos _).ne', one_mul]; simp [one, sc]

lemma Sig_truth (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (n : ℕ) :
    ((P.cov K x one).toCovData hx (fun _ _ _ _ => exp_pos _) (P.DrE one)).Sig n 0 P.η0 =
      specCov volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) := by
  simp [P1CovData.toCovData, P1CovData.Sig, cov, p3Loc_zero]

lemma dSig_truth (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (n : ℕ)
    (a : Fin q) :
    ((P.cov K x one).toCovData hx (fun _ _ _ _ => exp_pos _) (P.DrE one)).dSig n P.η0 a =
      specCov volume (x n) (fun ω => P.sc a ω * Real.exp (P.ℓ P.θ0 P.η0 ω)) := by
  simp only [P1CovData.toCovData, P1CovData.dSigE, P.DrE_one_truth]; rfl

lemma Iθ_eq (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (n : ℕ) (a b : Fin q) :
    P.Iθ K x hx n a b =
      ((specCov volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)))⁻¹ *
        specCov volume (x n) (fun ω => P.sc a ω * Real.exp (P.ℓ P.θ0 P.η0 ω)) *
        (specCov volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)))⁻¹ *
        specCov volume (x n) (fun ω => P.sc b ω * Real.exp (P.ℓ P.θ0 P.η0 ω))).trace / 2 := by
  simp only [Iθ, CovData.info, of_apply]
  rw [P.Sig_truth, P.dSig_truth, P.dSig_truth]
  rfl

lemma sc_abs_le (a : Fin q) (ω : E) : |P.sc a ω| ≤ P.Cℓ * wN (P.γ a) ‖ω‖ :=
  P.b1 P.θ0 P.θ0_mem P.η0 P.η0_mem a ω

lemma sc_meas (a : Fin q) : Measurable (P.sc a) := P.measD P.θ0 P.η0 a

lemma integrable_sc_mul (a : Fin q) : Integrable fun ω : E => P.sc a ω * Real.exp (P.ℓ P.θ0 P.η0 ω) := by
  refine (P.integrable_exp P.θ0 P.η0).bdd_mul (c := P.Cℓ) (P.sc_meas a).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact (P.sc_abs_le a ω).trans (mul_le_of_le_one_right P.Cℓ_nonneg (wN_le_one (P.γ_nonneg a) _))

lemma specCov_det_unit (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (n : ℕ) :
    IsUnit (specCov volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω))).det := by
  have hpd := ((P.cov K x one).toCovData hx (fun _ _ _ _ => exp_pos _) (P.DrE one)).Sig_pd n 0 P.η0
  rw [P.Sig_truth] at hpd
  exact (Matrix.isUnit_iff_isUnit_det _).1 hpd.isUnit

/-- **Information about a scale coordinate against any coordinate**: if `s_a ≡ 1` then
`I_{ab} = I_{ba} = ½∫s_b dμ_T`, `μ_T = k_Tf₀ dω`. -/
theorem Iθ_cross_of_unit (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (n : ℕ)
    {a : Fin q} (hu : ∀ ω, P.sc a ω = 1) (b : Fin q) :
    P.Iθ K x hx n a b = (∫ ω, P.sc b ω * gramDens volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) ω) / 2 ∧
      P.Iθ K x hx n b a =
        (∫ ω, P.sc b ω * gramDens volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) ω) / 2 := by
  have hdet := P.specCov_det_unit K x hx n
  have ha : (fun ω => P.sc a ω * Real.exp (P.ℓ P.θ0 P.η0 ω)) = fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω) := by
    funext ω; rw [hu, one_mul]
  have hint := integral_mul_gramDens (μ := volume) (x n) (P.integrable_sc_mul b)
  set S := specCov volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω))
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
  refine ⟨?_, ?_⟩
  · rw [P.Iθ_eq, ha, hint, hinv, Matrix.one_mul]
  · rw [P.Iθ_eq, ha, hint, Matrix.mul_assoc _ S⁻¹ S, hinv, Matrix.mul_one]

/-- **Information about a scale coordinate**: if `s_a ≡ 1` then `I_{aa} = K/2`. -/
theorem Iθ_self_of_unit (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (n : ℕ)
    {a : Fin q} (hu : ∀ ω, P.sc a ω = 1) : P.Iθ K x hx n a a = K n / 2 := by
  have hdet := P.specCov_det_unit K x hx n
  have ha : (fun ω => P.sc a ω * Real.exp (P.ℓ P.θ0 P.η0 ω)) = fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω) := by
    funext ω; rw [hu, one_mul]
  set S := specCov volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω))
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
  rw [P.Iθ_eq, ha, hinv, Matrix.one_mul, hinv, Matrix.trace_one, Fintype.card_fin]

/-- `f₀ ω ≤ (C₀/c₀)(1+|ζ|)^s f₀(ω-ζ)` (from the two-sided power bounds). -/
lemma f0_ratio : ∀ ω ζ : E, Real.exp (P.ℓ P.θ0 P.η0 ω) ≤
    P.C0 / P.c0 * (1 + ‖ζ‖) ^ P.s * Real.exp (P.ℓ P.θ0 P.η0 (ω - ζ)) := by
  have hs2 : 2 * (P.s / 2) = P.s := by ring
  have hs0 : 0 ≤ P.s / 2 := by have := P.s_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hr := Taper.densityRatio_of_power (f := fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω)) P.c0_pos hs0
    (Real.measurable_exp.comp (P.meas _ _)) (fun ω => by rw [hs2]; exact P.lo ω) (fun ω => by rw [hs2]; exact P.hi ω)
  intro ω ζ
  have h := hr.ratio ω (ω - ζ)
  rwa [sub_sub_cancel, hs2] at h

/-- **`lem:gdhs`(d) for a coordinate of order `d/2`**: `|∫s_b dμ_T| ≤ C√n` for every design of `n ≥ 1` distinct
points in a bounded `D` (`gdhs_d_paper`). -/
theorem sc_gramDens_bound (hd : 0 < d) {D : Set E} (hD : Bornology.IsBounded D) (b : Fin q)
    (hγ : P.γ b = (d : ℝ) / 2) :
    ∃ C : ℝ, ∀ {n : ℕ} (x : Fin n → E), Function.Injective x → (∀ j, x j ∈ D) → 1 ≤ n →
      |∫ ω, P.sc b ω * gramDens volume x (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) ω| ≤ C * √n := by
  have : NeZero d := ⟨hd.ne'⟩
  set f : E → ℝ := fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω) with hf
  have hCF : 0 ≤ P.C0 / P.c0 := div_nonneg P.C0_pos.le P.c0_pos.le
  obtain ⟨C₀, hC₀, hmain⟩ := Gdhs.gdhs_d_paper (d := d) hD (P.C0 / P.c0) P.s hCF
  have hfm : Measurable f := Real.measurable_exp.comp (P.meas _ _)
  have hfi : Integrable f := P.integrable_exp _ _
  set Mx : ENNReal := max (ENNReal.ofReal C₀) (volume (ball (0 : Freq d) 1))⁻¹ with hMx
  have hMx : Mx ≠ ⊤ := (max_lt ENNReal.ofReal_lt_top
    (ENNReal.inv_lt_top.2 (measure_ball_pos _ _ one_pos))).ne
  set c := Taper.ballRpowConst (Freq d) (-((d : ℝ) / 2))
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  refine ⟨Mx.toReal * (P.Cℓ * c), fun {n} x hx hxD hn => ?_⟩
  obtain ⟨-, h2, -, -⟩ := hmain f (fun _ => exp_pos _) (fun ω => by simp only [hf]; rw [P.even]) hfm hfi
    (fun ω ζ => P.f0_ratio ω ζ) x hx hxD hn
  have hfin : (Module.finrank ℝ (Freq d) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hg := h2 (γ := (d : ℝ) / 2) (B := P.Cℓ) (P.sc b) (by positivity)
    (by rw [hfin]; have : (0 : ℝ) < d := (by exact_mod_cast hd); linarith) P.Cℓ_nonneg
    (fun ω => by
      have h := P.sc_abs_le b ω
      rwa [hγ, wN, abs_norm] at h)
  have hexp : (n : ℝ) ^ (1 - (d : ℝ) / 2 / (Module.finrank ℝ (Freq d) : ℝ)) = √n := by
    rw [hfin, Real.sqrt_eq_rpow]
    congr 1
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp; ring
  rw [hexp] at hg
  have hgd0 : ∀ ω, 0 ≤ gramDens volume x f ω := gramDens_nonneg x (fun _ => (exp_pos _).le) hfi
  have hlin : ∫⁻ ω, ENNReal.ofReal ‖P.sc b ω * gramDens volume x f ω‖ =
      ∫⁻ ω, ENNReal.ofReal |P.sc b ω| ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDens volume x f ω)) := by
    rw [lintegral_withDensity_eq_lintegral_mul (μ := volume)
      (f := fun ω => ENNReal.ofReal (gramDens volume x f ω))
      (ENNReal.measurable_ofReal.comp (measurable_gramDens x hfm))
      (g := fun ω => ENNReal.ofReal |P.sc b ω|) (ENNReal.measurable_ofReal.comp (P.sc_meas b).abs)]
    refine lintegral_congr fun ω => ?_
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [← ENNReal.ofReal_mul (hgd0 ω), Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgd0 ω), mul_comm]
  have h1 := norm_integral_le_lintegral_norm (μ := volume) fun ω => P.sc b ω * gramDens volume x f ω
  rw [hlin, Real.norm_eq_abs] at h1
  refine h1.trans ?_
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hMx ENNReal.ofReal_ne_top) hg).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by have := P.Cℓ_nonneg; positivity)]
  ring

/-- The score at the truth is even (the spectral densities are even in `ω`). -/
lemma sc_even (a : Fin q) (ω : E) : P.sc a (-ω) = P.sc a ω := by
  have h1 := P.d1 P.θ0 P.η0 (-ω)
  have e : (fun t => P.ℓ t P.η0 (-ω)) = fun t => P.ℓ t P.η0 ω := funext fun t => P.even t P.η0 ω
  rw [e] at h1
  simp only [sc]
  rw [h1.unique (P.d1 P.θ0 P.η0 ω)]


/-- **`gd-cor:universal` for one coordinate of the family** (`gd_cor_universal_paper` applied to the submodel along
`e_J`, `P1CovData.restr`): on designs of `n` distinct points in `D` satisfying `ass:design`, under
`gd-ass:boundary` for the score `s_J` (coordinate of order `d/2`, `|ω|^ds_J² → A`) and for `f₀`,
`I_{n,JJ}/log n → κ = |D̄|A|S^{d-1}|/{2d(2π)^d}`. -/
theorem Iθ_boundary_limit (hd : 0 < d) (J : Fin q) {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n))
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hxD : ∀ n j, x n j ∈ D) (hdes : Part1Lower.AssDesign D x)
    {A : ℝ} (hA : 0 ≤ A)
    (hB : Part1Lower.BoundaryScoreAss d 1 0 (fun _ => P.sc J) (fun _ => (d : ℝ) / 2) A)
    {β : ℝ} (hDen : Part1Lower.BoundaryDensityAss d (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) β) :
    Tendsto (fun n : ℕ => P.Iθ (fun n => n) x hx n J J / Real.log n) atTop
      (𝓝 ((volume (closure D)).toReal * A * Part1Lower.Vd d / (2 * d * (2 * π) ^ d))) := by
  have H := Part1Lower.gd_cor_universal_paper hd 0 hB hA (fun _ ω => P.sc_even J ω) ((P.cov (fun n => n) x one).restr J) hDen
    (fun ω => by show Real.exp _ = Real.exp _; rw [P.even]) hx (fun n u η ω => exp_pos _)
    (DrE := P1CovData.restrDrE J (P.DrE one))
    (fun n u η ω => (P.hC2 (fun n => n) x one n (embJ J u) η ω).1.comp u (embJ J).hasFDerivAt) (fun n η a => by
      simp only [P1CovData.restrDrE_single, map_zero]; exact P.hdr one n J 0 η)
    (fun n η a => by
      obtain ⟨ε, hε, b, hb, hbd⟩ := P.hdom (fun n => n) x one n η J
      refine ⟨ε, hε, b, hb, fun ω t ht => ?_⟩
      rw [P1CovData.restrDrE_single, Subsingleton.elim a 0, embJ_smul_single]
      exact hbd ω t ht)
    (fun n b ω => by
      rw [P1CovData.restrDrE_single, map_zero]; exact P.DrE_one_truth n J ω)
    hD hfr hvol (fun n => rfl) hxD hdes
  refine H.1.congr fun n => ?_
  have h := (P.cov (fun n => n) x one).restr_info J hx (fun _ _ _ _ => exp_pos _) (P.DrE one) n P.η0
  exact congrArg (· / Real.log n) h

/-- `J_{n,a} ≤ |B₁|n` for an order-`0` coordinate on designs of `n ≥ 1` points. -/
lemma Jm_le_order0 (a : Fin q) (hγ : P.γ a = 0) (n : ℕ) (hn : 1 ≤ n) :
    P.Jm (fun n => n) n a ≤ volume.real (ball (0 : E) 1) * n := by
  have hK1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR : 0 < (n : ℝ) ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos (by linarith) _
  have hm : ∀ ω : E, P.m a ω ^ 2 = 1 := fun ω => by simp [m, wN, hγ]
  simp only [Jm, hm, setIntegral_const, smul_eq_mul, mul_one]
  rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hR, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simpa using hK1
  · rw [inv_mul_cancel₀ (by exact_mod_cast h.ne'), Real.rpow_one]

/-- `J_{n,a} ≤ K(1 + log n/d)` for a coordinate of the boundary order `d/2` (`lintegral_ball_inv_dim_le`). -/
lemma Jm_le_half (hd : 0 < d) (a : Fin q) (hγ : P.γ a = (d : ℝ) / 2) (n : ℕ) (hn : 1 ≤ n) :
    P.Jm (fun n => n) n a ≤ max (volume.real (ball (0 : E) 1)) (d * volume.real (ball (0 : E) 1)) *
      (1 + Real.log n / d) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hK1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  set R := (n : ℝ) ^ ((d : ℝ)⁻¹)
  have hR : 1 ≤ R := Real.one_le_rpow hK1 (by positivity)
  have hm : ∀ ω : E, P.m a ω ^ 2 = (1 + ‖ω‖) ^ (-(d : ℝ)) := fun ω => by
    simp only [m, wN, hγ, abs_norm]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  have hlog : Real.log R = Real.log n / d := by
    rw [Real.log_rpow (by linarith)]; field_simp
  have hb := GaussianLean.lintegral_ball_inv_dim_le (volume : Measure (EuclideanSpace ℝ (Fin d))) hR
  rw [finrank_euclideanSpace_fin, hlog] at hb
  simp only [Jm, hm]
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω : E => (1 + ‖ω‖) ^ (-(d : ℝ)))
    (Eventually.of_forall fun ω => by positivity) (Measurable.aestronglyMeasurable (by fun_prop))]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans (le_of_eq ?_)
  rw [ENNReal.toReal_ofReal]
  have : 0 ≤ Real.log n := Real.log_nonneg hK1
  have : 0 ≤ volume.real (ball (0 : E) 1) := measureReal_nonneg
  positivity

/-- The norming of `cor:verify`(a) with one boundary coordinate: `diag((n/2)^{-1/2}, (κ log n)^{-1/2})`, made
positive for small `n` (`max · 1`; it equals the paper's norming once `log n ≥ 1`). -/
noncomputable def corDelta (κ : ℝ) (n : ℕ) : Fin 2 → ℝ :=
  ![√(2 / max (n : ℝ) 1), 1 / √(κ * max (Real.log n) 1)]

lemma corDelta_eventually (κ : ℝ) :
    ∀ᶠ n : ℕ in atTop, corDelta κ n = ![√(2 / n), 1 / √(κ * Real.log n)] := by
  have hL : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hL, eventually_ge_atTop 1] with n hn hn1
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  simp only [corDelta, max_eq_left h1, max_eq_left hn]

/-- **`ass:info` from the limit `ΔₙIₙΔₙ → 1`** (via `cor_verify_info`) for designs of `K n = n + k` points, with the
norming `corDelta κ (n + k)`: the bound `Δ²J ≤ C` from `Jm_le_order0` (for `τ`) and `Jm_le_half` (for `θ`). -/
theorem infoAss_corDelta (P : P1ScoreFamily 2 N d) (hd : 0 < d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E)
    (hx : ∀ n, Function.Injective (x n)) (k : ℕ) (hK : ∀ n, K n = n + k)
    (hγ0 : P.γ 0 = 0) (hγ1 : P.γ 1 = (d : ℝ) / 2) {κ : ℝ} (hκ : 0 < κ)
    (hconv : ∀ a b, Tendsto (fun n => corDelta κ (n + k) a * P.Iθ K x hx n a b * corDelta κ (n + k) b) atTop
      (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ) a b)))
    (Θ : Set (Fin 2 → ℝ)) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) 2 N)
    (trE2 kl₁ kl₂ : ℕ → (Fin 2 → ℝ) → ℝ) :
    InfoAss (P.model K x hx Θ Dset O trE2 kl₁ kl₂) := by
  have hV : 0 < volume.real (ball (0 : E) 1) := by
    show 0 < ((volume : Measure E) (ball (0 : E) 1)).toReal
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hL : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n + k : ℕ) :=
    tendsto_add_atTop_nat k |>.eventually
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)
  have hDev : ∀ᶠ n : ℕ in atTop, corDelta κ (n + k) = ![√(2 / (n + k : ℕ)), 1 / √(κ * Real.log (n + k : ℕ))] :=
    tendsto_add_atTop_nat k |>.eventually (corDelta_eventually κ)
  have hJm : ∀ n a, P.Jm K n a = P.Jm (fun n => n) (n + k) a := fun n a => by simp only [Jm, hK]
  set K₀ := max (volume.real (ball (0 : E) 1)) (d * volume.real (ball (0 : E) 1))
  have hK₀ : 0 ≤ K₀ := le_max_of_le_left hV.le
  refine Partials19b.cor_verify_info (P.model K x hx Θ Dset O trE2 kl₁ kl₂)
    (fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0) (fun _ _ => rfl)
    (Δ' := fun n => corDelta κ (n + k)) (Γ := 1) (fun n a => ?_) hconv (fun a => one_apply_eq a) PosDef.one
    (C := 2 * volume.real (ball (0 : E) 1) + K₀ * (1 + 1 / d) / κ + 1) (by positivity) ?_ trivial
  · fin_cases a
    · show 0 < √(2 / max ((n + k : ℕ) : ℝ) 1)
      exact Real.sqrt_pos.2 (by positivity)
    · show 0 < 1 / √(κ * max (Real.log (n + k : ℕ)) 1)
      have : 0 < κ * max (Real.log (n + k : ℕ)) 1 := mul_pos hκ (lt_max_of_lt_right one_pos)
      positivity
  · filter_upwards [hDev, hL, eventually_ge_atTop 1] with n hn hLn hn1 a
    set m := n + k with hm
    have hm1 : 1 ≤ m := by omega
    have hn0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hLp : 0 < Real.log m := by linarith
    show corDelta κ m a ^ 2 * P.Jm K n a ≤ _
    have hrest : 0 ≤ K₀ * (1 + 1 / d) / κ := by positivity
    rw [hn, hJm]
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [Real.sq_sqrt (by positivity)]
      have hJ := P.Jm_le_order0 0 hγ0 m hm1
      have : 2 / (m : ℝ) * P.Jm (fun n => n) m 0 ≤ 2 * volume.real (ball (0 : E) 1) := by
        calc 2 / (m : ℝ) * P.Jm (fun n => n) m 0 ≤ 2 / m * (volume.real (ball (0 : E) 1) * m) :=
              mul_le_mul_of_nonneg_left hJ (by positivity)
          _ = 2 * volume.real (ball (0 : E) 1) := by field_simp
      linarith
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      have hJ := P.Jm_le_half hd 1 hγ1 m hm1
      have : 1 / (κ * Real.log m) * P.Jm (fun n => n) m 1 ≤ K₀ * (1 + 1 / d) / κ := by
        calc 1 / (κ * Real.log m) * P.Jm (fun n => n) m 1 ≤ 1 / (κ * Real.log m) * (K₀ * (1 + Real.log m / d)) :=
              mul_le_mul_of_nonneg_left hJ (by positivity)
          _ = K₀ * (1 / Real.log m + 1 / d) / κ := by field_simp
          _ ≤ K₀ * (1 + 1 / d) / κ := by
              gcongr
              rw [div_le_one hLp]; exact hLn
      linarith [hV]

/-- **`cor:verify`(a) on the concrete Part 1 model, `τ` and one boundary coordinate** (`supp/part1.tex`,
Corollary `cor:verify`(a); `thm:gdlan`(a)). The family `P` has two jet coordinates: `τ` (index `0`, a scale
coordinate, `s_τ = ∂_τ log f ≡ 1`) and `θ` (index `1`) of the boundary order `d/2` with
`|ω|^d s_θ(ω)² → A > 0` (`σ_θ ≡ A^{1/2}` constant), `s_θ` differentiable with `|∇s_θ| ≤ Cw_{d/2+1}`, and `f₀`
slowly varying (`ass:tr-density`(ii)). The design: `n` distinct points in a bounded `D`, `|∂D| = 0`, `|D̄| > 0`,
satisfying `ass:design`. Then, with `κ = |D̄|A|S^{d-1}|/{2d(2π)^d} > 0` (`= κ_θ` of the paper, as
`𝒜_θθ = A|S^{d-1}|`):
`I_{n,ττ} = n/2`, `I_{n,θθ}/log n → κ`, `ΔₙIₙΔₙ → Γ = 1` (block diagonal: `1` for `τ`, the normalised Gram matrix
`1` of the single `σ_θ`; the off-diagonal `τ–θ` term `→ 0` by `lem:gdhs`(d)) for the paper's
`Δₙ = diag((n/2)^{-1/2}, (κ log n)^{-1/2})` (eventually; `corDelta`), and **`ass:info` holds** for the model
(`InfoAss`, through `cor_verify_info`). -/
theorem cor_verify_a_boundary (P : P1ScoreFamily 2 N d) (hd : 0 < d)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n))
    {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hxD : ∀ n j, x n j ∈ D) (hdes : Part1Lower.AssDesign D x)
    (hu : ∀ ω, P.sc 0 ω = 1) (hγ0 : P.γ 0 = 0) (hγ1 : P.γ 1 = (d : ℝ) / 2)
    (hdiff : Differentiable ℝ (P.sc 1))
    (hgrad : ∃ C, ∀ ω, ‖fderiv ℝ (P.sc 1) ω‖ ≤ C * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {A : ℝ} (hA : 0 < A) (hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * P.sc 1 ω ^ 2 - A| ≤ η)
    (hslow : ∀ R > 0, ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ω ζ : E, ρ₀ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      Real.exp (P.ℓ P.θ0 P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 (ω + ζ)) ≤ 1 + ε)
    (Θ : Set (Fin 2 → ℝ)) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin n)) 2 N)
    (trE2 kl₁ kl₂ : ℕ → (Fin 2 → ℝ) → ℝ) :
    let κ := (volume (closure D)).toReal * A * Part1Lower.Vd d / (2 * d * (2 * π) ^ d)
    0 < κ ∧ (∀ n, P.Iθ (fun n => n) x hx n 0 0 = n / 2) ∧
      Tendsto (fun n : ℕ => P.Iθ (fun n => n) x hx n 1 1 / Real.log n) atTop (𝓝 κ) ∧
      (∀ a b, Tendsto (fun n => corDelta κ n a * P.Iθ (fun n => n) x hx n a b * corDelta κ n b) atTop
        (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ) a b))) ∧
      (∀ᶠ n : ℕ in atTop, corDelta κ n = ![√(2 / n), 1 / √(κ * Real.log n)]) ∧
      InfoAss (P.model (fun n => n) x hx Θ Dset O trE2 kl₁ kl₂) := by
  intro κ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hV : 0 < volume.real (ball (0 : E) 1) := by
    show 0 < ((volume : Measure E) (ball (0 : E) 1)).toReal
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hκ : 0 < κ := by
    have : 0 < Part1Lower.Vd d := by unfold Part1Lower.Vd; positivity
    positivity
  -- the boundary limit
  have hs2 : 2 * (P.s / 2) = P.s := by ring
  have hDen : Part1Lower.BoundaryDensityAss d (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) (P.s / 2) :=
    ⟨by rw [hs2]; exact P.s_gt, ⟨P.c0, P.C0, P.c0_pos, fun ω => ⟨by rw [hs2]; exact P.lo ω, by rw [hs2]; exact P.hi ω⟩⟩,
      hslow⟩
  have hbdd : ∃ C, ∀ ω, |P.sc 1 ω| ≤ C := ⟨P.Cℓ, fun ω =>
    (P.sc_abs_le 1 ω).trans (mul_le_of_le_one_right P.Cℓ_nonneg (wN_le_one (P.γ_nonneg 1) _))⟩
  have hB := boundaryScoreAss_one hdiff hbdd hgrad hlim
  have hθ := P.Iθ_boundary_limit hd 1 hx hD hfr hvol hxD hdes hA.le hB hDen
  have hττ : ∀ n, P.Iθ (fun n => n) x hx n 0 0 = n / 2 := fun n => P.Iθ_self_of_unit (fun n => n) x hx n hu
  -- the cross term
  obtain ⟨Cx, hCx⟩ := P.sc_gramDens_bound hd hD 1 hγ1
  have hcross : ∀ n, 1 ≤ n → |P.Iθ (fun n => n) x hx n 0 1| ≤ |Cx| * √n / 2 ∧
      |P.Iθ (fun n => n) x hx n 1 0| ≤ |Cx| * √n / 2 := fun n hn => by
    obtain ⟨h1, h2⟩ := P.Iθ_cross_of_unit (fun n => n) x hx n hu 1
    have hb := (hCx (x n) (hx n) (hxD n) hn).trans
      (mul_le_mul_of_nonneg_right (le_abs_self Cx) (Real.sqrt_nonneg _))
    rw [h1, h2, abs_div, abs_two]
    exact ⟨by linarith, by linarith⟩
  have hL : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hDev := corDelta_eventually κ
  have hconv : ∀ a b, Tendsto (fun n => corDelta κ n a * P.Iθ (fun n => n) x hx n a b * corDelta κ n b) atTop
      (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ) a b)) := by
    -- the `1/√(κ log n) → 0` rate
    have hr : Tendsto (fun n : ℕ => √2 * |Cx| / 2 * (1 / √(κ * Real.log n))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => √(κ * Real.log n)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hκ)
      have h2 := h1.inv_tendsto_atTop
      simpa [one_div] using h2.const_mul (√2 * |Cx| / 2)
    have hoff : ∀ a b : Fin 2, a ≠ b → Tendsto (fun n => corDelta κ n a * P.Iθ (fun n => n) x hx n a b *
        corDelta κ n b) atTop (𝓝 0) := by
      intro a b hab
      refine squeeze_zero_norm' ?_ hr
      filter_upwards [hDev, hL, eventually_ge_atTop 1] with n hn hLn hn1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hs : √(2 / (n : ℝ)) * √n = √2 := by
        rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hn0.ne']
      have hq : 0 < √(κ * Real.log n) := Real.sqrt_pos.2 (by positivity)
      obtain ⟨c1, c2⟩ := hcross n hn1
      rw [hn, Real.norm_eq_abs]
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by positivity : 0 < 1 / √(κ * Real.log n))]
        calc √(2 / n) * |P.Iθ (fun n => n) x hx n 0 1| * (1 / √(κ * Real.log n))
            ≤ √(2 / n) * (|Cx| * √n / 2) * (1 / √(κ * Real.log n)) := by gcongr
          _ = √2 * |Cx| / 2 * (1 / √(κ * Real.log n)) := by rw [← hs]; ring
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by positivity : 0 < 1 / √(κ * Real.log n))]
        calc 1 / √(κ * Real.log n) * |P.Iθ (fun n => n) x hx n 1 0| * √(2 / n)
            ≤ 1 / √(κ * Real.log n) * (|Cx| * √n / 2) * √(2 / n) := by gcongr
          _ = √2 * |Cx| / 2 * (1 / √(κ * Real.log n)) := by rw [← hs]; ring
      · exact absurd rfl hab
    intro a b
    fin_cases a <;> fin_cases b
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hDev, eventually_ge_atTop 1] with n hn hn1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      simp only [Fin.zero_eta, Fin.isValue, one_apply_eq, hn, Matrix.cons_val_zero, hττ]
      rw [mul_comm, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
      field_simp
    · simpa using hoff 0 1 (by decide)
    · simpa using hoff 1 0 (by decide)
    · have h := hθ.div_const κ
      rw [div_self hκ.ne'] at h
      refine h.congr' ?_
      filter_upwards [hDev, hL] with n hn hLn
      simp only [Fin.mk_one, Fin.isValue, hn, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hq : 0 < κ * Real.log n := by positivity
      have hs : 1 / √(κ * Real.log n) * (1 / √(κ * Real.log n)) = 1 / (κ * Real.log n) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt hq.le]
      rw [show 1 / √(κ * Real.log n) * P.Iθ (fun n => n) x hx n 1 1 * (1 / √(κ * Real.log n)) =
        (1 / √(κ * Real.log n) * (1 / √(κ * Real.log n))) * P.Iθ (fun n => n) x hx n 1 1 by ring, hs]
      field_simp
  exact ⟨hκ, hττ, hθ, hconv, hDev,
    P.infoAss_corDelta hd (fun n => n) x hx 0 (fun n => rfl) hγ0 hγ1 hκ hconv Θ Dset O trE2 kl₁ kl₂⟩

end P1ScoreFamily

/-! ### `thm:main1`(b) on the concrete model (`genmle_paper_F5`), with `ass:info` derived -/

namespace P1ScoreLocal'

variable (P : P1ScoreLocal' 2 N d)

lemma ret_ℓ_truth (D : P.toLocal.RetData) {R : ℝ} (hR : 0 < R) (ω : E) :
    (D.extend R hR).ℓ (D.extend R hR).θ0 (D.extend R hR).η0 ω = P.ℓ P.θ0 P.η0 ω :=
  D.ℓe_eq R hR (θ := P.toLocal.θ0) (η := P.toLocal.η0) D.θ0_mem ⟨P.η0_mem, mem_ball_self hR⟩ ω

lemma ret_sc (D : P.toLocal.RetData) {R : ℝ} (hR : 0 < R) (a : Fin 2) (ω : E) :
    (D.extend R hR).sc a ω = P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := by
  show D.Dℓe R P.θ0 P.η0 ω (Pi.single a 1) = _
  have h := D.Dℓe_eq R hR (θ := P.toLocal.θ0) (η := P.toLocal.η0) D.θ0_mem ⟨P.η0_mem, mem_ball_self hR⟩ ω
  exact DFunLike.congr_fun h _

/-- **`cor:verify`(a) ⇒ `thm:main1`(b)** (`supp/part1.tex`, Corollary `cor:verify`(a), the clause "Theorem
`M-thm:main1`(b) applies"), for `τ` and one boundary coordinate, on the concrete Part 1 model of `genmle_paper_F5`
(the `retΘ` extension of `P : P1ScoreLocal' 2`), with the paper's design `Tₙ` of `n` points (`x n : Fin n → ℝ^d`,
`ass:design`; the model uses `T_{n+1}`, as `genmle_paper_F5` asks for nonempty designs). Hypotheses: those of
`cor_verify_a_boundary` read on `P` (scale coordinate `τ`, `|ω|^d s_θ² → A > 0`, the gradient bound on `s_θ`, slow
variation of `f₀`), `ass:score`(a) with its `C²` clause (`hC2`), and `ass:ident` (`hid`: the KL clause of
`lem:gdkl` is kept as the named input). Conclusions: `ass:info` holds (derived, `infoAss_corDelta` from the limit
`ΔₙIₙΔₙ → 1` of `cor_verify_a_boundary`), and the maximum-likelihood clause of `thm:main1`(b) (`genmle_paper_F5`):
for `H₁ = {η*}` and `H₁ = H`, every maximiser selection has `Δ⁻¹(ϑ̂ - ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`, expands under every
`P_{ϑ₀,η}`, `η ∈ H`, and attains the minimax bound there. -/
theorem cor_verify_a_main1b [Nontrivial (EuclideanSpace ℝ (Fin d))] {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) {Dset : Set E} {Θ : Set (Fin 2 → ℝ)}
    (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0) (hC2 : P.ScoreC2)
    (hD : Bornology.IsBounded Dset) (hfr : volume (frontier Dset) = 0) (hvol : 0 < (volume (closure Dset)).toReal)
    (hxD : ∀ n j, x n j ∈ Dset) (hdes : Part1Lower.AssDesign Dset x)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0 : P.γ 0 = 0) (hγ1 : P.γ 1 = (d : ℝ) / 2)
    (hdiff : Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single 1 1))
    (hgrad : ∃ C, ∀ ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single 1 1)) ω‖ ≤
      C * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {A : ℝ} (hA : 0 < A)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single 1 1) ^ 2 - A| ≤ η)
    (hslow : ∀ R > 0, ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ω ζ : E, ρ₀ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      Real.exp (P.ℓ P.θ0 P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 (ω + ζ)) ≤ 1 + ε)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N}
    (hid : IdentAss (P1ScoreFamily.model ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
      (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Θ Dset
      (P1ScoreFamily.fieldO ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
        (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Dset)
      (P1ScoreFamily.trG ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
        (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
        (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
        (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))) H)
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) {ηs : N} (hηs : ηs ∈ H) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Θ Dset
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Dset)
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    InfoAss M ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin 2 → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  intro Pe M
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hsc : ∀ a ω, Pe.sc a ω = P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := P.ret_sc Dr hR
  have hscf : ∀ a, Pe.sc a = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := fun a => funext (hsc a)
  have hℓ : ∀ ω, Pe.ℓ Pe.θ0 Pe.η0 ω = P.ℓ P.θ0 P.η0 ω := P.ret_ℓ_truth Dr hR
  have hγ0' : Pe.γ 0 = 0 := hγ0
  have hγ1' : Pe.γ 1 = (d : ℝ) / 2 := hγ1
  have hmain := Pe.cor_verify_a_boundary hd hx hD hfr hvol hxD hdes (fun ω => (hsc 0 ω).trans (hu ω)) hγ0' hγ1'
    (by rw [hscf]; exact hdiff) (by rw [hscf]; exact hgrad) hA (fun η hη => by simpa only [hsc] using hlim η hη)
    (fun R' hR' ε hε => by simpa only [hℓ] using hslow R' hR' ε hε) Θ Dset
    (P1ScoreFamily.fieldO Pe (fun n => n) x hx Dset) (P1ScoreFamily.trG Pe (fun n => n) x hx)
    (P1ScoreFamily.klG Pe (fun n => n) x hx) (P1ScoreFamily.klM' Pe (fun n => n) x hx)
  obtain ⟨hκ, -, -, hconv, -, -⟩ := hmain
  have hinfo : InfoAss M :=
    Pe.infoAss_corDelta hd (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) 1 (fun n => rfl) hγ0' hγ1' hκ
      (fun a b => (hconv a b).comp (tendsto_add_atTop_nat 1)) Θ Dset _ _ _ _
  have hγd : ∀ a, 2 * P.γ a ≤ d := fun a => by
    fin_cases a
    · show 2 * P.γ 0 ≤ d; rw [hγ0, mul_zero]; exact Nat.cast_nonneg d
    · show 2 * P.γ 1 ≤ d; rw [hγ1]; linarith
  have h := genmle_paper_F5 P hR (K := fun n => n + 1) (x := fun n => x (n + 1)) (fun n => hx (n + 1))
    (Dset := Dset) hΘc hΘcv hΘU hΘ hC2 hD (fun n j => hxD (n + 1) j) (fun n => Nat.le_add_left 1 n)
    (tendsto_add_atTop_nat 1) hγd hinfo hid hH hHR hηs
  exact ⟨hinfo, h.1⟩

end P1ScoreLocal'

end MLEJets.Bridge

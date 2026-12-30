import MLEJets.Bridge.VerBase_57c
import GaussianLean.Fourier.ChristoffelPeriodic

/-!
# `thm:lk-verify` (supp/tool_lik.tex), full statement

Setting, hypotheses and conclusions: `VerDefs_57c.lean`. Designs with or without noise, `σ_ε²` a coordinate of `ϑ` or not, grids
(`Ω n = C_h`, `F n` the folded density), any measure `μ` satisfying (V1); `𝒰ₙ` and `H` arbitrary sets (convexity is not needed).

| paper | `thm_lk_verify_paper_57c` |
|---|---|
| (V1) | `V1_57c 𝒟 μ`: (F3) for `μ`, `dμ/dω ≤ C₀` |
| (V2), bounds; bounded case; truncated case | `V2_57c` (constant `Cb`); `V2bdd_57c` (`κ = 0`); `V2trunc_57c` |
| (V3), eigenvalue bound | `V3_57c` (second alternative only in the truncated case); `EigBdd (Γ_n)`, `Γ_n = 𝒟.Gam n η₀` |
| (F1), (F2) on `𝒰ₙ × H` | conjuncts 1, 2 |
| (F3), (F4), (F5), `M_a = C_*Δ_{aa}m_ae_n` | conjunct 3 (one measure `μ'` for the three), the eigenvalues: conjunct 4 |
| (E), (N) with `w'e_n` for `w'`; `w'e_n ≤ w_{γ''}` for `γ'' < γ'` | conjuncts 5, 6, 7 |
| "e.g. `μ_T`, `μ^ε_T`" (`lem:gdhs`(a)-(b)); "`Π(ω,ω)dω` on `C_h`" (`lem:pc-facts`) | `V1_design_57c`, `V1_grid_57c` |
| (B) at `η` from (V1)-(V3) without the eigenvalue bound at the base point `(ϑ₀,η)` | `thm_lk_verify_B_57c`, first part |
| (B) at `η` in the bounded case | `thm_lk_verify_B_57c`, second part: at every `η ∈ H`, from the hypotheses at the truth alone; the ratio bound `f_{ϑ₀,η}/f₀ ∈ [c,C]` is (V2) at `u = 0`, and the measure at `(ϑ₀,η)` is the spectral measure there |

**The measure.** `μ' = μ` in the bounded case, and in the truncated case if `μ ≤ Kμ_T` (as for the paper's three examples, where
`μ` is the spectral measure `𝒟.muT` itself). For another `μ` in the truncated case `μ'` is the spectral measure, which is at most `μ`:
(V1)-(V3) give no control of `∫_{|ω|>n^A}m_a²e_n²dμ` for a measure larger than `μ_T` at high frequencies, and (F3) asks for one measure only.
**One hypothesis made explicit.** The paper's proof uses `Δ_{aa} ≤ C` in the truncated case; `V2trunc_57c` asks for `Δ_{aa} ≤ n^C`.
`Γ_n` is the matrix `½tr(Σ₀⁻¹∂_{u_a}ΣΣ₀⁻¹∂_{u_b}Σ)`; its eigenvalue bound is a hypothesis of (V3) and a clause of (F4).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace MLEJets.Verify57c

open MeasureTheory Filter Topology Set GaussianLean MLEJets.Wendland MLEJets.TrSigmaR55e Metric
open GaussianLean.Skeleton.LK (EigBdd)
open GaussianLean.Christoffel GaussianLean.TaperGrid
open scoped ENNReal RealInnerProductSpace

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- `w_{γ'}e_n ≤ w_{γ''}` for large `n`, `γ'' < γ'`. -/
lemma weight_le {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0)) {γ' γ'' : ℝ} (h : γ'' < γ') :
    ∀ᶠ n in atTop, ∀ ω : EuclideanSpace ℝ (Fin d), wW_57c γ' ω * eW_57c κ n ω ≤ wW_57c γ'' ω := by
  filter_upwards [hκ.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < γ' - γ''))] with n hn ω
  have hW := one_le_W ω
  have hn : κ n ≤ γ' - γ'' := hn
  unfold wW_57c eW_57c
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hW (by linarith)

/-- **Theorem `thm:lk-verify`**: (F1)-(F5), (E), (N) on `𝒰ₙ × H`. See the module docstring. -/
theorem thm_lk_verify_paper_57c (𝒟 : VerData_57c q N d) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (η₀ : N)
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))) (m : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (γ' : ℝ) (κ : ℕ → ℝ) (Cb : ℝ)
    (hS : Std_57c 𝒟 𝒰 H) (h1 : V1_57c 𝒟 μ) (h2 : V2_57c 𝒟 𝒰 H m γ' κ Cb)
    (hcase : (V2bdd_57c 𝒟 𝒰 H κ ∧ V3_57c 𝒟 False 𝒰 μ m) ∨ (V2trunc_57c 𝒟 𝒰 H m κ ∧ V3_57c 𝒟 True 𝒰 μ m))
    (heig : EigBdd fun n => 𝒟.Gam n η₀) :
    F1_57c 𝒟 𝒰 H ∧ F2_57c 𝒟 𝒰 H ∧
    (∃ μ' : ℕ → Measure (EuclideanSpace ℝ (Fin d)),
      F3_57c 𝒟 μ' ∧ F4_57c 𝒟 μ' (envM_57c 𝒟 m κ (Cst Cb)) ∧ F5_57c 𝒟 μ' ∧ (∀ᶠ n in atTop, μ' n ≤ μ n) ∧
      (((V2bdd_57c 𝒟 𝒰 H κ ∧ V3_57c 𝒟 False 𝒰 μ m) ∨ ∃ K : ℝ, ∀ᶠ n in atTop, μ n ≤ ENNReal.ofReal K • 𝒟.muT n) → μ' = μ) ∧ (μ' = μ ∨ μ' = 𝒟.muT)) ∧
    EigBdd (fun n => 𝒟.Gam n η₀) ∧
    E_57c 𝒟 𝒰 H (envM_57c 𝒟 m κ (Cst Cb)) ∧
    N_57c 𝒟 𝒰 H (envM_57c 𝒟 m κ (Cst Cb)) (fun n ω => wW_57c γ' ω * eW_57c κ n ω) ∧
    ∀ γ'' < γ', ∀ᶠ n in atTop, ∀ ω : EuclideanSpace ℝ (Fin d), wW_57c γ' ω * eW_57c κ n ω ≤ wW_57c γ'' ω := by
  have hΩ : ∀ᶠ n in atTop, MeasurableSet (𝒟.Ω n) := hS.good.mono fun n h => h.Ω_meas
  have hF5 := F5_of_V1 hΩ h1.2
  have hκ : (∀ n, 0 ≤ κ n) ∧ Tendsto κ atTop (𝓝 0) := by
    rcases hcase with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨fun n => (h.1 n).ge, by rw [funext h.1]; exact tendsto_const_nhds⟩
    · exact ⟨h.1, h.2.1⟩
  have hm : ∀ a, 𝒟.noise ≠ some a → ∀ n ω, 0 ≤ m n a ω := by
    rcases hcase with ⟨-, h⟩ | ⟨-, h⟩ <;> exact fun a ha => (h.1 a ha).2.1
  obtain ⟨hE, hN⟩ := bounds_57c hκ.1 hm hS.Δ_pos h2
  have hw : ∀ γ'' < γ', ∀ᶠ n in atTop, ∀ ω : EuclideanSpace ℝ (Fin d), wW_57c γ' ω * eW_57c κ n ω ≤ wW_57c γ'' ω :=
    fun γ'' h => weight_le hκ.2 h
  have hrest := And.intro heig (And.intro hE (And.intro hN hw))
  by_cases hb : V2bdd_57c 𝒟 𝒰 H κ ∧ V3_57c 𝒟 False 𝒰 μ m
  · obtain ⟨a1, a2, a3⟩ := bdd_core hS h2 hb.1 hb.2 (ae_Ω hΩ h1.2)
    exact ⟨a1, a2, ⟨μ, h1.1, a3, hF5, Eventually.of_forall fun n => le_rfl, fun _ => rfl, Or.inl rfl⟩, hrest⟩
  obtain ⟨ht, h3⟩ := hcase.resolve_left hb
  by_cases hd : ∃ K : ℝ, ∀ᶠ n in atTop, μ n ≤ ENNReal.ofReal K • 𝒟.muT n
  · obtain ⟨a1, a2, a3⟩ := trunc_core hS h2 ht h3 (ae_Ω hΩ h1.2) hd
    exact ⟨a1, a2, ⟨μ, h1.1, a3, hF5, Eventually.of_forall fun n => le_rfl, fun _ => rfl, Or.inl rfl⟩, hrest⟩
  · have hle := muT_le hS h1.1
    have hle1 : ∀ᶠ n in atTop, 𝒟.muT n ≤ ENNReal.ofReal 1 • μ n := by
      filter_upwards [hle] with n hn; rwa [ENNReal.ofReal_one, one_smul]
    obtain ⟨a1, a2, a3⟩ := trunc_core hS h2 ht (V3_mono zero_le_one hle1 h3) (ae_Ω_muT hS)
      ⟨1, Eventually.of_forall fun n => by rw [ENNReal.ofReal_one, one_smul]; exact le_rfl⟩
    obtain ⟨C₀, hC₀, h4⟩ := h1.2
    exact ⟨a1, a2, ⟨𝒟.muT, F3_muT hS, a3, F5_of_V1 hΩ ⟨C₀, hC₀, by filter_upwards [hle, h4] with n h5 h6 using h5.trans h6⟩,
      hle, fun h => absurd h (not_or.2 ⟨hb, hd⟩), Or.inr rfl⟩, hrest⟩

/-- **Theorem `thm:lk-verify`, (B).** First part: (V1)-(V3), except the eigenvalue bound, at the base point `(ϑ₀,η)`. Second
part, bounded case: at every `η ∈ H`, from the hypotheses at the truth. The envelopes are `C_*Δ_{aa}m_ae_n`, with the same `Δ`, `m`. -/
theorem thm_lk_verify_B_57c (𝒟 : VerData_57c q N d) (m : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (γ' : ℝ) (κ : ℕ → ℝ)
    (Cb : ℝ) (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))) :
    (∀ η : N,
      (∀ T : ℝ, Std_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} ∧ V1_57c (𝒟.atBase η) μ ∧
        V2_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} m γ' κ Cb ∧
        ((V2bdd_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} κ ∧ V3_57c (𝒟.atBase η) False (fun _ => closedBall 0 T) μ m) ∨
          (V2trunc_57c (𝒟.atBase η) (fun _ => closedBall 0 T) {η} m κ ∧
            V3_57c (𝒟.atBase η) True (fun _ => closedBall 0 T) μ m))) →
      BaseB_57c 𝒟 η (envM_57c 𝒟 m κ (Cst Cb))) ∧
    ∀ (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N), (∀ T : ℝ, ∀ᶠ n in atTop, closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) →
      Std_57c 𝒟 𝒰 H → V1_57c 𝒟 μ → V2_57c 𝒟 𝒰 H m γ' κ Cb → V2bdd_57c 𝒟 𝒰 H κ → V3_57c 𝒟 False 𝒰 μ m →
      ∀ η ∈ H, ∃ Cs : ℝ, 0 < Cs ∧ BaseB_57c 𝒟 η (envM_57c 𝒟 m κ Cs) :=
  ⟨fun η h => base_general h, fun 𝒰 H hP hS h1 h2 hb h3 η hη => base_bdd hP hS h1.1 h2 hb h3 hη⟩

/-! ### The examples in (V1) -/

section Examples

variable {n : ℕ}

/-- Coefficients at a repeated location add: `w_c` is a trigonometric polynomial on the set of locations. -/
lemma trig_eq_trigPoly (t : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℂ) (ω : EuclideanSpace ℝ (Fin d)) : by
    classical exact trig t c ω = trigPoly (Finset.univ.image t) (fun y => ∑ k with t k = y, c k) ω := by
  classical
  unfold trigPoly trig
  rw [Finset.sum_image' (g := t) (fun k => c k * wave (t k) ω) ?_]
  · exact Finset.sum_congr rfl fun k _ => by unfold wave; rw [mul_comm Complex.I]
  · intro k _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]

lemma density_of_bound {F : EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ} {t : Fin n → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hFm : Measurable F) (hoff : ∀ ω ∉ Ω, F ω = 0) {C₀ : ℝ}
    (h : ∀ c : Fin n → ℂ, ∫⁻ ω, ENNReal.ofReal (‖trig t c ω‖ ^ 2 * F ω) ≤ 1 → ∀ ω ∈ Ω, F ω * ‖trig t c ω‖ ^ 2 ≤ C₀) :
    muT_55e F s t ≤ ENNReal.ofReal C₀ • volume.restrict Ω := by
  rw [muT_eq_57c hFm, ← withDensity_indicator_one hΩ, ← withDensity_smul _ (measurable_one.indicator hΩ)]
  refine withDensity_mono (Eventually.of_forall fun ω => ?_)
  by_cases hω : ω ∈ Ω
  · simp only [Pi.smul_apply, indicator_of_mem hω, Pi.one_apply, smul_eq_mul, mul_one]
    unfold christK_55e
    rw [ENNReal.mul_iSup]
    refine iSup_le fun c => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hc => ?_
    rw [← ENNReal.ofReal_mul' (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h c (le_self_add.trans hc) ω hω)
  · show ENNReal.ofReal (F ω) * _ ≤ _
    rw [hoff ω hω, ENNReal.ofReal_zero, zero_mul]; exact bot_le

lemma wnorm_eq (F : EuclideanSpace ℝ (Fin d) → ℝ) (hF : ∀ ω, 0 ≤ F ω) (p : EuclideanSpace ℝ (Fin d) → ℂ) :
    ∫⁻ ω, ‖p ω‖ₑ ^ 2 * ENNReal.ofReal (F ω) = ∫⁻ ω, ENNReal.ofReal (‖p ω‖ ^ 2 * F ω) :=
  lintegral_congr fun ω => by
    rw [ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- **(V1) for `μ_T` and `μ^ε_T`** (`lem:gdhs`(a)-(b)): locations in a bounded set `D`, repeated or not, `s = σ_ε ≥ 0`, a density
with `f(ω)/f(η) ≤ C_f(1+|ω-η|)^{M_f}` (`ass:tr-density`(i)). `C₀` depends on `D`, `C_f`, `M_f` only. -/
theorem V1_design_57c {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (Cf Mf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, (∀ ω, 0 < f ω) → Measurable f → Integrable f →
      (∀ ω ζ, f ω ≤ Cf * (1 + ‖ω - ζ‖) ^ Mf * f ζ) → ∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)), (∀ k, t k ∈ D) → ∀ s : ℝ,
        F3at_57c f s t (muT_55e f s t) ∧ muT_55e f s t ≤ ENNReal.ofReal C₀ • volume.restrict univ := by
  classical
  obtain ⟨C₀, hC₀, h⟩ := christoffel_bound hD Cf Mf hCf
  refine ⟨C₀, hC₀, fun f hf hfm hfi hr n t ht s => ⟨F3at_muT hfm hfi fun ω => (hf ω).le, ?_⟩⟩
  refine density_of_bound MeasurableSet.univ hfm (fun ω hω => absurd (mem_univ ω) hω) fun c hc ω _ => ?_
  have h1 := h f hf hfm (fun ω ζ => by have := hr ω (ω - ζ); rwa [sub_sub_cancel] at this) (Finset.univ.image t)
    (fun y hy => by obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy; exact ht k) (fun y => ∑ k with t k = y, c k) 1 zero_le_one
    (by
      rw [wnorm_eq f (fun ω => (hf ω).le), ENNReal.ofReal_one]
      simpa only [← trig_eq_trigPoly t c] using hc) ω
  rw [mul_one] at h1
  rw [trig_eq_trigPoly t c ω]; exact h1

/-- **(V1) on grids** (`lem:pc-facts`(i)-(ii)): `T ⊂ hℤ^d ∩ D`, `D` bounded with `|D̄| > 0`, `h ≤ 1`, `F_h > 0` periodic with the ratio
bound, on the cell `C_h`; `μ` is `Π(ω,ω)dω`. `C₀` depends on `D`, `C_F`, `M` only. -/
theorem V1_grid_57c {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (CF M : ℝ) (hCF : 0 ≤ CF) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ Fh : EuclideanSpace ℝ (Fin d) → ℝ, (∀ ω, 0 < Fh ω) → Measurable Fh →
      (∀ k ω, Fh (ω + dualPt h k) = Fh ω) → (∀ ω ξ, Fh (ω + ξ) ≤ CF * (1 + ‖ξ‖) ^ M * Fh ω) →
      ∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)), (∀ k, t k ∈ D ∧ ∃ z : Fin d → ℤ, t k = latticePt d h z) → ∀ s : ℝ,
        F3at_57c ((Ch h).indicator Fh) s t (muT_55e ((Ch h).indicator Fh) s t) ∧
        muT_55e ((Ch h).indicator Fh) s t ≤ ENNReal.ofReal C₀ • volume.restrict (Ch h) := by
  classical
  obtain ⟨⟨C₀, hC₀, H⟩, -⟩ := christoffel_periodic hD hD0 CF M hCF
  refine ⟨C₀, hC₀, fun h hh hh1 Fh hF hFm hper hr n t ht s => ?_⟩
  have hCm := measurableSet_Ch (d := d) h
  have hFm' : Measurable ((Ch h : Set (EuclideanSpace ℝ (Fin d))).indicator Fh) := hFm.indicator hCm
  have hF0 : ∀ ω, 0 ≤ (Ch h : Set (EuclideanSpace ℝ (Fin d))).indicator Fh ω := fun ω => indicator_nonneg (fun ω _ => (hF ω).le) ω
  have hFi : Integrable ((Ch h : Set (EuclideanSpace ℝ (Fin d))).indicator Fh) := by
    -- `F_h` is bounded on `C_h`
    obtain ⟨R, hR⟩ := (isCompact_Ch (d := d) h).isBounded.exists_norm_le
    refine (integrable_indicator_iff hCm).2 ?_
    refine Measure.integrableOn_of_bounded (M := CF * (1 + max R 0) ^ |M| * Fh 0) (volume_Ch_ne_top h) hFm.aestronglyMeasurable
      ((ae_restrict_iff' hCm).2 (Eventually.of_forall fun ω hω => ?_))
    have h1 := hr 0 ω
    rw [zero_add] at h1
    rw [Real.norm_eq_abs, abs_of_pos (hF ω)]
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCF) (hF 0).le)
    calc (1 + ‖ω‖) ^ M ≤ (1 + ‖ω‖) ^ |M| := Real.rpow_le_rpow_of_exponent_le (one_le_W ω) (le_abs_self _)
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith [hR ω hω, le_max_left R 0]) (abs_nonneg _)
  refine ⟨F3at_muT hFm' hFi hF0, density_of_bound hCm hFm' (fun ω hω => indicator_of_notMem hω _) fun c hc ω hω => ?_⟩
  have h1 := H h hh hh1 Fh hF hFm hper (fun ω ζ => by have := hr (ω - ζ) ζ; rwa [sub_add_cancel] at this) (Finset.univ.image t)
    (fun y hy => by obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy; exact ht k) (fun y => ∑ k with t k = y, c k) 1 zero_le_one
    (by
      rw [← wnorm_indicator_Ch, ENNReal.ofReal_one]
      unfold wnorm
      rw [wnorm_eq _ hF0]
      simpa only [← trig_eq_trigPoly t c] using hc) ω
  rw [mul_one] at h1
  rw [indicator_of_mem hω, trig_eq_trigPoly t c ω]; exact h1

end Examples

end MLEJets.Verify57c

#print axioms MLEJets.Verify57c.thm_lk_verify_paper_57c
#print axioms MLEJets.Verify57c.thm_lk_verify_B_57c
#print axioms MLEJets.Verify57c.V1_design_57c
#print axioms MLEJets.Verify57c.V1_grid_57c

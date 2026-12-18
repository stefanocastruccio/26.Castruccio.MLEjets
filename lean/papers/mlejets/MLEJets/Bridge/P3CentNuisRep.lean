import MLEJets.Bridge.P3CentNuisAt
import MLEJets.Bridge.P3L2NuisLink
import MLEJets.Bridge.P3L2RepNuis

/-!
# The `L²(C_h)` representation of the centred model with nuisance at `η₀`

Paper: `supp/part3.tex`, `sec:lk-hyp` (conditions (c), (N)) for the model `centNuisCov` of `P3CentNuisModel.lean`
(unknown smoothness, Assumption H). The representation `cnRep Cs` is `P3FoldCov.l2Rep` of the nuisance model with the
factor `W` of `Σ(0,η₀)`, symbol `r_{u,η} = F_{u,η}/F_{0,η₀} - 1`, `∂_ur_{u,η} = ∑ₐΔ_aa(∂_aF^c_{u,η})_h/F_{0,η₀}·e_aᵀ`
(`cnDr`), envelopes `M_a = C_sΔ_aaM^h_a` (`M^h = centEnv`), radius `ρ = dist(ω,Λ_h^*)` (`l2RhoD`).

* `centModel_localM_Cs`: `centModel_localM` with any `C_s ≥ max(C_b,1)`;
* `cnRep_localM`, `cnRep_reg`: `LocalM`, `Reg` (they read the representation at `η₀` only, where it is that of the
  slice `centSlice η₀`); `cnRep_whitens`: `W⁻¹Σ(u,η)W⁻ᵀ = 1 + E(u,η)`;
* `cnRep_regC`, `cnRep_hF5`, `cnRep_hW`: the side conditions of (c) (measurability, (F5) from the Christoffel bound
  and `ν{ρ ≤ A} ≤ 2(2A)^d`, the tail integral of `w'(ρ)²`);
* `cnRep_dr_zero`, `cnRep_repB`: `∂_ar_{0,η} = Δ_aa(∂_aF^c_{0,η})_h/F_{0,η₀}` and `W⁻¹Σ'_a(η)W⁻ᵀ = B_a(η)`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin GaussianLean.Christoffel MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section localCs

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **`centModel_localM` with any representation constant `C_s ≥ max(C_b,1)`**. -/
theorem centModel_localM_Cs {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs, max Cb 1 ≤ Cs → ∀ ρ : ℕ → E × Fin 2 → ℝ,
      ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).l2Rep
          (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).DrN
          ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).D2rN (centD2N L x₀ h))
          (fun n a x => Cs * (Δ n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x))
          ρ).LocalM := by
  have hΔ0 : ∀ n a, 0 ≤ Δ n a := fun n a => (hΔ n a).le
  obtain ⟨Cb, hCb, hS⟩ := centModel_l2PcLocalSymbEnv hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
    (centDelta_tendsto_zero hΔ0 hES) (centDelta_log_tendsto_zero hh hh1 hΔ0 hES)
  refine ⟨Cb, hCb, fun Cs hCs ρ => ?_⟩
  set M := centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
  obtain ⟨c, C, hc, -, hb⟩ := hE.bounds
  obtain ⟨A, hA, hg⟩ := hasFDerivAt_f0 hF
  have hf0 : ∀ n, M.fθ n M.ϑ0 = fun ω => Real.exp (L x₀ ω) := fun n => by
    funext ω
    show Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω) = _
    rw [cent_ofJet]
  exact M.l2Rep_localM_env hf0 hc (s := 2 * x₀.2.2)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).1)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).2) (by linarith [hE.decay])
    hDd hDd0 hgrid hA (fun η => (hg η).1) (fun η => (hg η).2.2) hCb hCs hΔ0
    (fun n a => (continuous_centEnv (hh n) a).measurable) (fun n a ω => centEnv_nonneg _ a ω)
    (fun n a => (centEnv_bdd (fun j => (hF.order j).1) (hh n) (hh1 n)).imp fun B hB ω => hB a ω) hES
    (hS Cs ρ)

/-- The Christoffel bound for every representation of `centModel` (any `Dr`, `D2r`, envelopes, radius). -/
theorem centModel_chrW {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ Dr D2r Me ρ n x,
      chrW (((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).l2Rep Dr D2r Me ρ).φ n) x ≤ C₀ := by
  set M := centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
  obtain ⟨c, C, hc, -, hb⟩ := hE.bounds
  obtain ⟨A, hA, hg⟩ := hasFDerivAt_f0 hF
  have hf0 : ∀ n, M.fθ n M.ϑ0 = fun ω => Real.exp (L x₀ ω) := fun n => by
    funext ω
    show Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω) = _
    rw [cent_ofJet]
  exact M.l2Rep_chrW_bounded hf0 hc (s := 2 * x₀.2.2)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).1)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).2) (by linarith [hE.decay])
    hDd hDd0 hgrid hA (fun η => (hg η).1) (fun η => (hg η).2.2)

end localCs

section projL2

variable {q r : ℕ}

lemma P3FoldCov.l2Rep_proj (C : P3FoldCov q r d) (W : ∀ n, Matrix (Fin (C.N n)) (Fin (C.N n)) ℝ)
    (hpos : ∀ n ω, 0 < C.F n 0 C.η0 ω) (hmeas : ∀ n, Measurable (C.F n 0 C.η0))
    (hW : ∀ n, IsUnit (W n).det) (hWW : ∀ n, W n * (W n)ᵀ = C.Sig n 0 C.η0)
    (Dr : ℕ → (Fin q → ℝ) → P3Vec r → EuclideanSpace ℝ (Fin d) × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2r : ℕ → Fin q → (Fin q → ℝ) → P3Vec r → EuclideanSpace ℝ (Fin d) × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin q → EuclideanSpace ℝ (Fin d) × Fin 2 → ℝ) (ρ : ℕ → EuclideanSpace ℝ (Fin d) × Fin 2 → ℝ) :
    (C.l2Rep W hpos hmeas hW hWW Dr D2r Me ρ).ν = (fun n => csMeas (volume.restrict (Ch (C.h n)))) ∧
    (C.l2Rep W hpos hmeas hW hWW Dr D2r Me ρ).M = Me ∧
    (C.l2Rep W hpos hmeas hW hWW Dr D2r Me ρ).ρ = ρ ∧
    (C.l2Rep W hpos hmeas hW hWW Dr D2r Me ρ).D2r = D2r ∧
    (C.l2Rep W hpos hmeas hW hWW Dr D2r Me ρ).η₀ = C.η0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

end projL2

namespace L2Rep

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X]

/-- Two `L²` representations with the same data at their base points (`ν`, `φ`, envelopes, radius, and
`r`, `∂r`, `∂²r` at `η₀`). -/
structure SameBase (R R' : L2Rep q N m X) : Prop where
  ν : R.ν = R'.ν
  φ : R.φ = R'.φ
  M : R.M = R'.M
  ρ : R.ρ = R'.ρ
  r : ∀ n u, R.r n u R.η₀ = R'.r n u R'.η₀
  Dr : ∀ n u, R.Dr n u R.η₀ = R'.Dr n u R'.η₀
  D2r : ∀ n a u, R.D2r n a u R.η₀ = R'.D2r n a u R'.η₀

variable {R R' : L2Rep q N m X}

lemma SameBase.dr (hs : SameBase R R') (n : ℕ) (a : Fin q) (u : Fin q → ℝ) :
    R.dr n a u R.η₀ = R'.dr n a u R'.η₀ := by
  funext x; simp only [L2Rep.dr, hs.Dr]

/-- `LocalM` reads a representation only at its base point. -/
theorem SameBase.localM (hs : SameBase R R') (h : R'.LocalM) : R.LocalM := by
  obtain ⟨h2, h4, hE⟩ := h
  refine ⟨fun T ε hε => ?_, ?_, fun T => ?_⟩
  · filter_upwards [h2 T ε hε] with n hn u hu η hη a
    rw [Set.mem_singleton_iff] at hη; subst hη
    rw [hs.dr, hs.ν, hs.φ]; exact hn u hu _ rfl a
  · unfold HF4; rw [hs.ν, hs.φ, hs.M, hs.ρ]; exact h4
  · filter_upwards [hE T] with n hn u hu η hη
    rw [Set.mem_singleton_iff] at hη; subst hη
    have := hn u hu _ rfl
    unfold Ept at this ⊢
    simpa only [hs.r, hs.Dr, hs.D2r, hs.M] using this

/-- `Reg` reads a representation only at its base point. -/
theorem SameBase.reg (hs : SameBase R R') (h : R'.Reg) : R.Reg := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun n u => ?_, fun n a => ?_, ?_⟩
  · rw [hs.r, hs.ν]; exact h1 n u
  · rw [hs.dr, hs.ν]; exact h2 n a
  · simpa only [hs.M, hs.φ, hs.ν] using h3

end L2Rep

section stdRep

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ}

/-- `ρ = |ω|_∞` `ν`-a.e. for a representation on `L²(C_h)` with radius `dist(ω,Λ_h^*)`. -/
lemma l2Std_rho_ae {R : L2Rep q N m (E × Fin 2)} {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hν : R.ν = fun n => csMeas (volume.restrict (Ch (h n) : Set E))) (hρ : R.ρ = l2RhoD h) (n : ℕ) :
    ∀ᵐ x ∂R.ν n, R.ρ n x = ‖WithLp.ofLp x.1‖ := by
  rw [hν, hρ]
  show ∀ᵐ x ∂csMeas (volume.restrict (Ch (h n) : Set E)), l2RhoD h n x = ‖WithLp.ofLp x.1‖
  have hS : MeasurableSet {x : E × Fin 2 | l2RhoD h n x = ‖WithLp.ofLp x.1‖} :=
    measurableSet_eq_fun (measurable_l2RhoD h n) ((WithLp.measurable_ofLp _ _).comp measurable_fst).norm
  have hone : ∀ i : Fin 2, ∀ᵐ x ∂(volume.restrict (Ch (h n) : Set E)).map (fun ω : E => (ω, i)),
      l2RhoD h n x = ‖WithLp.ofLp x.1‖ := fun i => by
    rw [ae_map_iff (emb i).measurable.aemeasurable hS]
    exact ae_restrict_of_forall_mem (measurableSet_Ch _) fun ω hω => infDist_eq_norm_of_mem_Ch (hh n) hω
  unfold csMeas
  exact ae_add_measure_iff.2 ⟨hone 0, hone 1⟩

/-- `ν{ρ ≤ A} ≤ 2(2A)^d` for a representation on `L²(C_h)` with radius `dist(ω,Λ_h^*)`. -/
lemma l2Std_vol {R : L2Rep q N m (E × Fin 2)} {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hν : R.ν = fun n => csMeas (volume.restrict (Ch (h n) : Set E))) (hρ : R.ρ = l2RhoD h) (n : ℕ) {A : ℝ}
    (hA : 0 ≤ A) : R.ν n {x | R.ρ n x ≤ A} ≤ ENNReal.ofReal (2 * 2 ^ d * A ^ d) := by
  have hset : {x | R.ρ n x ≤ A} =ᵐ[R.ν n] {x : E × Fin 2 | ‖WithLp.ofLp x.1‖ ≤ A} :=
    (l2Std_rho_ae hh hν hρ n).mono fun x hx => by
      show R.ρ n x ≤ A ↔ ‖WithLp.ofLp x.1‖ ≤ A; rw [hx]
  rw [measure_congr hset, hν]
  have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 := (WithLp.measurable_ofLp _ _).comp measurable_fst
  have hS : MeasurableSet {x : E × Fin 2 | ‖WithLp.ofLp x.1‖ ≤ A} := measurableSet_le hof.norm measurable_const
  show csMeas (volume.restrict (Ch (h n) : Set E)) {x : E × Fin 2 | ‖WithLp.ofLp x.1‖ ≤ A} ≤ _
  have hpre : ∀ i : Fin 2, (fun ω : E => (ω, i)) ⁻¹' {x : E × Fin 2 | ‖WithLp.ofLp x.1‖ ≤ A} =
      WithLp.ofLp ⁻¹' Metric.closedBall (0 : Fin d → ℝ) A := fun i => by
    ext ω; simp [mem_closedBall_zero_iff]
  have hone : ∀ i : Fin 2, (volume.restrict (Ch (h n) : Set E)).map (fun ω : E => (ω, i))
      {x : E × Fin 2 | ‖WithLp.ofLp x.1‖ ≤ A} ≤ ENNReal.ofReal ((2 * A) ^ d) := fun i => by
    rw [Measure.map_apply (emb i).measurable hS, hpre]
    refine (Measure.restrict_le_self _).trans ?_
    rw [(PiLp.volume_preserving_ofLp (ι := Fin d)).measure_preimage measurableSet_closedBall.nullMeasurableSet,
      Real.volume_pi_closedBall _ hA, Fintype.card_fin]
  unfold csMeas
  rw [FunLike.coe_add, Pi.add_apply]
  calc _ ≤ ENNReal.ofReal ((2 * A) ^ d) + ENNReal.ofReal ((2 * A) ^ d) := add_le_add (hone 0) (hone 1)
    _ = ENNReal.ofReal (2 * 2 ^ d * A ^ d) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), mul_pow]; ring_nf

/-- **(F5)** for a representation on `L²(C_h)` with radius `dist(ω,Λ_h^*)` and a Christoffel bound. -/
theorem l2Std_hF5 {R : L2Rep q N m (E × Fin 2)} {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hν : R.ν = fun n => csMeas (volume.restrict (Ch (h n) : Set E))) (hρ : R.ρ = l2RhoD h) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hchr : ∀ n x, chrW (R.φ n) x ≤ C₀) : ∃ C₀', R.HF5 C₀' d :=
  ⟨_, R.hF5_of_chrW (Cv := 2 * 2 ^ d) hC₀ d (fun n => by rw [hρ]; exact measurable_l2RhoD h n)
    (Eventually.of_forall fun n x => hchr n x)
    (Eventually.of_forall fun n A hA => l2Std_vol hh hν hρ n (zero_le_one.trans hA))⟩

/-- **The tail condition of (N)** `HW w'` for a representation on `L²(C_h)` with radius `dist(ω,Λ_h^*)`,
`w' = (1+|t|)^{-γ'}`, `2γ' > d`. -/
theorem l2Std_hW {R : L2Rep q N m (E × Fin 2)} {h : ℕ → ℝ} (hh' : ∀ n, 0 < h n)
    (hν : R.ν = fun n => csMeas (volume.restrict (Ch (h n) : Set E))) (hρ : R.ρ = l2RhoD h)
    {γ' : ℝ} (hγ' : (d : ℝ) < 2 * γ') : R.HW (wN γ') := by
  have hd0 := (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hpos : 0 < γ' := by linarith
  have hr : (Module.finrank ℝ (Fin d → ℝ) : ℝ) < 2 * γ' := by simpa [Module.finrank_fin_fun] using hγ'
  have hwc : Continuous (wN γ') := (continuous_const.add continuous_abs).rpow_const fun t =>
    Or.inl (by positivity : (0 : ℝ) < 1 + |t|).ne'
  set G : ℝ → (Fin d → ℝ) → ℝ := fun A => Set.indicator {ω : Fin d → ℝ | A < ‖ω‖} (fun ω => (1 + ‖ω‖) ^ (-(2 * γ')))
    with hG
  refine ⟨fun t => ⟨wN_nonneg γ' t, wN_le_one hpos.le t⟩, (tendsto_rpow_neg_atTop hpos).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop), fun A => 2 * ∫ ω, G A ω, ?_,
      Eventually.of_forall fun n A _ => ?_⟩
  · simpa using (tendsto_integral_tail_one_add_norm (μ := (volume : Measure (Fin d → ℝ))) hr).const_mul 2
  have hh := hh' n
  set Λ := dualLattice (d := d) (h n)
  have hdc : Continuous fun ω : Fin d → ℝ => Metric.infDist ω Λ := Metric.continuous_infDist_pt _
  set g : (Fin d → ℝ) → ℝ := Set.indicator {ω | A < Metric.infDist ω Λ} (fun ω => wN γ' (Metric.infDist ω Λ) ^ 2)
    with hg
  have hgm : Measurable g := ((hwc.measurable.comp hdc.measurable).pow_const 2).indicator
    (measurableSet_lt measurable_const hdc.measurable)
  have hw01 : ∀ t, 0 ≤ wN γ' t ^ 2 ∧ wN γ' t ^ 2 ≤ 1 := fun t =>
    ⟨sq_nonneg _, by have := wN_nonneg γ' t; have := wN_le_one hpos.le t; nlinarith⟩
  have hgB : ∀ ω, |g ω| ≤ 1 := fun ω => by
    by_cases hω : ω ∈ {ω | A < Metric.infDist ω Λ}
    · rw [hg, Set.indicator_of_mem hω, abs_of_nonneg (hw01 _).1]; exact (hw01 _).2
    · rw [hg, Set.indicator_of_notMem hω]; simp
  have hfin : IsFiniteMeasure (volume.restrict (Ch (h n) : Set E)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_Ch_ne_top _).lt_top⟩
  rw [hν, hρ]
  have hS : MeasurableSet {x : E × Fin 2 | A < l2RhoD h n x} :=
    measurableSet_lt measurable_const (measurable_l2RhoD h n)
  have hiw : Integrable (fun ω : E => wN γ' (Metric.infDist (WithLp.ofLp ω) Λ) ^ 2)
      (volume.restrict (Ch (h n) : Set E)) :=
    Integrable.of_bound (((hwc.measurable.comp hdc.measurable).pow_const 2).comp
      (WithLp.measurable_ofLp _ _)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hw01 _).1]; exact (hw01 _).2)
  refine ⟨(integrable_csMeas (f := fun x : E × Fin 2 => wN γ' (l2RhoD h n x) ^ 2) hiw hiw).restrict, ?_⟩
  rw [← integral_indicator hS]
  have e : Set.indicator {x | A < l2RhoD h n x} (fun x => wN γ' (l2RhoD h n x) ^ 2) =
      fun x => g (WithLp.ofLp x.1) := rfl
  rw [e]
  show ∫ x, g (WithLp.ofLp (x : E × Fin 2).1) ∂csMeas (volume.restrict (Ch (h n) : Set E)) ≤ _
  rw [P3FoldModelAB.integral_csMeas_fst hh hgm hgB]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have hGi : Integrable (G A) := (integrable_one_add_norm hr).indicator
    (measurableSet_lt measurable_const measurable_norm)
  calc ∫ ω in gridCube (d := d) (h n) 0, g ω = ∫ ω in gridCube (d := d) (h n) 0, G A ω :=
        setIntegral_congr_fun measurableSet_Icc fun ω hω => by
          have hn : ‖ω‖ ≤ π / h n := by
            have := (mem_gridCube (by rw [sub_zero, one_mul]; positivity)).1 hω
            simpa using this
          have hinf : Metric.infDist ω Λ = ‖ω‖ := by
            have := infDist_dualLattice_eq hh ω 0 (by simpa using hn)
            simpa using this
          have hpow : wN γ' ‖ω‖ ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ')) := by
            unfold wN
            rw [abs_of_nonneg (norm_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; push_cast; ring
          simp only [hg, hG, Set.indicator, Set.mem_ofPred_eq, hinf, hpow]
    _ ≤ ∫ ω, G A ω := setIntegral_le_integral hGi (ae_of_all _ fun ω => by
          simp only [hG, Set.indicator]; split_ifs <;> positivity)

end stdRep

section cnRep

open Classical

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- `F_{0,η₀} = (f_{ϑ₀,η₀})_h`, as the slice `centSlice η₀` writes it. -/
noncomputable abbrev cnF0 (n : ℕ) : E → ℝ :=
  (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n 0
    (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.η0

/-- `∂_ur_{u,η}` of the nuisance representation: `∑ₐ Δ_aa(∂_aF^c_{u,η})_h/F_{0,η₀}·e_aᵀ`. -/
noncomputable def cnDr (n : ℕ) (u : Fin (p + 2) → ℝ) (η : P3Vec r) (x : E × Fin 2) : (Fin (p + 2) → ℝ) →L[ℝ] ℝ :=
  ∑ a, (Δ n a * foldE (h n) ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).dθ n
      ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).ptS n (WithLp.toLp 2 u)) a) x.1 /
    cnF0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x.1) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + 2) => ℝ) a

/-- The envelopes `M_a = C_sΔ_aaM^h_a`. -/
noncomputable def cnMe (Cs : ℝ) (n : ℕ) (a : Fin (p + 2)) (x : E × Fin 2) : ℝ :=
  Cs * (Δ n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x)

/-- The slice representation at `η₀` (`centSlice η₀`, envelopes `cnMe`, radius `dist(ω,Λ_h^*)`). -/
noncomputable def cnRepS (Cs : ℝ) : L2Rep (p + 2) (P3Vec r) N (E × Fin 2) :=
  (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).l2Rep
    (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).DrN
    ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).D2rN (centD2N (L (cnH H η0 η0)) x₀ h))
    (cnMe (γ := γ) Δ h Cs) (l2RhoD h)

lemma cnRepS_η₀ (Cs : ℝ) : (cnRepS hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).η₀ = η0 := rfl

lemma cnF_eta0 (n : ℕ) (u : P3Vec (p + 2)) (ω : E) :
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η0 ω =
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n u
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.η0 ω := by
  rw [centSlice_η0]; rfl

/-- **The `L²(C_h)` representation of the centred model with nuisance**, at `η₀`: the slice representation with
`r_{u,η} = F_{u,η}/F_{0,η₀} - 1` and `∂_ur = cnDr` at every `η`. -/
noncomputable def cnRep (Cs : ℝ) : L2Rep (p + 2) (P3Vec r) N (E × Fin 2) :=
  { cnRepS hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs with
    r := fun n u η x => (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n (WithLp.toLp 2 u) η x.1 /
      cnF0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 - 1
    r_zero := fun n x => by
      rw [cnRepS_η₀, WithLp.toLp_zero, cnF_eta0, div_self ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm
        η0).F_zero_pos n x.1).ne', sub_self]
    Dr := cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm }

lemma cnRep_η₀ (Cs : ℝ) : (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).η₀ = η0 := rfl

lemma cnRep_r (Cs : ℝ) (n : ℕ) (u : Fin (p + 2) → ℝ) (η : P3Vec r) (x : E × Fin 2) :
    (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).r n u η x =
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n (WithLp.toLp 2 u) η x.1 /
        cnF0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 - 1 := rfl

/-- `cnRep` and the slice representation agree at `η₀`. -/
theorem cnRep_sameBase (Cs : ℝ) :
    L2Rep.SameBase (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs)
      (cnRepS hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs) where
  ν := rfl
  φ := rfl
  M := rfl
  ρ := rfl
  r n u := by
    funext x
    rw [cnRep_r, cnRep_η₀, cnF_eta0]
    rfl
  Dr n u := by
    funext x
    rw [cnRep_η₀]
    rfl
  D2r n a u := rfl

theorem cnRep_localM {Cs : ℝ} (hL : (cnRepS hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).LocalM) :
    (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).LocalM :=
  (cnRep_sameBase hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).localM hL

theorem cnRep_reg {Cs : ℝ} (hR : (cnRepS hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).Reg) :
    (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).Reg :=
  (cnRep_sameBase hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).reg hR

/-- **Whitening** of `Σ(u,η)` of the nuisance model in the coordinates of `η₀`. -/
theorem cnRep_whitens (Cs : ℝ) :
    (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).WhitensCov
      (fun n u η => (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) η)
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).sqrtW := by
  intro n
  set S := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set C := centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm
  have hWW' : S.sqrtW n * (S.sqrtW n)ᵀ =
      specCov (volume.restrict (Ch (h n))) (S.toFoldCov.x n) (cnF0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n) := by
    have h1 := S.sqrtW_mul n
    unfold P3FoldCov.Sig at h1
    rw [h1, specCov_indicator_Ch]
    rfl
  refine ⟨S.sqrtW_unit n, ?_, fun u η => ?_⟩
  · rw [cnRep_η₀]; show _ = C.Sig n (WithLp.toLp 2 0) η0
    have h1 := S.sqrtW_mul n
    unfold P3FoldCov.Sig at h1 ⊢
    rw [show C.F n (WithLp.toLp 2 0) η0 = S.toFoldCov.F n 0 S.toFoldCov.η0 from funext fun ω => by
      rw [WithLp.toLp_zero]; exact cnF_eta0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 ω]
    exact h1
  · have key := whiten_csBasis (S.F_zero_pos n) (S.F_zero_meas n) (S.toFoldCov.F_int n 0 _) _ _ (S.sqrtW_unit n)
      hWW' (C.F_int n (WithLp.toLp 2 u) η)
    beta_reduce
    unfold P3FoldCov.Sig
    rw [specCov_indicator_Ch]
    exact key

lemma cnRep_ν (Cs : ℝ) : (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).ν =
    fun n => csMeas (volume.restrict (Ch (h n) : Set E)) := rfl

lemma cnRep_ρ (Cs : ℝ) : (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).ρ = l2RhoD h := rfl

lemma cnRep_M (Cs : ℝ) : (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).M = cnMe (γ := γ) Δ h Cs := rfl

/-- `F_{u,η} = (f_{A_h(ϑ₀^c+Δu),η})_h` is measurable. -/
lemma cnF_meas (n : ℕ) (u : P3Vec (p + 2)) (η : P3Vec r) :
    Measurable ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η) :=
  P3FoldModelN.foldE_meas ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).fθ_meas n _
    ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).ptS_mem n u)) _

/-- `∂_ar_{0,η} = Δ_aa(∂_aF^c_{0,η})_h/F_{0,η₀}`. -/
lemma cnRep_dr0 (Cs : ℝ) (n : ℕ) (a : Fin (p + 2)) (η : P3Vec r) (x : E × Fin 2) :
    (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).dr n a 0 η x =
      Δ n a * (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).dF n η a x.1 /
        cnF0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 := by
  show cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η x (Pi.single a 1) = _
  unfold cnDr
  rw [FinRep.sum_smul_proj_single, WithLp.toLp_zero,
    (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).ptS_zero]
  rfl

/-- **The measurability side conditions of (c)** at every `η`. -/
theorem cnRep_regC (Cs : ℝ) (η : P3Vec r) : (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).RegC η := by
  have hof : Measurable fun x : E × Fin 2 => x.1 := measurable_fst
  have hF0 := (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).F_zero_meas
  refine ⟨fun n => measurable_l2RhoD h n, fun n => ?_, fun n a => ?_⟩
  · show AEStronglyMeasurable (fun x : E × Fin 2 =>
      (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n (WithLp.toLp 2 0) η x.1 /
        cnF0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 - 1) _
    exact ((((cnF_meas hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n _ η).comp hof).div ((hF0 n).comp hof)).sub_const
      1).aestronglyMeasurable
  · have e : (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).dr n a 0 η = fun x =>
        Δ n a * (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).dF n η a x.1 /
          cnF0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 :=
      funext (cnRep_dr0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs n a η)
    rw [e]
    exact ((((P3FoldModelN.foldE_meas ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).dθ_meas n a)
      (h n)).comp hof).const_mul _).div ((hF0 n).comp hof)).aestronglyMeasurable

/-- **(F5)** for `cnRep` (Christoffel bound of the slice at `η₀`, `ν{ρ ≤ A} ≤ 2(2A)^d`). -/
theorem cnRep_hF5 {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs : ℝ) :
    ∃ C₀, (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).HF5 C₀ d := by
  have he := cnH_mem hH.η0_mem η0
  obtain ⟨C₀, hC₀, hchr⟩ := centModel_chrW (hH.E _ he) (hH.F _ he) hU hUc hx₀ (hH.logScale _ he) N η0 Δ noise
    h m hΔ hh hh1 hm hDd hDd0 hgrid
  exact l2Std_hF5 hh (cnRep_ν hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs)
    (cnRep_ρ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs) hC₀ fun n x => by
      show chrW ((cnRepS hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).φ n) x ≤ C₀
      unfold cnRepS centSlice
      exact hchr _ _ _ _ n x

theorem cnRep_hW (Cs : ℝ) : (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).HW (wN γ') := by
  have := hH.γ'_gt
  exact l2Std_hW hh (cnRep_ν hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs)
    (cnRep_ρ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs) (by linarith)

/-- `(∂_aF^c_{0,η})_h` is integrable on `C_h`. -/
lemma cnDF_int (n : ℕ) (η : P3Vec r) (a : Fin (p + 2)) :
    IntegrableOn ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).dF n η a) (Ch (h n) : Set E) := by
  set M := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η
  refine Measure.integrableOn_of_bounded (M := M.B n * foldOneConst 1 (M.s n) d) (volume_Ch_ne_top _)
    (P3FoldModelN.foldE_meas (M.dθ_meas n a) _).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_foldSum_le (M.s_gt n) (M.hh n) (fun ξ => M.dhi n _ (M.mem0 n) a ξ) _).trans
    (mul_le_mul_of_nonneg_left (foldSum_wpow_le (M.s_gt n) (M.hh n) (M.hh1 n) _) (M.B_nonneg n))

/-- The factor `V` of `Σ(0,η₀)` (that of the slice at `η₀`), typed on `ℝ^{Nₙ}`. -/
noncomputable def cnV (n : ℕ) : Matrix (Fin (N n)) (Fin (N n)) ℝ :=
  (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).sqrtW n

/-- `Σ'_a(η) = Δ_aa Σ[(∂_aF^c_{0,η})_h]`, typed on `ℝ^{Nₙ}`. -/
noncomputable def cnDSig (n : ℕ) (η : P3Vec r) (a : Fin (p + 2)) : Matrix (Fin (N n)) (Fin (N n)) ℝ :=
  (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Δ n a •
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.dSig n η a

/-- **`V⁻¹Σ'_a(η)V⁻ᵀ = B_a(η)`** for the nuisance model (the `repB` link of `P3PaperHypNuisL2`). -/
theorem cnRep_repB (Cs : ℝ) (n : ℕ) (a : Fin (p + 2)) (η : P3Vec r) :
    (cnV hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n)⁻¹ * cnDSig hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η a *
      ((cnV hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n)⁻¹)ᵀ =
      (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).Beta n a η := by
  set S := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set C := centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm
  set F0 := cnF0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n
  have hF0 : ∀ ω, F0 ω ≠ 0 := fun ω => (S.F_zero_pos n ω).ne'
  have hgw : (fun ω => Δ n a * C.dF n η a ω / F0 ω * F0 ω) = fun ω => Δ n a * C.dF n η a ω := by
    funext ω; rw [div_mul_cancel₀ _ (hF0 ω)]
  have hgm : AEStronglyMeasurable (fun ω => Δ n a * C.dF n η a ω / F0 ω) (volume.restrict (Ch (h n) : Set E)) :=
    (((P3FoldModelN.foldE_meas ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).dθ_meas n a)
      (h n)).const_mul _).div (S.F_zero_meas n)).aestronglyMeasurable
  have hint : Integrable (fun ω => Δ n a * C.dF n η a ω / F0 ω * F0 ω) (volume.restrict (Ch (h n) : Set E)) := by
    rw [hgw]; exact (cnDF_int hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η a).const_mul _
  have key := l2Mat_csBasis (μ := volume.restrict (Ch (h n) : Set E)) (w := F0) (fun ω => (S.F_zero_pos n ω).le)
    (S.F_zero_meas n) hgm hint (S.toFoldCov.x n) (S.sqrtW n)⁻¹
  rw [hgw, specCov_const_mul, ← specCov_indicator_Ch] at key
  have e : (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).Beta n a η =
      l2Mat (csMeas (volume.restrict (Ch (h n) : Set E))) (csBasis F0 (S.toFoldCov.x n) (S.sqrtW n)⁻¹)
        (fun p => Δ n a * C.dF n η a p.1 / F0 p.1) := by
    show l2Mat _ _ _ = _
    congr 1
    funext x
    exact cnRep_dr0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs n a η x
  rw [e, key]
  rfl

end cnRep

end MLEJets.Bridge

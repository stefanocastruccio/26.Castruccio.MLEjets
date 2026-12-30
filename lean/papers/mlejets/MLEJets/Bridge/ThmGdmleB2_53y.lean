import MLEJets.Bridge.ThmGdmlePaper_53y

/-!
# `thm:gdmle`(b), second clause: (a) with the nuisance held at `η*`, under every `P_{ϑ₀,η}`

Paper: `supp/part1.tex` l.313-315 (`thm:gdmle`(b): "and so does (a) with the nuisance held at any `η* ∈ H`, under
every `P_{ϑ₀,η}`").

* `MlRenormR53y.ml_renorm_at_53y` (general): `ml_renorm_53y` under `P_{ϑ₀,η}`: from the expansion
  `û = Γₙ(η₀)⁻¹Zₙ(η) + o_P(1)` under `P_η` (`ExpandsUnder η η`), `AttainsAt η`, `Γₙ(η₀) → Γ`, `Γₙ(η) → Γ ≻ 0` and
  `ρ → 1`: the expansion in the norming `Δ/ρ` with the limit `Γ`, and `ρ ⊙ û ⇒ N(0,Γ⁻¹)` under `P_η`.
* **`thm_gdmle_b2_paper_53y`**: on the model of `cor_verify_a_paper` (its hypotheses), for every
  maximiser selection over `Θ × H₁` (`H₁ ∈ {{η*}, H}`) with measurable `û` and every `η ∈ H`, under `P_{ϑ₀,η}`:
  `Δₙ⁻¹(ϑ̂ - ϑ₀) - Γ⁻¹Zₙ^{paper}(η) → 0` in probability and `Δₙ⁻¹(ϑ̂ - ϑ₀) ⇒ N(0,Γ⁻¹)`, with the paper's
  `Δₙ = gdlanDelta`, `Γ = gdlanGamma` and `Zₙ^{paper}(η) = (Δₙ/Δ) ⊙ Zₙ(η)` (`= Δₙ∇ℓₙ(ϑ₀,η)`).
  `Γₙ(η) → Γ` is (c1) of `genlan_P1Score_model` on `H`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.MlRenormR53y

open MeasureTheory Filter Topology Matrix AsymptoticStats ProbabilityTheory

open GaussianLean.Skeleton.LK in
/-- **`ml_renorm_53y` under `P_{ϑ₀,η}`**; see the module docstring. -/
theorem ml_renorm_at_53y {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*} (E : Exper Ω q N)
    (η : N) (hP : ∀ n v, IsProbabilityMeasure (E.P n v η))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) {ρ : ℕ → Fin q → ℝ}
    (hρ : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1))
    (hΓn : Tendsto (fun n => E.Γ n E.η₀) atTop (𝓝 Γ)) (hΓη : Tendsto (fun n => E.Γ n η) atTop (𝓝 Γ))
    (u : ∀ n, Ω n → Fin q → ℝ) (hm : ∀ n, Measurable (u n))
    (hexp : GaussianLean.Skeleton.LK.ConvP (Pb E η) (fun n ω => ‖u n ω - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n η ω‖))
    (hatt : AttainsAt E u η) :
    letI : ∀ n, IsProbabilityMeasure (Pb E η n) := fun n => hP n 0
    AsymptoticStats.ConvP (Pb E η)
      (fun n ω => ‖(fun a => ρ n a * u n ω a) - Γ⁻¹ *ᵥ (fun a => (ρ n a)⁻¹ * E.Z n η ω a)‖) ∧
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun a => ρ n a * u n ω a)) atTop id (Pb E η)
      (multivariateGaussian 0 Γ⁻¹) := by
  have : ∀ n, IsProbabilityMeasure (Pb E η n) := fun n => hP n 0
  have hAB := hatt (fun n v => hP n v) (fun n => (hm n).aemeasurable) id Γ strictMono_id hΓη hΓ
  have h0 := hAB 0
  simp only [sub_zero] at h0
  have hdiagT : Tendsto (fun n => diagonal (ρ n)) atTop (𝓝 1) := by
    rw [← Matrix.diagonal_one]
    exact (continuous_id.matrix_diagonal.tendsto _).comp (tendsto_pi_nhds.2 hρ)
  have hD := AsymptoticStats.TendstoInDistribution.matrix_mulVec_of_tendsto h0 hdiagT
  have hD' : TendstoInDistribution
      (fun n ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (ρ n)) (WithLp.toLp 2 (u n ω))) atTop
      (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) (id ω)) (Pb E η)
      (multivariateGaussian 0 Γ⁻¹) := hD
  have e1 : (fun n ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (ρ n)) (WithLp.toLp 2 (u n ω))) =
      fun n ω => WithLp.toLp 2 (fun a => ρ n a * u n ω a) := by
    funext n ω
    rw [Matrix.toEuclideanCLM_toLp]
    congr 1
    funext a
    simp [Matrix.mulVec_diagonal]
  have e2 : (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) (id ω)) = id := by
    funext ω; simp
  rw [e1, e2] at hD'
  refine ⟨?_, hD'⟩
  have hu : ∀ a, AsymptoticStats.BddP (Pb E η) (fun n ω => u n ω a) := by
    intro a
    have hb := AsymptoticStats.bddP_norm_of_tendstoInDistribution h0
    refine hb.of_abs_le fun n ω => ?_
    rw [abs_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (WithLp.toLp 2 (u n ω)) a
  exact convP_renorm_53y (P := Pb E η) (Z := fun n ω => E.Z n η ω) hΓn
    (isUnit_iff_ne_zero.2 hΓ.det_pos.ne') hρ hexp hu

end MLEJets.MlRenormR53y

namespace MLEJets.Bridge.P1ScoreLocal'

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric ProbabilityTheory
open MLEJets.GdmleR53y MLEJets.Bridge.GdklR53y MLEJets.MlRenormR53y

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 4000000 in
/-- **`thm:gdmle`(b), second clause, paper form**: (a) under every `P_{ϑ₀,η}`, `η ∈ H`; see the module docstring.
Hypotheses: those of `cor_verify_a_paper`. -/
theorem thm_gdmle_b2_paper_53y (P : P1ScoreLocal' (q + 1) N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) {Dset : Set E}
    {lo hi : Fin (q + 1) → ℝ} (hbox : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2)
    (hD : Bornology.IsBounded Dset) (hfr : volume (frontier Dset) = 0) (hvol : 0 < (volume (closure Dset)).toReal)
    (hxD : ∀ n j, x n j ∈ Dset) (hdes : Part1Lower.AssDesign Dset x)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0 : P.γ 0 = 0)
    (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin q, Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin q) ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {Cω ρ1 : ℝ} (hCω : 0 ≤ Cω) (hℓd : ∀ ω, ρ1 ≤ ‖ω‖ → DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) ω)
    (hℓb : ∀ ω, ρ1 ≤ ‖ω‖ → ‖fderiv ℝ (P.ℓ P.θ0 P.η0) ω‖ ≤ Cω / (1 + ‖ω‖))
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin q) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (G : (Fin q → ℝ) → E → ℝ) (hfac : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω = ϑ 0 + G (Fin.tail ϑ) ω)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hbox))).extend R hR
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Icc lo hi) Dset
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Dset)
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    let cD := 2 * ((volume (closure Dset)).toReal / (2 * d * (2 * π) ^ d))
    let Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
      (gdlanGamma (Part1Lower.gramDir σ)).submatrix (finSuccEquiv q) (finSuccEquiv q)
    let g : ℕ → Fin (q + 1) → ℝ := fun n a => gdlanDelta cD (Part1Lower.gramDir σ) (n + 1) (finSuccEquiv q a)
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin (q + 1) → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S → (∀ n, Measurable fun ω => (S n ω).1) →
      ∀ η ∈ H,
      letI : ∀ n, IsProbabilityMeasure (Pb M.E η n) := fun n =>
        (CovData.isCovExper_toExper _).isProbabilityMeasure_all n 0 η
      AsymptoticStats.ConvP (Pb M.E η) (fun n ω =>
        ‖(fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / g n a) -
          Γ⁻¹ *ᵥ (fun a => (g n a / M.Δ n a) * M.E.Z n η ω a)‖) ∧
      TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / g n a))
        atTop id (Pb M.E η) (multivariateGaussian 0 Γ⁻¹) := by
  intro Pe M cD Γ g
  obtain ⟨hττ, hconv, hinfo, hid, hML, hField⟩ := P.cor_verify_a_paper hR hd hx hbox hΘU hC2 hD hfr hvol hxD hdes
    hu hγ0 hγ hdiff hgrad hCω hℓd hℓb hσm hσb hlim hA G hfac hH hHR hHc hHv hη₀ hint hηs
  set f := finSuccEquiv q
  set A := Part1Lower.gramDir σ
  have hΓpd : Γ.PosDef := (gdlanGamma_posDef A hA (Part1Lower.gramDir_symm σ)).submatrix f.injective
  have hΓdiag : ∀ a, Γ a a = 1 := fun a => gdlanGamma_diag_53y hA (f a)
  -- the model's information and norming along `n ↦ n + 1`
  have hconv' : ∀ a b, Tendsto (fun n => g n a * M.I n a b * g n b) atTop (𝓝 (Γ a b)) :=
    fun a b => (hconv a b).comp (tendsto_add_atTop_nat 1)
  have hgpos : ∀ a, ∀ᶠ n in atTop, 0 < g n a ∧ 0 < M.I n a a := by
    intro a
    have h := hconv' a a
    rw [hΓdiag] at h
    filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    have hg0 : 0 ≤ g n a := gdlanDelta_nonneg_53y cD A (n + 1) (f a)
    have hg : 0 < g n a := by
      rcases hg0.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at hn; simp at hn
    refine ⟨hg, ?_⟩
    by_contra hI; replace hI := not_lt.1 hI
    have : g n a * M.I n a a * g n a ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hg.le hI; nlinarith
    linarith
  have hΔeq : ∀ n a, M.Δ n a = 1 / √(M.I n a a) := fun n a => rfl
  -- `ρₙ = Δ/Δₙ → 1`
  have hρ : ∀ a, Tendsto (fun n => M.Δ n a / g n a) atTop (𝓝 1) := by
    intro a
    have h := hconv' a a
    rw [hΓdiag] at h
    have h2 : Tendsto (fun n => 1 / √(g n a * M.I n a a * g n a)) atTop (𝓝 (1 / √1)) :=
      tendsto_const_nhds.div ((Real.continuous_sqrt.tendsto 1).comp h) (by simp)
    rw [Real.sqrt_one, div_one] at h2
    refine h2.congr' ((hgpos a).mono fun n hn => ?_)
    obtain ⟨hg, hI⟩ := hn
    show _ = M.Δ n a / g n a
    rw [hΔeq, show g n a * M.I n a a * g n a = g n a ^ 2 * M.I n a a by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hg.le]
    field_simp
  -- `Γₙ = diag(Δ) Iₙ diag(Δ) → Γ`
  have hΓlink : ∀ n, M.E.Γ n M.E.η₀ = diagonal (M.Δ n) * M.I n * diagonal (M.Δ n) :=
    fun n => Pe.info_scale (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1))
      (Pe.Δn (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1))) n Pe.η0
  have hΓn : Tendsto (fun n => M.E.Γ n M.E.η₀) atTop (𝓝 Γ) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have h := ((hρ a).mul (hconv' a b)).mul (hρ b)
    rw [one_mul, mul_one] at h
    refine h.congr' (((hgpos a).and (hgpos b)).mono fun n hn => ?_)
    obtain ⟨⟨hga, -⟩, ⟨hgb, -⟩⟩ := hn
    show _ = (M.E.Γ n M.E.η₀) a b
    rw [hΓlink, Matrix.mul_diagonal, Matrix.diagonal_mul]
    field_simp
  have hdet : IsUnit Γ.det := isUnit_iff_ne_zero.2 hΓpd.det_pos.ne'
  intro H₁ hH₁ S hS hSm η hη
  -- (c1) on `H`: `Γₙ(η) - Γₙ(η₀) → 0`
  have hΘc : IsCompact (Icc lo hi) := isCompact_Icc
  have hΘcv : Convex ℝ (Icc lo hi) := convex_Icc lo hi
  have hΘ : Icc lo hi ∈ 𝓝 P.θ0 := box_nhds hbox
  set K : ℕ → ℕ := fun n => n + 1
  set x' : ∀ n, Fin (K n) → E := fun n => x (n + 1)
  have hx' : ∀ n, Function.Injective (x' n) := fun n => hx (n + 1)
  have hxD' : ∀ n j, x' n j ∈ Dset := fun n j => hxD (n + 1) j
  have hΘU' := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hKt : Tendsto K atTop atTop := tendsto_add_atTop_nat 1
  have hK : ∀ n, 1 ≤ K n := fun n => Nat.le_add_left 1 n
  have hγd : ∀ a : Fin (q + 1), 2 * Pe.γ a ≤ d := fun a => by
    refine Fin.cases ?_ (fun j => ?_) a
    · show 2 * P.γ 0 ≤ d
      rw [hγ0, mul_zero]; exact Nat.cast_nonneg d
    · show 2 * P.γ j.succ ≤ d
      rw [hγ j]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hH' : H ⊆ Pe.H' := fun η hη => ⟨hH hη, hHR hη⟩
  have hinfo' : InfoAss (P1ScoreFamily.model Pe K x' hx' (Icc lo hi) Dset (P1ScoreFamily.fieldOt Pe K x' hx' Dset)
      (P1ScoreFamily.trG Pe K x' hx') (P1ScoreFamily.klG Pe K x' hx') (P1ScoreFamily.klM' Pe K x' hx')) := hinfo
  have hF := Pe.fieldThm_t hx' hD hxD' hK hΘ hΘU' hKt hγd hinfo'
  have hlan := genlan_P1Score_model Pe hx' hD hxD' hK hΘ hΘU' hF hKt hγd hinfo' (H₂ := H) (Hc := H)
    ⟨hHc, hHv, subset_rfl, hH'⟩ hη₀
  have hc1 : ∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0) := (hlan.2.1 η hη).1
  have hΓη : Tendsto (fun n => M.E.Γ n η) atTop (𝓝 Γ) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have h := (hc1 a b).add (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hΓn a) b)
    rw [zero_add] at h
    exact h.congr fun n => by ring
  obtain ⟨-, hηall⟩ := hML H₁ hH₁ S hS
  obtain ⟨hexpη, hatt⟩ := hηall η hη
  obtain ⟨h1, h2⟩ := ml_renorm_at_53y M.E η
    (fun n v => (CovData.isCovExper_toExper _).isProbabilityMeasure_all n v _)
    hΓpd hρ hΓn hΓη (fun n ω => (S n ω).1) hSm hexpη hatt
  have hcoord : ∀ n ω, (fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / g n a) =
      fun a => M.Δ n a / g n a * (S n ω).1 a := by
    intro n ω; funext a
    simp only [p3Loc, Pi.add_apply]
    rw [add_sub_cancel_left, mul_div_right_comm]
  refine ⟨h1.congr_abs (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_), ?_⟩
  · rw [hcoord]
    simp only [inv_div]
  · have e : (fun n ω => WithLp.toLp 2 (fun a => (p3Loc P.θ0 (M.Δ n) (S n ω).1 a - P.θ0 a) / g n a)) =
        fun n ω => WithLp.toLp 2 (fun a => M.Δ n a / g n a * (S n ω).1 a) := by
      funext n ω; rw [hcoord]
    rw [e]
    exact h2

end MLEJets.Bridge.P1ScoreLocal'

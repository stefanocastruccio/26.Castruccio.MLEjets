import Mathlib
import MLEJets.Bridge.StratMLDirect_53k
import MLEJets.Bridge.VClauseInterior_53t
import MLEJets.Bridge.CorQuadPaper_53q

/-!
# Minor fixes of review 53t for `cor:quad`

* **Minor point 1 (band rounding)**: `band_cutoff_53w`. The estimator's frequency set is
  `KN_52s d L K₀ N = freqSet d L K₀ (N+1)` with `N = cutoff_53b a h = ⌊h^{-a}⌋₊ - 1`, so (once `h^{-a} ≥ 1`) the band
  is exactly `K₀ ≤ |k| ≤ ⌊h^{-a}⌋₊ = ⌊N⌋` — not `⌊N⌋ - 1` as the remarks said (those docstrings are left
  unchanged; this is the correct statement). `band_subset_paper_53w`: the band lies inside the paper's
  `K₀ ≤ |k| ≤ N` (real `N = h^{-a}`); the shell `⌊N⌋ < |k| ≤ N` is the only difference, a relative `O(1/N)` change
  of `D_{N,jj}`, immaterial asymptotically.
* **Minor point 5 (canonical shift in (a), design (II))**: `ml_efficient_strat_gen_53w` (the design-(II)
  maximum-likelihood statement of `ml_efficient_strat_direct_53k` for any shift `m₀` with `#cells ≥ 1` from `m₀`
  on) and **`ml_efficient_strat_canonical_53w`**: the same with the canonical `m₀ = stratM0_53t D h` (a `Nat.find`
  definition, not chosen by the prover), as in the (b) bundle `cor_quad_paper_b_53t`.
  **`cor_quad_paper_a_strat_ml_53w`**: the design-(II) clause of the (a) bundle `cor_quad_paper_53q`, under the
  hypotheses of `cor_quad_paper_53q`, restated with the canonical `m₀` (the same model `M` as in (b)).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix Set Asymptotics
open scoped Topology

namespace MLEJets.CorQuadMinorR53w

open GaussianLean GaussianLean.Skeleton.LK MLEJets.Bridge MLEJets.StratInfoR53i AsymptoticStats.RandomDesign
open MLEJets.StratMLR53k MLEJets.Bridge.P1ScoreFamily.GenR53k MLEJets.ContPathBridgeR53b MLEJets.CorQuadR53t
open GaussianLean.ContPathR52s

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The band of the estimator is `K₀ ≤ |k| ≤ ⌊N⌋`** (review 53t, minor point 1): for `h^{-a} ≥ 1`, the frequency set
`KN_52s d L K₀ (cutoff_53b a h)` used by `quadMuHat_53e` is `{m ∈ Λ⁺ : K₀ ≤ |2πm/L| ≤ ⌊h^{-a}⌋₊}`. -/
theorem band_cutoff_53w {L K₀ a h : ℝ} (hL : 0 < L) (hN : 1 ≤ h ^ (-a)) (m : Fin d → ℤ) :
    m ∈ KN_52s d L K₀ (cutoff_53b a h) ↔
      lexPos m ∧ K₀ ≤ ‖freqPt L m‖ ∧ ‖freqPt L m‖ ≤ (⌊h ^ (-a)⌋₊ : ℝ) := by
  have h1 : 1 ≤ ⌊h ^ (-a)⌋₊ := Nat.le_floor (by exact_mod_cast hN)
  have e : ((cutoff_53b a h : ℕ) : ℝ) + 1 = (⌊h ^ (-a)⌋₊ : ℝ) := by
    unfold cutoff_53b
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [KN_52s, mem_freqSet hL, e]

/-- The band lies inside the paper's `𝒦_N = {K₀ ≤ |k| ≤ N}`, `N = h^{-a}` real. -/
theorem band_subset_paper_53w {L K₀ a h : ℝ} (hL : 0 < L) (hN : 1 ≤ h ^ (-a)) {m : Fin d → ℤ}
    (hm : m ∈ KN_52s d L K₀ (cutoff_53b a h)) : m ∈ freqSet d L K₀ (h ^ (-a)) := by
  obtain ⟨h1, h2, h3⟩ := (band_cutoff_53w hL hN m).1 hm
  exact (mem_freqSet hL).2 ⟨h1, h2, h3.trans (Nat.floor_le (by linarith))⟩

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

set_option maxHeartbeats 8000000 in
/-- **`cor:quad`(a), design (II), maximum likelihood, any shift `m₀`** (review 53t, minor point 5): the statement of
`ml_efficient_strat_direct_53k` for **every** `m₀` with `#cells ≥ 1` from `m₀` on (the proof is that of
`ml_efficient_strat_direct_53k`, which uses `m₀` only through this property). -/
theorem ml_efficient_strat_gen_53w (P : P1ScoreLocal' (q + 1) N d) {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {D : Set E} {lo hi : Fin (q + 1) → ℝ} (hbox : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2)
    (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal)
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
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m) (T : ℕ → (Fin d → ℤ) → E)
    (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j)
    (m₀ : ℕ) (hm₀ : ∀ m, 1 ≤ (stratCells_53i D (h (m + m₀))).ncard) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hbox))).extend R hR
    let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
    let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
    let hx : ∀ m, Function.Injective (x m) := fun m =>
      stratInj_53i hDb (fun m => hhpos (m + m₀)) (fun m => hT (m + m₀)) m
    let M := P1ScoreFamily.model Pe K x hx (Icc lo hi) D (P1ScoreFamily.fieldO Pe K x hx D)
      (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
    let cD := 2 * ((volume (closure D)).toReal / (2 * d * (2 * π) ^ d))
    (∀ a b : Fin (q + 1), Tendsto (fun m => gdlanDelta cD (Part1Lower.gramDir σ) (K m) (finSuccEquiv q a) *
          Pe.Iθ K x hx m a b * gdlanDelta cD (Part1Lower.gramDir σ) (K m) (finSuccEquiv q b)) atTop
        (𝓝 (gdlanGamma (Part1Lower.gramDir σ) (finSuccEquiv q a) (finSuccEquiv q b)))) ∧
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  have := MLEJets.PolarR53e.nontrivial_freq_53e hd
  obtain ⟨hn, -⟩ := tendsto_n_strat_53i hd hDb hfr hvol hh
  intro Pe K x hx M cD
  have hh' : Tendsto (fun m => h (m + m₀)) atTop (𝓝[>] 0) := hh.comp (tendsto_add_atTop_nat m₀)
  have hhpos' : ∀ m, 0 < h (m + m₀) := fun m => hhpos _
  have hT' : ∀ m j, cube (h (m + m₀)) j ⊆ D → T (m + m₀) j ∈ cube (h (m + m₀)) j := fun m => hT _
  have hKt : Tendsto K atTop atTop := hn.comp (tendsto_add_atTop_nat m₀)
  have hK1 : ∀ m, 1 ≤ K m := hm₀
  have hxD : ∀ m k, x m k ∈ D := fun m k =>
    stratDesign_mem_53i (stratCells_finite_53i hDb (hhpos _)) (hT _) k
  have hΘc : IsCompact (Icc lo hi) := isCompact_Icc
  have hΘcv : Convex ℝ (Icc lo hi) := convex_Icc lo hi
  have hΘ : Icc lo hi ∈ 𝓝 P.θ0 := box_nhds hbox
  have hΘproj : ∀ ϑ ∈ Icc lo hi, P.θ0 + P1ScoreFamily.bdir P.θ0 ϑ ∈ Icc lo hi :=
    fun ϑ hϑ => box_proj (box_mem hbox) hϑ
  have hslow := hslow_of_gradLog hCω hℓd hℓb
  have hscale : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω =
      (ϑ 0 - P.θ0 0) + P.ℓ (P.θ0 + P1ScoreFamily.bdir P.θ0 ϑ) P.η0 ω := fun ϑ hϑ ω =>
    hscale_of_factor (ℓ := fun ϑ => P.ℓ ϑ P.η0 ω) (fun t => G t ω) (fun ϑ hϑ => hfac ϑ hϑ ω) hΘproj ϑ hϑ
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hsc : ∀ a ω, Pe.sc a ω = P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := P1ScoreLocal'.ret_sc_q P Dr hR
  have hscf : ∀ a, Pe.sc a = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := fun a => funext (hsc a)
  have hℓ : ∀ ω, Pe.ℓ Pe.θ0 Pe.η0 ω = P.ℓ P.θ0 P.η0 ω := P1ScoreLocal'.ret_ℓ_truth_q P Dr hR
  have hγ0' : Pe.γ 0 = 0 := hγ0
  have hγ' : ∀ j : Fin q, Pe.γ j.succ = (d : ℝ) / 2 := hγ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hcD : 0 < cD := by positivity
  -- `ΔIΔ → Γ` along the stratified designs
  have hconv0 := info_strat_53i Pe hd hDb hfr hvol (fun ω => (hsc 0 ω).trans (hu ω)) hγ0' hγ'
    (fun j => by rw [hscf]; exact hdiff j) (Cg := Cg) (fun j ω => by rw [hscf]; exact hgrad j ω) hσm hσb
    (fun η hη => by simpa only [hsc] using hlim η hη) hA
    (fun R' hR' ε hε => by simpa only [hℓ] using hslow R' hR' ε hε) hh' hhpos' (fun m => T (m + m₀)) hT'
  have hconv : ∀ a b : Fin (q + 1), Tendsto (fun m => gdlanDelta cD (Part1Lower.gramDir σ) (K m)
      (finSuccEquiv q a) * Pe.Iθ K x hx m a b * gdlanDelta cD (Part1Lower.gramDir σ) (K m) (finSuccEquiv q b))
      atTop (𝓝 (gdlanGamma (Part1Lower.gramDir σ) (finSuccEquiv q a) (finSuccEquiv q b))) := by
    intro a b
    refine (hconv0 a b).congr fun m => ?_
    rw [Iθ_eq_designInfo_53i]
  have hinfo : InfoAss M :=
    P1ScoreFamily.GenR53k.infoAss_gdlanDelta_gen_53k Pe hd K x hx hKt hγ0' hγ' hcD hA
      (Part1Lower.gramDir_symm σ) hconv _ D _ _ _ _
  -- `ass:ident`
  have hs2 : 2 * (Pe.s / 2) = Pe.s := by ring
  have hDen : Part1Lower.BoundaryDensityAss d (fun ω => Real.exp (Pe.ℓ Pe.θ0 Pe.η0 ω)) (Pe.s / 2) :=
    ⟨by rw [hs2]; exact Pe.s_gt,
      ⟨Pe.c0, Pe.C0, Pe.c0_pos, fun ω => ⟨by rw [hs2]; exact Pe.lo ω, by rw [hs2]; exact Pe.hi ω⟩⟩,
      fun R' hR' ε hε => by simpa only [hℓ] using hslow R' hR' ε hε⟩
  obtain ⟨clo, hclo, Cup, hquad⟩ := quad_two_sided_along_53k Pe Fin.succ hd hDb hfr hvol hDen
    (fun j => by rw [hscf]; exact hdiff j) (Cg := Cg) (fun j ω => by rw [hscf]; exact hgrad j ω) hσm hσb
    (fun η hη => by simpa only [hsc] using hlim η hη) hA hKt hx hxD
    (assDesignAlong_strat_53i hd hDb hfr hvol hh' (fun m => T (m + m₀)) hT')
  have hquad' : ∀ᶠ m in atTop, ∀ w : Fin q → ℝ,
      clo * (∑ i, w i ^ 2) * Real.log (K m) ≤
        w ⬝ᵥ ((Pe.Iθ K x hx m).submatrix Fin.succ Fin.succ *ᵥ w) ∧
      w ⬝ᵥ ((Pe.Iθ K x hx m).submatrix Fin.succ Fin.succ *ᵥ w) ≤ Cup * (∑ i, w i ^ 2) * Real.log (K m) := by
    filter_upwards [hquad] with m hm w
    rw [Iθ_eq_designInfo_53i]; exact hm w
  have hΘW : ∀ ϑ ∈ Icc lo hi, ϑ ∈ Dr.W := fun ϑ hϑ => by
    obtain ⟨ε, hε, hW⟩ := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
    exact hW ϑ hϑ ϑ (by simpa using hε)
  have hη0R : P.η0 ∈ P.toLocal.HR R := ⟨P.η0_mem, mem_ball_self hR⟩
  obtain ⟨Tb, hT0, hTb⟩ := P1ScoreLocal'.coord_bound_of_compact_q hΘc P.θ0
  have hscaleE : ∀ ϑ ∈ Icc lo hi, ∀ ω, Pe.ℓ ϑ Pe.η0 ω =
      (ϑ 0 - Pe.θ0 0) + Pe.ℓ (Pe.θ0 + P1ScoreFamily.bdir Pe.θ0 ϑ) Pe.η0 ω := by
    intro ϑ hϑ ω
    show Dr.ℓe R ϑ P.η0 ω = (ϑ 0 - P.θ0 0) + Dr.ℓe R (P.θ0 + P1ScoreFamily.bdir P.θ0 ϑ) P.η0 ω
    rw [Dr.ℓe_eq R hR (hΘW ϑ hϑ) hη0R, Dr.ℓe_eq R hR (hΘW _ (hΘproj ϑ hϑ)) hη0R]
    exact hscale ϑ hϑ ω
  have hid : IdentAss M H :=
    Pe.identAss_multi hd K x hx hDb hxD hK1 (tendsto_natCast_atTop_atTop.comp hKt)
      (fun ω => (hsc 0 ω).trans (hu ω)) hγ' hclo hquad' hT0 (fun ϑ hϑ => hΘW _ (hΘproj ϑ hϑ)) hscaleE hTb D
      _ _ _ (fun h hh => ⟨hH hh, hHR hh⟩) hHc hHv hη₀ hint
  have hγd : ∀ a : Fin (q + 1), 2 * P.γ a ≤ d := fun a => by
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [hγ0, mul_zero]; exact Nat.cast_nonneg d
    · rw [hγ j]; linarith
  have hml := genmle_paper_F5 P hR (K := K) (x := x) hx (Dset := D) hΘc hΘcv hΘU hΘ hC2 hDb hxD hK1 hKt hγd
    hinfo hid hH hHR hηs
  exact ⟨hconv, hinfo, hid, hml.1⟩


set_option maxHeartbeats 8000000 in
/-- **`cor:quad`(a), design (II), maximum likelihood with the canonical shift** (review 53t, minor point 5): from
`m₀ = stratM0_53t D h` on every design has a cell, and on the model built on the stratified designs `m ↦ T_{m+m₀}`:
`ΔIΔ → Γ`, `ass:info`, `ass:ident` and both clauses of `thm:main1`(b), every realisation `T`. -/
theorem ml_efficient_strat_canonical_53w (P : P1ScoreLocal' (q + 1) N d) {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {D : Set E} {lo hi : Fin (q + 1) → ℝ} (hbox : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2)
    (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal)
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
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m) :
    (∀ m, 1 ≤ (stratCells_53i D (h (m + stratM0_53t D h))).ncard) ∧
    ∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
    let m₀ := stratM0_53t D h
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hbox))).extend R hR
    let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
    let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
    let hx : ∀ m, Function.Injective (x m) := fun m =>
      stratInj_53i hDb (fun m => hhpos (m + m₀)) (fun m => hT (m + m₀)) m
    let M := P1ScoreFamily.model Pe K x hx (Icc lo hi) D (P1ScoreFamily.fieldO Pe K x hx D)
      (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
    let cD := 2 * ((volume (closure D)).toReal / (2 * d * (2 * π) ^ d))
    (∀ a b : Fin (q + 1), Tendsto (fun m => gdlanDelta cD (Part1Lower.gramDir σ) (K m) (finSuccEquiv q a) *
          Pe.Iθ K x hx m a b * gdlanDelta cD (Part1Lower.gramDir σ) (K m) (finSuccEquiv q b)) atTop
        (𝓝 (gdlanGamma (Part1Lower.gramDir σ) (finSuccEquiv q a) (finSuccEquiv q b)))) ∧
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  have hspec := stratM0_spec_53t hd hDb hfr hvol hh
  exact ⟨hspec, fun T hT => ml_efficient_strat_gen_53w P hR hd hbox hΘU hC2 hDb hfr hvol hu hγ0 hγ hdiff hgrad
    hCω hℓd hℓb hσm hσb hlim hA G hfac hH hHR hHc hHv hη₀ hint hηs hh hhpos T hT (stratM0_53t D h) hspec⟩

set_option maxHeartbeats 8000000 in
/-- **`cor:quad`(a), design (II), the maximum-likelihood clause of `cor_quad_paper_53q` with the canonical shift**
(review 53t, minor point 5). Under the family hypotheses of `cor_quad_paper_53q` (`ass:L` in `(τ, θ₁)`, the box
`Θ = [lo, hi]`, `C²`, no nuisance coordinates) and the domain and cell-size hypotheses of design (II): from
`m₀ = stratM0_53t D h` on every design has a cell, and for every realisation `T`, on the model built on
`m ↦ T_{m+m₀}` (the same `M` as the (b) bundle `cor_quad_paper_b_53t` builds), `ass:info`, `ass:ident` and both
clauses of `thm:main1`(b). The `∃ m₀` of the last conjunct of `cor_quad_paper_53q` is witnessed by `stratM0_53t D h`,
whatever `T`. -/
theorem cor_quad_paper_a_strat_ml_53w (hd : 0 < d) {D : Set E} (hDb : Bornology.IsBounded D)
    (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m)
    (P : P1ScoreLocal' 2 N d) {R : ℝ} (hR : 0 < R)
    {lo hi : Fin 2 → ℝ} (hΘb : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0P : P.γ 0 = 0)
    (hγP : ∀ j : Fin 1, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin 1, Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin 1) ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {Cω ρ1 : ℝ} (hCω : 0 ≤ Cω) (hℓd : ∀ ω, ρ1 ≤ ‖ω‖ → DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) ω)
    (hℓb : ∀ ω, ρ1 ≤ ‖ω‖ → ‖fderiv ℝ (P.ℓ P.θ0 P.η0) ω‖ ≤ Cω / (1 + ‖ω‖))
    {σ : Fin 1 → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin 1) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (G : (Fin 1 → ℝ) → E → ℝ) (hfac : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω = ϑ 0 + G (Fin.tail ϑ) ω)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hΘb))).extend R hR
    (∀ m, 1 ≤ (stratCells_53i D (h (m + stratM0_53t D h))).ncard) ∧
    ∀ (T : ℕ → (Fin d → ℤ) → E) (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j),
      let m₀ := stratM0_53t D h
      let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
      let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
      let hx : ∀ m, Function.Injective (x m) := fun m =>
        stratInj_53i hDb (fun m => hhpos (m + m₀)) (fun m => hT (m + m₀)) m
      let M := P1ScoreFamily.model Pe K x hx (Icc lo hi) D (P1ScoreFamily.fieldO Pe K x hx D)
        (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
      InfoAss M ∧ IdentAss M H ∧
      (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin 2 → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
        ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
        ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  intro Pe
  obtain ⟨hspec, hall⟩ := ml_efficient_strat_canonical_53w (q := 1) P hR hd hΘb hΘU hC2 hDb hfr hvol hu hγ0P hγP
    hdiff hgrad hCω hℓd hℓb hσm hσb hlim hA G hfac hH hHR hHc hHv hη₀ hint hηs hh hhpos
  refine ⟨hspec, fun T hT => ?_⟩
  obtain ⟨-, hinfo, hid, hml⟩ := hall T hT
  exact ⟨hinfo, hid, hml⟩

end MLEJets.CorQuadMinorR53w

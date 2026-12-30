import MLEJets.Bridge.NoisyRemlS_52b
import MLEJets.Bridge.NoisyEigIE1_52b

/-!
# `cor:reml` with measurement error, `σ_ε²` ranging over an arbitrary set `S` (paper form)

The paper (supp/part2.tex l.168, l.538) maximises over `Θ × H₁ × S`, `S` a compact subset of `(0,∞)` with `σ₀²` in
its interior. The 51t/51u paper-level theorems used the fixed set `σ₀²[e^{-1/2}, e^{1/2}]` (`noisyLocSet`). Here:

* `noisyLocSetS Θ S`: the local image `{u : ϑ₀ + Δₙu ∈ Θ, σ₀²exp(Δₙₑuₑ/σ₀²) ∈ S}` of `Θ × S`;
* `balls_noisyLocSetS` (`S ∈ 𝓝σ₀²`), `cubeHull_noisyLocSetS` (`S ⊆ [a,b]`, `a > 0`: the cube hull lies in
  `noisyUκ κ` for some `κ ≥ 0`), `exists_Icc_of_isCompact` (compact `S ⊆ (0,∞)` lies in such an `[a,b]`);
* the six paper-level statements (expansion and limit law; nuisance fixed at `η₀`, at `η* ∈ H`, or maximised jointly
  over `H`) with `noisyLocSetS Θ S`, from the generic `_κ` theorems of `NoisyRemlS_52b`;
* `noisy_reml_S_paper_52b`: the bundle, with `S` compact in `(0,∞)`, `σ₀² ∈ interior S`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module MLEJets.MeanE

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- A compact set of positive reals lies in some `[a,b]` with `a > 0`. -/
lemma exists_Icc_of_isCompact {S : Set ℝ} (hS : IsCompact S) (hpos : S ⊆ Ioi 0) :
    ∃ a b : ℝ, 0 < a ∧ S ⊆ Icc a b := by
  rcases S.eq_empty_or_nonempty with h | hne
  · exact ⟨1, 1, one_pos, by simp [h]⟩
  obtain ⟨a, ha, hmin⟩ := hS.exists_isMinOn hne continuousOn_id
  obtain ⟨b, hb⟩ := hS.isBounded.bddAbove
  exact ⟨a, b, hpos ha, fun y hy => ⟨hmin hy, hb hy⟩⟩

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The local image of the parameter set `Θ × S`** under `ϑ^ε = ϑ^ε₀ + Δₙu`, noise variance
`σ_ε²(u) = σ₀²exp(Δₙₑuₑ/σ₀²)` (the noise variance of `noisyCov`). -/
def noisyLocSetS (Θ : Set (Fin q → ℝ)) (S : Set ℝ) (n : ℕ) : Set (Fin (q + 1) → ℝ) :=
  {u | p3Loc P.θ0 (jetΔ Δ n) (jetRest q u) ∈ Θ ∧
    σ0sq * Real.exp (Δ n (Fin.last q) * u (Fin.last q) / σ0sq) ∈ S}

include hσ in
/-- **Balls lie in the local parameter set** eventually (`Θ ∈ 𝓝ϑ₀`, `S ∈ 𝓝σ₀²`, `Δₙ → 0`). -/
lemma balls_noisyLocSetS (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) {Θ : Set (Fin q → ℝ)}
    (hΘ : Θ ∈ 𝓝 P.θ0) {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) (T : ℝ) :
    ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyLocSetS Δ σ0sq Θ S n := by
  have hc : ContinuousAt (fun t : ℝ => σ0sq * Real.exp (t / σ0sq)) 0 := by fun_prop
  have hS' : (fun t : ℝ => σ0sq * Real.exp (t / σ0sq)) ⁻¹' S ∈ 𝓝 (0 : ℝ) :=
    hc.preimage_mem_nhds (by simpa using hS)
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 hS'
  have hT1 : 0 < |T| + 1 := by positivity
  filter_upwards [P.balls_locSet (Δ := jetΔ Δ) (fun a => hΔ0 _) hΘ T,
    eventually_abs_le_of_tendsto (hΔ0 (Fin.last q)) (show 0 < ε / 2 / (|T| + 1) by positivity)]
    with n h1 h2 u hu
  have hu' : ‖u‖ ≤ T := mem_closedBall_zero_iff.1 hu
  refine ⟨h1 (mem_closedBall_zero_iff.2 ?_), ?_⟩
  · refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hu')).2 fun i => ?_
    rw [jetRest_apply]; exact (norm_le_pi_norm u _).trans hu'
  · have he : |u (Fin.last q)| ≤ |T| := by
      have := (norm_le_pi_norm u (Fin.last q)).trans hu'
      rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self T)
    have hb : |Δ n (Fin.last q) * u (Fin.last q)| ≤ ε / 2 := by
      rw [abs_mul]
      calc |Δ n (Fin.last q)| * |u (Fin.last q)| ≤ ε / 2 / (|T| + 1) * (|T| + 1) :=
            mul_le_mul h2 (by linarith) (abs_nonneg _) (by positivity)
        _ = ε / 2 := by field_simp
    refine hεS ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith

include hσ in
/-- **The cube hull of the local parameter set lies in `noisyUκ κ`** eventually, for some `κ ≥ 0`, when `S` lies in
some `[a,b]`, `a > 0`, and `Θ` is at positive distance from the complement of `U` (`Δₙ → 0`). -/
lemma cubeHull_noisyLocSetS (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) {Θ : Set (Fin q → ℝ)}
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U) {S : Set ℝ}
    (hSb : ∃ a b : ℝ, 0 < a ∧ S ⊆ Icc a b) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ᶠ n in atTop, cubeHull (P.noisyLocSetS Δ σ0sq Θ S n) ⊆ P.noisyUκ Δ κ n := by
  obtain ⟨a, b, ha, hab⟩ := hSb
  set L := max |Real.log (a / σ0sq)| |Real.log (b / σ0sq)|
  have hL : 0 ≤ L := (abs_nonneg _).trans (le_max_left _ _)
  -- the noise coordinate of the parameter set
  have hbd : ∀ t : ℝ, σ0sq * Real.exp (t / σ0sq) ∈ S → |t| ≤ σ0sq * L := by
    intro t ht
    obtain ⟨h1, h2⟩ := hab ht
    have e : Real.log (σ0sq * Real.exp (t / σ0sq) / σ0sq) = t / σ0sq := by
      rw [mul_div_cancel_left₀ _ hσ.ne', Real.log_exp]
    have hpos : 0 < σ0sq * Real.exp (t / σ0sq) / σ0sq := by positivity
    have l1 : Real.log (a / σ0sq) ≤ t / σ0sq := by
      rw [← e]; exact Real.log_le_log (div_pos ha hσ) (div_le_div_of_nonneg_right h1 hσ.le)
    have l2 : t / σ0sq ≤ Real.log (b / σ0sq) := by
      rw [← e]; exact Real.log_le_log hpos (div_le_div_of_nonneg_right h2 hσ.le)
    have l3 : |t / σ0sq| ≤ L := by
      rw [abs_le]; constructor
      · have := neg_abs_le (Real.log (a / σ0sq)); have := le_max_left |Real.log (a / σ0sq)| |Real.log (b / σ0sq)|
        linarith
      · have := le_abs_self (Real.log (b / σ0sq)); have := le_max_right |Real.log (a / σ0sq)| |Real.log (b / σ0sq)|
        linarith
    rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ] at l3
    linarith
  refine ⟨σ0sq * L + 1, by positivity, ?_⟩
  filter_upwards [P.cubeHull_locSet (Δ := jetΔ Δ) (fun a => hΔ0 _) hΘU,
    eventually_abs_le_of_tendsto (hΔ0 (Fin.last q)) one_pos] with n h1 h2 u hu
  obtain ⟨k, hk, y, hy, hky⟩ := hu
  refine ⟨h1 ⟨fun i => k (Fin.castSucc i), fun i => hk _, jetRest q y, hy.1, fun i => hky _⟩, ?_⟩
  have hd : |u (Fin.last q) - y (Fin.last q)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [(hk (Fin.last q)).1, (hk (Fin.last q)).2,
      (hky (Fin.last q)).1, (hky (Fin.last q)).2]
  have hy2 := hbd _ hy.2
  have e : Δ n (Fin.last q) * u (Fin.last q) =
      Δ n (Fin.last q) * y (Fin.last q) + Δ n (Fin.last q) * (u (Fin.last q) - y (Fin.last q)) := by ring
  rw [e]
  calc |Δ n (Fin.last q) * y (Fin.last q) + Δ n (Fin.last q) * (u (Fin.last q) - y (Fin.last q))|
      ≤ |Δ n (Fin.last q) * y (Fin.last q)| + |Δ n (Fin.last q)| * |u (Fin.last q) - y (Fin.last q)| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ σ0sq * L + 1 * 1 := add_le_add hy2 (mul_le_mul h2 hd (abs_nonneg _) zero_le_one)
    _ = σ0sq * L + 1 := by ring

section PaperS

include hσ in
/-- **`cor:reml` with measurement error, nuisance fixed at the truth, `σ_ε² ∈ S`** (`Sσ` any set of noise variances inside some `[a,b]`, `a > 0`, with `σ₀²` in its
interior, e.g. a compact subset of `(0,∞)` with `σ₀²` in its interior, supp/part2.tex l.168, l.538): as `noisy_reml_fixed_paper_IE`, with the parameter set
`noisyLocSetS Θ Sσ` (the local image of `Θ × Sσ`) in place of `noisyLocSet Θ` (`σ_ε² ∈ σ₀²[e^{-1/2},e^{1/2}]`), and
without the 51m condition `hjetη` (`JetInfoLower` at every `η ∈ H'`): only `JetInfoLower` at the truth is assumed
(`noisy_eigBdd_eta_IE1_52b`). -/
theorem noisy_reml_fixed_S_paper_52b (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSb : ∃ a b : ℝ, 0 < a ∧ Sσ ⊆ Icc a b) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) {P.η0} S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD P.η0_mem hjet
  obtain ⟨κ, hκ, hhull⟩ := P.cubeHull_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU hSb
  exact P.noisy_reml_fixed_κ K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ κ hκ hU hd hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE
    (P.balls_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ hS0) hhull
    hkl hEig X hX Ac hspan hk

include hσ in
/-- **`cor:reml` with measurement error, limit law, nuisance fixed at the truth, `σ_ε² ∈ S`** (`Sσ` any set of noise variances inside some `[a,b]`, `a > 0`, with `σ₀²` in its
interior, e.g. a compact subset of `(0,∞)` with `σ₀²` in its interior, supp/part2.tex l.168, l.538): as `noisy_reml_law_fixed_paper_IE`, with the parameter set
`noisyLocSetS Θ Sσ` (the local image of `Θ × Sσ`) in place of `noisyLocSet Θ` (`σ_ε² ∈ σ₀²[e^{-1/2},e^{1/2}]`), and
without the 51m condition `hjetη` (`JetInfoLower` at every `η ∈ H'`): only `JetInfoLower` at the truth is assumed
(`noisy_eigBdd_eta_IE1_52b`). -/
theorem noisy_reml_law_fixed_S_paper_52b (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSb : ∃ a b : ℝ, 0 < a ∧ Sσ ⊆ Icc a b) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
          (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) {P.η0} S →
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  intro Dm ξ G hG S hS hSm
  have hexp := P.noisy_reml_fixed_S_paper_52b K x σ0sq hσ hU hd hγd hK hjet hD hxD
    hΘ hΘU hSb hS0 hkl X hX Ac hspan hk ξ G hG S hS
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD P.η0_mem hjet
  exact MeanData.law_of_expand_51t Dm (fun T hT => P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq)
    (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn)
    hΔ0 hnJ hnE P.η0_mem hT) hEig ξ hexp hSm

include hσ in
/-- **`cor:reml` with measurement error, nuisance fixed at `η* ∈ H`, `σ_ε² ∈ S`** (`Sσ` any set of noise variances inside some `[a,b]`, `a > 0`, with `σ₀²` in its
interior, e.g. a compact subset of `(0,∞)` with `σ₀²` in its interior, supp/part2.tex l.168, l.538): as `noisy_reml_fixed_star_paper_51u`, with the parameter set
`noisyLocSetS Θ Sσ` (the local image of `Θ × Sσ`) in place of `noisyLocSet Θ` (`σ_ε² ∈ σ₀²[e^{-1/2},e^{1/2}]`), and
without the 51m condition `hjetη` (`JetInfoLower` at every `η ∈ H'`): only `JetInfoLower` at the truth is assumed
(`noisy_eigBdd_eta_IE1_52b`). -/
theorem noisy_reml_star_S_paper_52b {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSb : ∃ a b : ℝ, 0 < a ∧ Sσ ⊆ Icc a b) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) {ηs} S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD P.η0_mem hjet
  obtain ⟨κ, hκ, hhull⟩ := P.cubeHull_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU hSb
  exact P.noisy_reml_star_κ K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ κ hκ hJ hHc hHv hη₀ hH hηs hU hd hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE
    (P.balls_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ hS0) hhull
    hkl hEig X hX Ac hspan hk

include hσ in
/-- **`cor:reml` with measurement error, limit law, nuisance fixed at `η* ∈ H`, `σ_ε² ∈ S`** (`Sσ` any set of noise variances inside some `[a,b]`, `a > 0`, with `σ₀²` in its
interior, e.g. a compact subset of `(0,∞)` with `σ₀²` in its interior, supp/part2.tex l.168, l.538): as `noisy_reml_law_star_paper_51u`, with the parameter set
`noisyLocSetS Θ Sσ` (the local image of `Θ × Sσ`) in place of `noisyLocSet Θ` (`σ_ε² ∈ σ₀²[e^{-1/2},e^{1/2}]`), and
without the 51m condition `hjetη` (`JetInfoLower` at every `η ∈ H'`): only `JetInfoLower` at the truth is assumed
(`noisy_eigBdd_eta_IE1_52b`). -/
theorem noisy_reml_law_star_S_paper_52b {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSb : ∃ a b : ℝ, 0 < a ∧ Sσ ⊆ Icc a b) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
          (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) {ηs} S →
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  intro Dm ξ G hG S hS hSm
  have hexp := noisy_reml_star_S_paper_52b P K x σ0sq hσ hJ hHc hHv hη₀ hH hηs hU hd hγd hK hjet hD hxD
    hΘ hΘU hSb hS0 hkl X hX Ac hspan hk ξ G hG S hS
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD P.η0_mem hjet
  exact MeanData.law_of_expand_51t Dm (fun T hT => P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq)
    (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn)
    hΔ0 hnJ hnE P.η0_mem hT) hEig ξ hexp hSm

include hσ in
/-- **`cor:reml` with measurement error, nuisance maximised jointly over `H` (`ass:identeps` at `η₀`), `σ_ε² ∈ S`** (`Sσ` any set of noise variances inside some `[a,b]`, `a > 0`, with `σ₀²` in its
interior, e.g. a compact subset of `(0,∞)` with `σ₀²` in its interior, supp/part2.tex l.168, l.538): as `noisy_reml_joint_eta0_paper_51u`, with the parameter set
`noisyLocSetS Θ Sσ` (the local image of `Θ × Sσ`) in place of `noisyLocSet Θ` (`σ_ε² ∈ σ₀²[e^{-1/2},e^{1/2}]`), and
without the 51m condition `hjetη` (`JetInfoLower` at every `η ∈ H'`): only `JetInfoLower` at the truth is assumed
(`noisy_eigBdd_eta_IE1_52b`). -/
theorem noisy_reml_joint_S_paper_52b {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSb : ∃ a b : ℝ, 0 < a ∧ Sσ ⊆ Icc a b) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) H S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD P.η0_mem hjet
  obtain ⟨κ, hκ, hhull⟩ := P.cubeHull_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU hSb
  exact P.noisy_reml_joint_eta0_κ K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ κ hκ hJ hHc hHv hη₀ hH hU hd hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE
    (P.balls_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ hS0) hhull
    hkl hEig X hX Ac hspan hk

include hσ in
/-- **`cor:reml` with measurement error, limit law, nuisance maximised jointly over `H`, `σ_ε² ∈ S`** (`Sσ` any set of noise variances inside some `[a,b]`, `a > 0`, with `σ₀²` in its
interior, e.g. a compact subset of `(0,∞)` with `σ₀²` in its interior, supp/part2.tex l.168, l.538): as `noisy_reml_law_joint_eta0_paper_51u`, with the parameter set
`noisyLocSetS Θ Sσ` (the local image of `Θ × Sσ`) in place of `noisyLocSet Θ` (`σ_ε² ∈ σ₀²[e^{-1/2},e^{1/2}]`), and
without the 51m condition `hjetη` (`JetInfoLower` at every `η ∈ H'`): only `JetInfoLower` at the truth is assumed
(`noisy_eigBdd_eta_IE1_52b`). -/
theorem noisy_reml_law_joint_S_paper_52b {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSb : ∃ a b : ℝ, 0 < a ∧ Sσ ⊆ Icc a b) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
          (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) H S →
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  intro Dm ξ G hG S hS hSm
  have hexp := noisy_reml_joint_S_paper_52b P K x σ0sq hσ hJ hHc hHv hη₀ hH hU hd hγd hK hjet hD hxD
    hΘ hΘU hSb hS0 hkl X hX Ac hspan hk ξ G hG S hS
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD P.η0_mem hjet
  exact MeanData.law_of_expand_51t Dm (fun T hT => P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq)
    (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn)
    hΔ0 hnJ hnE P.η0_mem hT) hEig ξ hexp hSm

include hσ in
/-- **`cor:reml` with measurement error, nuisance fixed at the truth, `σ_ε² ∈ S`, paper form**: `noisy_reml_fixed_S_paper_52b` with `Sσ` a compact subset of `(0,∞)` with `σ₀²` in its interior
(supp/part2.tex l.168, l.538). -/
theorem noisy_reml_fixed_Sc_paper_52b (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) {P.η0} S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have hSb := exists_Icc_of_isCompact hSc hSpos
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD P.η0_mem hjet
  obtain ⟨κ, hκ, hhull⟩ := P.cubeHull_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU hSb
  exact P.noisy_reml_fixed_κ K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ κ hκ hU hd hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE
    (P.balls_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ hS0) hhull
    hkl hEig X hX Ac hspan hk

include hσ in
/-- **`cor:reml` with measurement error, limit law, nuisance fixed at the truth, `σ_ε² ∈ S`, paper form**: `noisy_reml_law_fixed_S_paper_52b` with `Sσ` a compact subset of `(0,∞)` with `σ₀²` in its interior
(supp/part2.tex l.168, l.538). -/
theorem noisy_reml_law_fixed_Sc_paper_52b (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
          (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) {P.η0} S →
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  have hSb := exists_Icc_of_isCompact hSc hSpos
  intro Dm ξ G hG S hS hSm
  have hexp := P.noisy_reml_fixed_S_paper_52b K x σ0sq hσ hU hd hγd hK hjet hD hxD
    hΘ hΘU hSb hS0 hkl X hX Ac hspan hk ξ G hG S hS
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD P.η0_mem hjet
  exact MeanData.law_of_expand_51t Dm (fun T hT => P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq)
    (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn)
    hΔ0 hnJ hnE P.η0_mem hT) hEig ξ hexp hSm

include hσ in
/-- **`cor:reml` with measurement error, nuisance fixed at `η* ∈ H`, `σ_ε² ∈ S`, paper form**: `noisy_reml_star_S_paper_52b` with `Sσ` a compact subset of `(0,∞)` with `σ₀²` in its interior
(supp/part2.tex l.168, l.538). -/
theorem noisy_reml_star_Sc_paper_52b {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) {ηs} S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have hSb := exists_Icc_of_isCompact hSc hSpos
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD P.η0_mem hjet
  obtain ⟨κ, hκ, hhull⟩ := P.cubeHull_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU hSb
  exact P.noisy_reml_star_κ K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ κ hκ hJ hHc hHv hη₀ hH hηs hU hd hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE
    (P.balls_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ hS0) hhull
    hkl hEig X hX Ac hspan hk

include hσ in
/-- **`cor:reml` with measurement error, limit law, nuisance fixed at `η* ∈ H`, `σ_ε² ∈ S`, paper form**: `noisy_reml_law_star_S_paper_52b` with `Sσ` a compact subset of `(0,∞)` with `σ₀²` in its interior
(supp/part2.tex l.168, l.538). -/
theorem noisy_reml_law_star_Sc_paper_52b {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
          (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) {ηs} S →
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  have hSb := exists_Icc_of_isCompact hSc hSpos
  intro Dm ξ G hG S hS hSm
  have hexp := noisy_reml_star_S_paper_52b P K x σ0sq hσ hJ hHc hHv hη₀ hH hηs hU hd hγd hK hjet hD hxD
    hΘ hΘU hSb hS0 hkl X hX Ac hspan hk ξ G hG S hS
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD P.η0_mem hjet
  exact MeanData.law_of_expand_51t Dm (fun T hT => P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq)
    (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn)
    hΔ0 hnJ hnE P.η0_mem hT) hEig ξ hexp hSm

include hσ in
/-- **`cor:reml` with measurement error, nuisance maximised jointly over `H` (`ass:identeps` at `η₀`), `σ_ε² ∈ S`, paper form**: `noisy_reml_joint_S_paper_52b` with `Sσ` a compact subset of `(0,∞)` with `σ₀²` in its interior
(supp/part2.tex l.168, l.538). -/
theorem noisy_reml_joint_Sc_paper_52b {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) H S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have hSb := exists_Icc_of_isCompact hSc hSpos
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD P.η0_mem hjet
  obtain ⟨κ, hκ, hhull⟩ := P.cubeHull_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU hSb
  exact P.noisy_reml_joint_eta0_κ K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ κ hκ hJ hHc hHv hη₀ hH hU hd hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE
    (P.balls_noisyLocSetS (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ hS0) hhull
    hkl hEig X hX Ac hspan hk

include hσ in
/-- **`cor:reml` with measurement error, limit law, nuisance maximised jointly over `H`, `σ_ε² ∈ S`, paper form**: `noisy_reml_law_joint_S_paper_52b` with `Sσ` a compact subset of `(0,∞)` with `σ₀²` in its interior
(supp/part2.tex l.168, l.538). -/
theorem noisy_reml_law_joint_Sc_paper_52b {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
          (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) H S →
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  have hSb := exists_Icc_of_isCompact hSc hSpos
  intro Dm ξ G hG S hS hSm
  have hexp := noisy_reml_joint_S_paper_52b P K x σ0sq hσ hJ hHc hHv hη₀ hH hU hd hγd hK hjet hD hxD
    hΘ hΘU hSb hS0 hkl X hX Ac hspan hk ξ G hG S hS
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD P.η0_mem hjet
  exact MeanData.law_of_expand_51t Dm (fun T hT => P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq)
    (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn)
    hΔ0 hnJ hnE P.η0_mem hT) hEig ξ hexp hSm

end PaperS

end P1ScoreFamily

end

end MLEJets.Bridge

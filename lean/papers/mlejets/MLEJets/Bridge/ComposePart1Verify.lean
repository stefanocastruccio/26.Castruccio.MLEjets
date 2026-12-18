import MLEJets.Skeleton.Part1

/-!
# Part 1: `pa-lem:verify` (`VerifyLemma`) derived from a link and explicit named inputs

The named hypothesis `VerifyLemma M` of `MLEJets.Skeleton.Part1` states (F1)–(F5), (E), (N), (B) on `𝒰ₙ × H_∘` (and,
under `ass:ident`, on `𝒰ₙ' × H` with (P)) for the opaque atoms of the skeleton's representation `M.R`. As for Part 3
(`hypGlobalVerif_of_link`, `MLEJets.Bridge.ComposePart3Global`), a link identifies the atoms with the continuous
representation of `pa-lem:verify` (`μ = μ_T`, symbol `r_{u,η} = f_{u,η}/f_0 - 1`, `M_a = C_*Δ_{aa}m_a`):

* `P1VerifyLink`: `μ_T = D_n dω` (`D_n = k_{T_n}f₀`), `M_a = C_*Δ_{aa}m_a`; the spectrum of `I + E` lies in the range of
  `1 + r` (`F1pt` from the range); `σ(∂_{u_a}R) ≤ sup|∂_{u_a}r|` (`lem:gdhs`(a), `gdhs_op`); (F3) for `μ = μ_T`
  (`gd-lem:bessel`); (E) at a point is the pointwise bound of the symbol derivatives by the envelopes.

Named inputs (`P1VerifyInputs`, class 2; each the conclusion of a step of the proof of `pa-lem:verify`):
* (V1) `D_n ≤ C₀` (`gd-lem:christ`, `lem:gdhs`(b)), `D_n` measurable, `|B_A| ≤ C_vA^d` (Mathlib volume of a ball);
* (V2), bounded case: `1 + r ∈ [c,C]`, `|∂_{u_a}r| ≤ C_bΔ_{aa}m_a`, `|∂_{u_a}∂_{u_b}r| ≤ C_bΔ_{aa}Δ_{bb}m_am_b` on
  `𝒰ₙ × H_∘` (from `pa-eq:scores` integrated along segments);
* (V3) `Δ_{aa}²∫m_a²dμ_T ≤ C` (`lem:gdhs`(d) and (ii)), `0 ≤ m_a ≤ 1` (bounded envelopes, known smoothness);
* (N) and (B) in atom form (`HN1`, `HN2`, `HB`: (N) is (V2) in `η` verbatim in the bounded case; (B) is the same
  derivation at the base point `(ϑ₀,η)`);
* under `ass:ident`, (P) (`U_n^+ ⊆ 𝒰ₙ'`, `H` compact convex).

Proved here (class 1 from these): `hF1_of_link`, `hF2_of_link` (`Δ_{aa} → 0` from `Norming`), `hF4_of_link`
(eigenvalues from `Norming`; `∫M_a²dμ ≤ C_*²C`, `∫M_a⁴dμ ≤ C_*⁴Δ_{aa}²C → 0`, `sup M_a ≤ C_*Δ_{aa} → 0`), `hF5_of_link`
(`∫_{|ω|≤A}|g|dμ_T ≤ C₀C_vA^d sup|g|`, `∫_{|ω|>A}g²dμ_T ≤ C₀∫_{|ω|>A}g²`), `hE_of_link`, and
**`verifyLemma_of_link`**. Restated without `VerifyLemma`: `allHyp_of_link`, `genlan_of_link`, `genmle_b_of_link`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set GaussianLean.Skeleton.LK Matrix
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **Link** between the skeleton's representation atoms and the continuous representation of `pa-lem:verify`. -/
structure P1VerifyLink (M : Model Ω q N d) (D : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (Cs : ℝ)
    (r : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ)
    (dr : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ)
    (d2r : ℕ → Fin q → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  μ_eq : ∀ n, M.R.μ n = volume.withDensity (D n)
  M_eq : ∀ n a ω, M.R.M n a ω = Cs * (M.Δ n a * m a ω)
  F1_of_range : ∀ n u η (c C : ℝ), (∀ ω, c ≤ 1 + r n u η ω ∧ 1 + r n u η ω ≤ C) → M.R.F1pt c C n u η
  sigDR_le : ∀ n a u η (B : ℝ), (∀ ω, |dr n a u η ω| ≤ B) → M.R.sigDR n a u η ≤ B
  bessel : ∀ n, M.R.Bessel n
  Ept_of : ∀ n u η, (∀ a ω, |dr n a u η ω| ≤ M.R.M n a ω) →
    (∀ a b ω, |d2r n a b u η ω| ≤ M.R.M n a ω * M.R.M n b ω) → M.R.Ept n u η

/-- **Named inputs** (V1)–(V3), (N), (B) of `pa-lem:verify` on `𝒰 × H` (see the module docstring). -/
structure P1VerifyInputs (M : Model Ω q N d) (D : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (Cs : ℝ)
    (r : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ)
    (dr : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ)
    (d2r : ℕ → Fin q → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ)
    (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop where
  D_meas : ∀ n, Measurable (D n)
  dens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, D n ω ≤ ENNReal.ofReal C₀
  vol_ball : ∃ Cv : ℝ, ∀ A : ℝ, 1 ≤ A → volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) A) ≤
    ENNReal.ofReal (Cv * A ^ d)
  balls : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n
  range : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ ω, c ≤ 1 + r n u η ω ∧ 1 + r n u η ω ≤ C
  one_le_Cs : 1 ≤ Cs
  symb : ∃ Cb : ℝ, 0 ≤ Cb ∧ Cb ≤ Cs ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
    (∀ a ω, |dr n a u η ω| ≤ Cb * (M.Δ n a * m a ω)) ∧
    ∀ a b ω, |d2r n a b u η ω| ≤ Cb * ((M.Δ n a * m a ω) * (M.Δ n b * m b ω))
  m_bd : ∀ a ω, 0 ≤ m a ω ∧ m a ω ≤ 1
  Δ_nonneg : ∀ n a, 0 ≤ M.Δ n a
  L2 : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ a,
    ∫⁻ ω, ENNReal.ofReal ((M.Δ n a * m a ω) ^ 2) ∂(volume.withDensity (D n)) ≤ ENNReal.ofReal C
  nuis : HN1 M.R 𝒰 H ∧ HN2 M.R 𝒰 H
  base : HB M.R H

variable {M : Model Ω q N d} {D : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞} {m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
  {Cs : ℝ} {r : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ}
  {dr : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ}
  {d2r : ℕ → Fin q → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ}
  {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}

theorem hF1_of_link (L : P1VerifyLink M D m Cs r dr d2r) (I : P1VerifyInputs M D m Cs r dr d2r 𝒰 H) :
    HF1 M.R 𝒰 H := by
  obtain ⟨c, C, hc, h⟩ := I.range
  exact ⟨c, C, hc, h.mono fun n hn u hu η hη => L.F1_of_range n u η c C (hn u hu η hη)⟩

/-- `Δ_{aa} ≤ ε` eventually for all `a` (from `Norming`). -/
lemma Δ_small (hnorm : Norming M) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ a, M.Δ n a ≤ ε := by
  rw [eventually_all]; intro a
  exact ((hnorm.2.1 a).eventually (Iic_mem_nhds hε))

theorem hF2_of_link (L : P1VerifyLink M D m Cs r dr d2r) (I : P1VerifyInputs M D m Cs r dr d2r 𝒰 H)
    (hnorm : Norming M) : HF2 M.R H := by
  intro T ε hε
  obtain ⟨Cb, hCb, -, hs⟩ := I.symb
  have hε' : 0 < ε / (Cb + 1) := div_pos hε (by linarith)
  filter_upwards [hs, I.balls T, Δ_small hnorm hε'] with n hn hball hΔ u hu η hη a
  refine L.sigDR_le n a u η _ fun ω => ((hn u (hball (by simpa using hu)) η hη).1 a ω).trans ?_
  have hm := I.m_bd a ω
  have hΔ0 := I.Δ_nonneg n a
  calc Cb * (M.Δ n a * m a ω) ≤ (Cb + 1) * (ε / (Cb + 1)) := by
        apply mul_le_mul (by linarith) _ (mul_nonneg hΔ0 hm.1) (by linarith)
        calc M.Δ n a * m a ω ≤ M.Δ n a * 1 := mul_le_mul_of_nonneg_left hm.2 hΔ0
          _ ≤ _ := by rw [mul_one]; exact hΔ a
    _ = ε := mul_div_cancel₀ _ (by linarith)

theorem hF4_of_link (L : P1VerifyLink M D m Cs r dr d2r) (I : P1VerifyInputs M D m Cs r dr d2r 𝒰 H)
    (hnorm : Norming M) : HF4 M.R (fun n => M.E.Γ n M.E.η₀) := by
  have hCs : 0 ≤ Cs := zero_le_one.trans I.one_le_Cs
  obtain ⟨C, hC⟩ := I.L2
  have hpt : ∀ n a ω, 0 ≤ M.Δ n a * m a ω ∧ M.Δ n a * m a ω ≤ M.Δ n a := fun n a ω =>
    ⟨mul_nonneg (I.Δ_nonneg n a) (I.m_bd a ω).1,
      by simpa using mul_le_mul_of_nonneg_left (I.m_bd a ω).2 (I.Δ_nonneg n a)⟩
  have hcm : ∀ (n : ℕ) (k : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ), 0 ≤ k →
      ∫⁻ ω, ENNReal.ofReal (k * f ω ^ 2) ∂(volume.withDensity (D n)) =
        ENNReal.ofReal k * ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂(volume.withDensity (D n)) := fun n k f hk => by
    simp_rw [ENNReal.ofReal_mul hk]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  refine ⟨hnorm.1, fun n a ω => by rw [L.M_eq]; exact mul_nonneg hCs (hpt n a ω).1,
    ⟨Cs ^ 2 * C, hC.mono fun n hn a => ?_⟩, fun a => ?_, fun a A ε hε => ?_⟩
  · simp_rw [L.μ_eq, L.M_eq, mul_pow Cs]
    rw [hcm n _ _ (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _)]
    gcongr; exact hn a
  · -- `M⁴ ≤ C_*⁴Δ²(Δm)²`
    have hup : Tendsto (fun n => ENNReal.ofReal (Cs ^ 4 * M.Δ n a ^ 2) * ENNReal.ofReal C) atTop (𝓝 0) := by
      have : Tendsto (fun n => Cs ^ 4 * M.Δ n a ^ 2) atTop (𝓝 0) := by
        simpa using ((hnorm.2.1 a).pow 2).const_mul (Cs ^ 4)
      simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal this) (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun n => bot_le) (hC.mono fun n hn => ?_)
    simp only [L.μ_eq, L.M_eq]
    calc ∫⁻ ω, ENNReal.ofReal ((Cs * (M.Δ n a * m a ω)) ^ 4) ∂(volume.withDensity (D n))
        ≤ ∫⁻ ω, ENNReal.ofReal (Cs ^ 4 * M.Δ n a ^ 2 * (M.Δ n a * m a ω) ^ 2) ∂(volume.withDensity (D n)) := by
          refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
          obtain ⟨h0, h1⟩ := hpt n a ω
          have h2 : (M.Δ n a * m a ω) ^ 2 ≤ M.Δ n a ^ 2 := pow_le_pow_left₀ h0 h1 2
          have h3 : 0 ≤ Cs ^ 4 * (M.Δ n a * m a ω) ^ 2 := by positivity
          calc (Cs * (M.Δ n a * m a ω)) ^ 4 = Cs ^ 4 * (M.Δ n a * m a ω) ^ 2 * (M.Δ n a * m a ω) ^ 2 := by ring
            _ ≤ Cs ^ 4 * (M.Δ n a * m a ω) ^ 2 * M.Δ n a ^ 2 := mul_le_mul_of_nonneg_left h2 h3
            _ = _ := by ring
      _ = ENNReal.ofReal (Cs ^ 4 * M.Δ n a ^ 2) * ∫⁻ ω, ENNReal.ofReal ((M.Δ n a * m a ω) ^ 2)
            ∂(volume.withDensity (D n)) := hcm n _ _ (by positivity)
      _ ≤ _ := by gcongr; exact hn a
  · have hε' : 0 < ε / Cs := div_pos hε (by linarith [I.one_le_Cs])
    filter_upwards [Δ_small hnorm hε'] with n hΔ ω _
    rw [L.M_eq]
    calc Cs * (M.Δ n a * m a ω) ≤ Cs * (ε / Cs) := mul_le_mul_of_nonneg_left ((hpt n a ω).2.trans (hΔ a)) hCs
      _ = ε := mul_div_cancel₀ _ (by linarith [I.one_le_Cs])

theorem hF5_of_link (L : P1VerifyLink M D m Cs r dr d2r) (I : P1VerifyInputs M D m Cs r dr d2r 𝒰 H) :
    HF5 M.R := by
  obtain ⟨C₀, hC₀, hD⟩ := I.dens
  obtain ⟨Cv, hv⟩ := I.vol_ball
  refine ⟨C₀ * max Cv 1, fun n A hA g hg => ⟨fun B hB => ?_, ?_⟩⟩
  · have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp; linarith))
    rw [L.μ_eq, restrict_withDensity measurableSet_closedBall,
      lintegral_withDensity_eq_lintegral_mul _ (I.D_meas n) (by fun_prop)]
    calc ∫⁻ ω in Metric.closedBall 0 A, (D n * fun ω => ENNReal.ofReal |g ω|) ω
        ≤ ∫⁻ _ in Metric.closedBall 0 A, ENNReal.ofReal C₀ * ENNReal.ofReal B := by
          refine setLIntegral_mono measurable_const fun ω hω => ?_
          exact mul_le_mul' (hD n ω) (ENNReal.ofReal_le_ofReal (hB ω (by simpa using hω)))
      _ = ENNReal.ofReal C₀ * ENNReal.ofReal B * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) A) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal B * ENNReal.ofReal (max Cv 1 * A ^ d) := by
          gcongr
          refine (hv A hA).trans (ENNReal.ofReal_le_ofReal ?_)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = _ := by
          rw [← ENNReal.ofReal_mul hC₀, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  · rw [L.μ_eq, restrict_withDensity measurableSet_closedBall.compl,
      lintegral_withDensity_eq_lintegral_mul _ (I.D_meas n) (by fun_prop)]
    calc ∫⁻ ω in (Metric.closedBall 0 A)ᶜ, (D n * fun ω => ENNReal.ofReal (g ω ^ 2)) ω
        ≤ ∫⁻ ω in (Metric.closedBall 0 A)ᶜ, ENNReal.ofReal C₀ * ENNReal.ofReal (g ω ^ 2) :=
          lintegral_mono fun ω => mul_le_mul' (hD n ω) le_rfl
      _ = ENNReal.ofReal C₀ * ∫⁻ ω in (Metric.closedBall 0 A)ᶜ, ENNReal.ofReal (g ω ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          gcongr
          nlinarith [le_max_right Cv 1]

theorem hE_of_link (L : P1VerifyLink M D m Cs r dr d2r) (I : P1VerifyInputs M D m Cs r dr d2r 𝒰 H) :
    HE M.R 𝒰 H := by
  obtain ⟨Cb, hCb, hCbs, hs⟩ := I.symb
  have hCs := I.one_le_Cs
  filter_upwards [hs] with n hn u hu η hη
  obtain ⟨h1, h2⟩ := hn u hu η hη
  have hp : ∀ a ω, 0 ≤ M.Δ n a * m a ω := fun a ω => mul_nonneg (I.Δ_nonneg n a) (I.m_bd a ω).1
  refine L.Ept_of n u η (fun a ω => (h1 a ω).trans ?_) fun a b ω => (h2 a b ω).trans ?_
  · rw [L.M_eq]; exact mul_le_mul_of_nonneg_right hCbs (hp a ω)
  · rw [L.M_eq, L.M_eq]
    have := mul_nonneg (hp a ω) (hp b ω)
    calc Cb * (M.Δ n a * m a ω * (M.Δ n b * m b ω)) ≤ (Cs * Cs) * (M.Δ n a * m a ω * (M.Δ n b * m b ω)) :=
          mul_le_mul_of_nonneg_right (by nlinarith) this
      _ = _ := by ring

/-- **`pa-lem:verify` from the link** (all hypotheses but (P), (N), (B), which are inputs, are proved here). -/
theorem hyps_of_link (L : P1VerifyLink M D m Cs r dr d2r) (I : P1VerifyInputs M D m Cs r dr d2r 𝒰 H)
    (hnorm : Norming M) :
    HF1 M.R 𝒰 H ∧ HF2 M.R H ∧ HF3 M.R ∧ HF4 M.R (fun n => M.E.Γ n M.E.η₀) ∧ HF5 M.R ∧ HE M.R 𝒰 H ∧
      HN1 M.R 𝒰 H ∧ HN2 M.R 𝒰 H ∧ HB M.R H :=
  ⟨hF1_of_link L I, hF2_of_link L I hnorm, Eventually.of_forall L.bessel, hF4_of_link L I hnorm, hF5_of_link L I,
    hE_of_link L I, I.nuis.1, I.nuis.2, I.base⟩

/-- **`VerifyLemma` derived** from the link `P1VerifyLink` and the named inputs: `main` on `𝒰ₙ × H_∘` for every
admissible `H_∘`, `global` under `ass:ident` on `𝒰ₙ' × H` with (P) as an input. -/
theorem verifyLemma_of_link (L : P1VerifyLink M D m Cs r dr d2r)
    (hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1VerifyInputs M D m Cs r dr d2r M.𝒰 Hc)
    (hglob : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀ ∧ P1VerifyInputs M D m Cs r dr d2r M.𝒰θ H) :
    VerifyLemma M where
  main Hc h1 h2 h3 h4 hel hsc hnorm := by
    have I := hmain Hc h1 h2 h3 h4 hel hsc hnorm
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hyps_of_link L I hnorm
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, I.balls⟩
  global H H₁ hid hH' hH₁ hcl hne hel hsc hnorm := by
    obtain ⟨hP, I⟩ := hglob H H₁ hid hH' hH₁ hcl hne hel hsc hnorm
    exact ⟨hP, hyps_of_link L I hnorm⟩

/-! ### Part 1 theorems restated without `VerifyLemma` -/

/-- `allHyp_of_verify` with `VerifyLemma` replaced by the link and the named inputs. -/
theorem allHyp_of_link (L : P1VerifyLink M D m Cs r dr d2r)
    (hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1VerifyInputs M D m Cs r dr d2r M.𝒰 Hc)
    (hglob : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀ ∧ P1VerifyInputs M D m Cs r dr d2r M.𝒰θ H)
    (hKL : KLComparable M) {H H₁ : Set N} (hid : IdentAss M H)
    (hH' : H ⊆ M.H') (hH₁ : H₁ ⊆ H) (hcl : IsClosed H₁) (hne : H₁.Nonempty) (hel : M.Ellip) (hsc : M.ScoreA)
    (hnorm : Norming M) : AllHyp M.E M.R M.Uθ M.𝒰θ H H₁ :=
  allHyp_of_verify M (verifyLemma_of_link L hmain hglob) hKL hid hH' hH₁ hcl hne hel hsc hnorm

/-- **`thm:genlan`** without `VerifyLemma`. -/
theorem genlan_of_link [MeasurableSpace N] (hLK : LikThm M.E M.R M.O) (L : P1VerifyLink M D m Cs r dr d2r)
    (hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1VerifyInputs M D m Cs r dr d2r M.𝒰 Hc)
    (hglob : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀ ∧ P1VerifyInputs M D m Cs r dr d2r M.𝒰θ H)
    (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    {H Hc : Set N} (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H)
    (hFH : M.Ellip → M.ScoreA → M.Equiv H) :
    (LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧
      LamAt M.E M.E.η₀) ∧
    (∀ η ∈ H, (∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧
      MutContig (Pb M.E M.E.η₀) (Pb M.E η)) ∧
    (M.Dense → M.O.indep ∧ M.O.expConv H) :=
  genlan M hLK (verifyLemma_of_link L hmain hglob) hF hΓ hΔ hpsd hJ hel hsc hinfo hHc hη₀ hFH

/-- **`thm:genmle`(b)** without `VerifyLemma`. -/
theorem genmle_b_of_link [MeasurableSpace N] (hLK : LikThm M.E M.R M.O) (L : P1VerifyLink M D m Cs r dr d2r)
    (hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1VerifyInputs M D m Cs r dr d2r M.𝒰 Hc)
    (hglob : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀ ∧ P1VerifyInputs M D m Cs r dr d2r M.𝒰θ H)
    (hKL : KLComparable M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    {H : Set N} (hid : IdentAss M H) (hH' : H ⊆ M.H') (hFH : M.Ellip → M.ScoreA → M.Equiv H)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, Ω n → (Fin q → ℝ) × N, MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → ∀ S : ∀ n, Ω n → (Fin q → ℝ) × N, MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → M.O.etaConv H S) :=
  genmle_b M hLK (verifyLemma_of_link L hmain hglob) hKL hF hΓ hΔ hpsd hJ hel hsc hinfo hid hH' hFH hηs

end MLEJets.Bridge

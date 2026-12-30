import MLEJets.Bridge.NlBetaRemlHCore_55b
import MLEJets.Bridge.RemlNoisyLin_53x
import MLEJets.Bridge.SemiparIvStab_53l

/-!
# `cor:reml` clause F (`prop:qureml` with measurement error) for the general family of `thm:part2`(c),
# nuisance maximised over the compact convex `H` or held at any `η* ∈ H`: paper-level statements

Paper: `supp/remlbvm.tex` `cor:reml` and l.5–9 (setting, linear `σ_ε²`); `supp/part1.tex` `prop:qureml`;
`supp/part2.tex` `prop:nlbeta`(c); `supp/tool_lik.tex` `thm:lk-main`(e).

* `R55b.RemlLinStmt_55b`: the REML/profile statement for the paper's local estimator `Δₙ⁻¹(ϑ̂ − ϑ₀)` with `σ̂_ε²` LINEAR
  (`noisyLinH ûₙ`; `σ₀² + Δₙ,ε(noisyLinH û)ₑ = σ̂_ε²`, `noisyLinH_noise_53p`); `R55b.remlLin_of_remlStmt_55b`: it follows
  from `RemlStmt_53r` (`convP_lin_reml_53x`, `lin_law_53p`).
* **`nlbeta_reml_jointH_paper_55b`** (general jets, `ass:infoeps` as input), **`nlbeta_reml_jointH_TB_paper_55b`**
  (`(τ,β)` jets, `ass:infoeps` derived): REML and profile, every `ξ`, `H₁ = H` or `H₁ = {η*}`, expansion and limit law, in
  the logarithmic and in the paper's linear coordinates.
* **`nlbeta_prof_jointH_paper_55b`**, **`nlbeta_prof_jointH_TB_paper_55b`**: the profile likelihood written out.

The statements have no representation constants (`C_*`, `κ`), no design atoms, no LPR degree: the covariance data are those
of the model, `(P.noisyCov …).covData`, `Lₙ = log N_n`, the norming is the natural one, `S` is any compact subset of `(0,∞)`
with `σ₀²` in its interior, the design is `QuasiUnifK2` (bounded, fill distance `O(Kₙ^{-1/d})` on a set with nonempty
interior).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R55b

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK MLEJets.MeanE MLEJets.Bridge.R53r
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix

/-- **The REML/profile statement in the paper's local coordinates** (`σ_ε²` linear, `supp/remlbvm.tex` l.7–8): for every
`ξ`, `G ∈ {REML, profile}` and every maximiser `Sₙ = (ûₙ, η̂ₙ)` over `Uc × H₁`, the paper's local estimator
`Δₙ⁻¹(ϑ̂ − ϑ₀) = noisyLinH ûₙ` equals `Γₙ⁻¹Zₙ(η₀)(y − Xξ) + o_P(1)` under `P_ξ`, and (measurable `ϑ`-component) converges to
`N(0,Γ⁻¹)` along every subsequence with `Γ_{φ(k)} → Γ`. -/
def RemlLinStmt_55b {m : ℕ → ℕ} {q r r₀ : ℕ} (Dm : MeanData m (q + 1) (P2Vec r) r₀) (Δ : ℕ → Fin (q + 1) → ℝ)
    (σ0sq : ℝ) (Uc : ℕ → Set (Fin (q + 1) → ℝ)) (H₁ : Set (P2Vec r)) : Prop :=
  ∀ ξ : Fin r₀ → ℝ,
    ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
      Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (m n)) → ℝ)),
    ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin (q + 1) → ℝ) × P2Vec r,
      MaxSel G (fun n => Dm.meanExt.Pξ n ξ) Uc H₁ S →
      ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖P1ScoreFamily.noisyLinH Δ σ0sq n (S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) ∧
      ((∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 (P1ScoreFamily.noisyLinH Δ σ0sq (φ k) (S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (multivariateGaussian 0 Γ⁻¹))

/-- **From the logarithmic to the paper's linear noise coordinate.** -/
theorem remlLin_of_remlStmt_55b {m : ℕ → ℕ} {q r r₀ : ℕ} (Dm : MeanData m (q + 1) (P2Vec r) r₀)
    (Δ : ℕ → Fin (q + 1) → ℝ) {σ0sq : ℝ} (hσ : 0 < σ0sq) (hΔ : ∀ n, 0 < Δ n (Fin.last q))
    (hΔ0 : Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0))
    (hEig : EigBdd fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀)
    {Uc : ℕ → Set (Fin (q + 1) → ℝ)} {H₁ : Set (P2Vec r)} (h : RemlStmt_53r Dm Uc H₁) :
    RemlLinStmt_55b Dm Δ σ0sq Uc H₁ := by
  intro ξ G hG S hS
  obtain ⟨hexp, hlaw⟩ := h ξ G hG S hS
  obtain ⟨hSb, hlin⟩ := convP_lin_reml_53x Dm Δ hσ hΔ hΔ0 hEig ξ hexp
  refine ⟨hlin, fun hSm φ Γ hφ hΓ => ?_⟩
  exact lin_law_53p (P := fun n => Dm.Pξ n ξ) Δ σ0sq (S := fun n ω => (S n ω).1) hSm
    (convP_noisyLinH_53p Δ hσ hΔ hΔ0 hSb) φ hφ Γ (hlaw hSm φ Γ hφ hΓ)

/-- An LPR degree `m` of `prop:nlorders` always exists when `d < 2β₀`. -/
lemma exists_lprDeg_55b {d : ℕ} {β0 : ℝ} (hd : 1 ≤ d) (hβ : (d : ℝ) < 2 * β0) :
    ∃ m : ℕ, d ≤ m ∧ 2 * β0 < 2 * (m : ℝ) + 2 ∧ GaussianLean.Taper.closeExp d m < 1 - d / (2 * β0) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < 2 * β0 := hd0.trans hβ
  have hg : 0 < 1 - d / (2 * β0) := by rw [sub_pos, div_lt_one hβ0]; exact hβ
  obtain ⟨m, hm⟩ := exists_nat_gt (max (d : ℝ) (max β0 (2 * d / (1 - d / (2 * β0)))))
  have h1 : (d : ℝ) < m := (le_max_left _ _).trans_lt hm
  have h2 : β0 < m := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hm
  have h3 : 2 * d / (1 - d / (2 * β0)) < m := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hm
  refine ⟨m, by exact_mod_cast h1.le, by linarith, ?_⟩
  rw [div_lt_iff₀ hg] at h3
  unfold GaussianLean.Taper.closeExp
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- On a compact `S ⊂ (0,∞)`, `|log(s/σ₀²)|` is bounded. -/
lemma exists_logBound_55b {S : Set ℝ} (hSc : IsCompact S) (hSpos : S ⊆ Ioi 0) {σ0sq : ℝ} (hσ : 0 < σ0sq) :
    ∃ κ0 : ℝ, ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0 := by
  have hc : ContinuousOn (fun s : ℝ => Real.log (s / σ0sq)) S :=
    (continuousOn_id.div_const _).log fun s hs => (div_pos (hSpos hs) hσ).ne'
  obtain ⟨κ, hκ⟩ := hSc.exists_bound_of_continuousOn hc
  exact ⟨κ, fun s hs => by simpa [Real.norm_eq_abs] using hκ s hs⟩

end MLEJets.Bridge.R55b

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK MLEJets.MeanE MLEJets.Bridge.R53r MLEJets.Bridge.R55b
open MLEJets.Bridge.P1ScoreFamily (QuasiUnifK2)
open scoped ENNReal Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
  {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **The covariance data of the noisy general-family model** at the design, `Σₙ(u,η) = Σ[f_{ϑ(n,u),η}] + σ_ε²(u)I`,
in centred local coordinates with the natural norming `Δₙ = diag(Iₙ)^{-1/2}`; no representation constants, no atoms. -/
abbrev remlCov_55b : CovData K (q + 1) (P2Vec r) :=
  (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).covData

/-- **The parameter set `Θ × S` in local coordinates** (`noisyRawSet_52m`): `{u : ϑ(n,u) ∈ Θ, σ_ε²(u) ∈ S}`. -/
abbrev remlU_55b (Θ : Set (Fin q → ℝ)) (S : Set ℝ) (n : ℕ) : Set (Fin (q + 1) → ℝ) :=
  {u | WithLp.toLp 2 u ∈ P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S n}

set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F (`prop:qureml` with measurement error), general family, general jets** (`supp/remlbvm.tex`
l.16–22, `supp/part1.tex` l.687–694). Hypotheses: those of the ML theorem `nlbeta_c_jointH_paper_54b`, i.e. `ass:nlbeta` with
`ass:scorebounds` on `Θ' × H'` (`NlBetaAssH2_53o`), `ass:F`(iii) (`QuNearF3w`), `ass:infoeps` (`NlBetaInfoEps_52u`), `S`
compact in `(0,∞)` with `σ₀²` interior, `Lₙ = log N_n`, `Kₙ → ∞`, a quasi-uniform design in a bounded set; plus regressors `X`
of full rank `r₀` and contrasts `Ac` (range `ker Xᵀ`, rank `Kₙ − r₀`).

For the nuisance maximised over `H` (`H₁ = H`) or held at any `η* ∈ H` (`H₁ = {η*}`), every `ξ`, REML and profile likelihood,
and every maximiser over `Θ × H₁ × S`: `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀)(y − Xξ) + o_P(1)` under `P_ξ` and, for a measurable
`ϑ`-component, `Δₙ⁻¹(ϑ̂ − ϑ₀) ⇒ N(0,Γ⁻¹)` along every subsequence with `Γₙ → Γ`; both in the logarithmic noise coordinate
(`RemlStmt_53r`) and in the paper's linear one (`RemlLinStmt_55b`). -/
theorem nlbeta_reml_jointH_paper_55b (hd : 1 ≤ d) (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hSc : IsCompact S) (hSpos : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K xd)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.remlCov_55b L K xd σ0sq hσ) X hX Ac hspan hk
    ∀ H₁ : Set (P2Vec r), (H₁ = H ∨ ∃ ηs ∈ H, H₁ = {ηs}) →
      RemlStmt_53r Dm (P.remlU_55b L K xd σ0sq Θ S) H₁ ∧
      RemlLinStmt_55b Dm (P.natΔ L K xd σ0sq) σ0sq (P.remlU_55b L K xd σ0sq Θ S) H₁ := by
  intro Dm H₁ hH₁
  have hH₁' : IsClosed H₁ ∧ H₁ ⊆ H ∧ H₁.Nonempty := by
    rcases hH₁ with rfl | ⟨ηs, hηs, rfl⟩
    · exact ⟨h.base.Hcpt.isClosed, subset_rfl, ⟨P.η0, h.base.η0mem⟩⟩
    · exact ⟨isClosed_singleton, singleton_subset_iff.2 hηs, singleton_nonempty _⟩
  obtain ⟨κ0, hSκ⟩ := exists_logBound_55b hSc hSpos hσ
  obtain ⟨m, hmd, hβm, hm⟩ := exists_lprDeg_55b hd P.dim_lt
  obtain ⟨hxD, D₂, hD₂, Ch, hfill⟩ := hQ
  have hfill' : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤
      max Ch 1 * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))) := by
    filter_upwards [hfill, hK.eventually_ge_atTop 1] with n hn hK1 y hy
    obtain ⟨i, hi⟩ := hn y hy
    have : max (K n : ℝ) 1 = K n := max_eq_left (by exact_mod_cast hK1)
    rw [this]
    exact ⟨i, hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_reml_core_55b D2ℓ L K xd σ0sq hσ h hF3 hS hSκ hLn hK
  obtain ⟨hst, hEig⟩ := hmain Cs0 (κ0 + 1) le_rfl (by linarith) (P2Atoms.triv (q + 1) r K) (fun _ => 0) 0
    (fun _ => le_rfl) le_rfl hd hD hxD hIE hD₂ m hmd hβm hm (lt_of_lt_of_le one_pos (le_max_right _ _)) hfill'
    hH₁'.1 hH₁'.2.1 hH₁'.2.2 X hX Ac hspan hk rfl
  have hst' : RemlStmt_53r Dm (P.remlU_55b L K xd σ0sq Θ S) H₁ := hst
  exact ⟨hst', remlLin_of_remlStmt_55b Dm _ hσ (fun n => P.natΔ_pos L K xd σ0sq n _)
    (P.natΔ_noise L K xd σ0sq hσ hd hD hxD (P2Atoms.triv (q + 1) r K) hK).2 hEig hst'⟩

set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F, general family, `(τ,β)` jets** (`h2`): as `nlbeta_reml_jointH_paper_55b`, with `ass:infoeps`
derived (`NlBetaAss_52m.infoEps_TB_53l`, `prop:nlbeta`(a)). **No input beyond the paper's assumptions.** -/
theorem nlbeta_reml_jointH_TB_paper_55b (hd : 1 ≤ d) (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    {S : Set ℝ} (hSc : IsCompact S) (hSpos : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K xd)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.remlCov_55b L K xd σ0sq hσ) X hX Ac hspan hk
    ∀ H₁ : Set (P2Vec r), (H₁ = H ∨ ∃ ηs ∈ H, H₁ = {ηs}) →
      RemlStmt_53r Dm (P.remlU_55b L K xd σ0sq Θ S) H₁ ∧
      RemlLinStmt_55b Dm (P.natΔ L K xd σ0sq) σ0sq (P.remlU_55b L K xd σ0sq Θ S) H₁ := by
  obtain ⟨m, hmd, hβm, hm⟩ := exists_lprDeg_55b hd P.dim_lt
  obtain ⟨hxD, D₂, hD₂, Ch, hfill⟩ := id hQ
  have hfill' : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤
      max Ch 1 * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))) := by
    filter_upwards [hfill, hK.eventually_ge_atTop 1] with n hn hK1 y hy
    obtain ⟨i, hi⟩ := hn y hy
    have : max (K n : ℝ) 1 = K n := max_eq_left (by exact_mod_cast hK1)
    rw [this]
    exact ⟨i, hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  exact P.nlbeta_reml_jointH_paper_55b L K xd σ0sq hσ hd h hF3 hSc hSpos hS hLn hK hD hQ
    (NlBetaAss_52m.infoEps_TB_53l P L K xd D2ℓ σ0sq hσ h.base hF3 h2 hLn hK (P2Atoms.triv (q + 1) r K) hd hD hxD
      hD₂ m hmd hβm hm (lt_of_lt_of_le one_pos (le_max_right _ _)) hfill') X hX Ac hspan hk

/-- **The profile maximum likelihood statement written out** (`Lpr = sup_ξ` of the full log-likelihood, up to the constant at
the truth): for every `ξ` and every maximiser of the profile likelihood over `Uc × H₁`, the paper's local estimator (linear
`σ_ε²`) expands under `P_ξ` and has the limit law. -/
def ProfLinStmt_55b {m : ℕ → ℕ} {q r r₀ : ℕ} (Dm : MeanData m (q + 1) (P2Vec r) r₀) (Δ : ℕ → Fin (q + 1) → ℝ)
    (σ0sq : ℝ) (Uc : ℕ → Set (Fin (q + 1) → ℝ)) (H₁ : Set (P2Vec r)) : Prop :=
  ∀ ξ : Fin r₀ → ℝ, ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin (q + 1) → ℝ) × P2Vec r,
    MaxSel Dm.meanExt.Lpr (fun n => Dm.meanExt.Pξ n ξ) Uc H₁ S →
    ConvP (fun n => Dm.meanExt.Pξ n ξ)
        (fun n ω => ‖P1ScoreFamily.noisyLinH Δ σ0sq n (S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
          Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) ∧
    ((∀ n, Measurable fun ω => (S n ω).1) →
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
        Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
        TendstoInDistribution (fun k ω => WithLp.toLp 2 (P1ScoreFamily.noisyLinH Δ σ0sq (φ k) (S (φ k) ω).1)) atTop id
          (fun k => Dm.Pξ (φ k) ξ) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))

/-- **`cor:reml` clause F, profile likelihood, general family, general jets** (`H₁ = H` or `{η*}`, every `ξ`, linear
`σ_ε²`; hypotheses of `nlbeta_reml_jointH_paper_55b`). -/
theorem nlbeta_prof_jointH_paper_55b (hd : 1 ≤ d) (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hSc : IsCompact S) (hSpos : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K xd)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    ∀ H₁ : Set (P2Vec r), (H₁ = H ∨ ∃ ηs ∈ H, H₁ = {ηs}) →
      ProfLinStmt_55b (meanDataOfSpan (P.remlCov_55b L K xd σ0sq hσ) X hX Ac hspan hk) (P.natΔ L K xd σ0sq) σ0sq
        (P.remlU_55b L K xd σ0sq Θ S) H₁ := fun H₁ hH₁ ξ Sel hSel =>
  (P.nlbeta_reml_jointH_paper_55b L K xd σ0sq hσ hd h hF3 hSc hSpos hS hLn hK hD hQ hIE X hX Ac hspan hk H₁ hH₁).2
    ξ _ (Set.mem_insert_of_mem _ rfl) Sel hSel

/-- **`cor:reml` clause F, profile likelihood, general family, `(τ,β)` jets** (`ass:infoeps` derived). -/
theorem nlbeta_prof_jointH_TB_paper_55b (hd : 1 ≤ d) (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    {S : Set ℝ} (hSc : IsCompact S) (hSpos : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K xd)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    ∀ H₁ : Set (P2Vec r), (H₁ = H ∨ ∃ ηs ∈ H, H₁ = {ηs}) →
      ProfLinStmt_55b (meanDataOfSpan (P.remlCov_55b L K xd σ0sq hσ) X hX Ac hspan hk) (P.natΔ L K xd σ0sq) σ0sq
        (P.remlU_55b L K xd σ0sq Θ S) H₁ := fun H₁ hH₁ ξ Sel hSel =>
  (P.nlbeta_reml_jointH_TB_paper_55b L K xd σ0sq hσ hd h hF3 h2 hSc hSpos hS hLn hK hD hQ X hX Ac hspan hk H₁ hH₁).2
    ξ _ (Set.mem_insert_of_mem _ rfl) Sel hSel

/-- **The maximiser runs over the paper's `Θ × S`**: in the paper's linear local coordinate `v = noisyLinH u` the noise
variance is `σ₀² + Δₙ,ε vₑ`, and `u ∈ remlU_55b` iff the jet value lies in `Θ` and this variance lies in `S`. -/
theorem mem_remlU_iff_55b (Θ : Set (Fin q → ℝ)) (S : Set ℝ) (n : ℕ) (u : Fin (q + 1) → ℝ) :
    u ∈ P.remlU_55b L K xd σ0sq Θ S n ↔
      P.cptN L (P1ScoreFamily.jetΔ (P.natΔ L K xd σ0sq)) n (jetRest q u) ∈ Θ ∧
      σ0sq + P.natΔ L K xd σ0sq n (Fin.last q) *
        P1ScoreFamily.noisyLinH (P.natΔ L K xd σ0sq) σ0sq n u (Fin.last q) ∈ S := by
  rw [noisyLinH_noise_53p _ _ _ (P.natΔ_pos L K xd σ0sq n _).ne', ← nc_mul_eq_53p]
  rfl

end NlBetaFamily

end MLEJets.NlBeta

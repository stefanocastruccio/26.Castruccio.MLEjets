import MLEJets.Bridge.OneStepTrue_56a
import MLEJets.Bridge.P1CorVerifyGridFold
import MLEJets.Bridge.GridPaperF

/-!
# `thm:onestep`, unknown smoothness: the paper's one-step estimator under Assumptions E–G and H only

`supp/part3.tex`, `thm:onestep`, smoothness unknown (centred coordinates). All objects are the paper's, written from the
spectral densities `f_{ϑ,e} = exp(L e ϑ)` (no clipping, no surrogate model):

* `jetPt_56a x₀ h Δ n u = A_h(ϑ₀ᶜ + Δ_hu)`: the parameter `(τ,θ,β)` at the local centred coordinate `u`;
* `gridSig_56a h m f n = (∫cos⟨ω,x_j-x_k⟩f(ω)dω)_{jk}`: the covariance of the data on the grid `x_j = h m_j`;
* guard: `ϑ(u) ∈ U` (`U` of Assumption F) and `f_{ϑ(u),η*}` integrable (the field, and so `ℓ_h`, `I_h`, `Ĩ_h`, is
  defined exactly then); otherwise, or if `Î` is singular, the estimator is the pilot;
* `Î`: exact (`tInfo_56a`, `Δ_hI_hΔ_h`) or Whittle (`Δ_hĨ_hΔ_h`, `Ĩ_h = (c_D/2)∫_{C_h}ssᵀ` with the folded centred score
  symbols at `(ϑ(ũ),η*)`).

**`onestep_unknown_56a`**. No Assumption K: for a pilot in `U` far from `ϑ₀` nothing is used, since the pilot is
`O_P(1)` in the local scale and the balls `|u| ≤ R` are eventually in a fixed small neighbourhood of `ϑ₀`.

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression

set_option linter.unusedSectionVars false

variable {p q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The jet parameter `ϑ(u) = A_h(ϑ₀ᶜ + Δ_hu)` at the local centred coordinate `u`. -/
def jetPt_56a (x₀ : Jet p) (h : ℕ → ℝ) (Δ : ℕ → Fin (p + 2) → ℝ) (n : ℕ) (u : P3Vec (p + 2)) : Jet p :=
  cent x₀.2.2 (h n) (ofJet x₀ + WithLp.toLp 2 fun b => Δ n b * u b)

/-- The covariance matrix of the field with spectral density `f` at the grid points `h_n m_{n,j}`. -/
def gridSig_56a {N : ℕ → ℕ} (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (f : (Fin d → ℝ) → ℝ) (n : ℕ) :
    Matrix (Fin (N n)) (Fin (N n)) ℝ :=
  specCov volume (fun j => h n • zE (m n j)) (fun ω : E => f (WithLp.ofLp ω))

/-- A nonnegative, even, measurable `g ≤ C(1+‖·‖)^{-s}`, `s > d`, folds. -/
theorem foldDens_of_upper_56a {g : (Fin d → ℝ) → ℝ} {C s h : ℝ} (hg0 : ∀ ω, 0 ≤ g ω)
    (hhi : ∀ ω, g ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hs : (d : ℝ) < s) (hm : Measurable g) (he : ∀ ω, g (-ω) = g ω)
    (hh : 0 < h) (hh1 : h ≤ 1) : FoldDens h g := by
  have h1 : FoldDens h (fun ω : Fin d → ℝ => (1 + ‖ω‖) ^ (-s)) :=
    MLEJets.FarGrid.foldDens_of_bounds (c := 1) (C := 1) one_pos (fun ω => by rw [one_mul]) (fun ω => by rw [one_mul])
      hs (by fun_prop) (fun ω => by rw [norm_neg]) hh hh1
  exact foldDens_of_le h1 hm hg0 hhi he

lemma unif_sub_56a {Gn : ℕ → Matrix (Fin q) (Fin q) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} (hG : Tendsto Gn atTop (𝓝 Γ))
    {W : ℕ → P3Vec q → Matrix (Fin q) (Fin q) ℝ}
    (hW : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ R → ∀ i j, |(W n u - Gn n) i j| ≤ ε)
    (R ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ R → ∀ i j, |(W n u - Γ) i j| ≤ ε := by
  have h3 : ∀ᶠ n in atTop, ∀ i j, |(Gn n - Γ) i j| ≤ ε / 2 :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      have := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hG.sub_const Γ) i) j
      rw [sub_self] at this
      exact (this.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (show 0 < ε / 2 by positivity))).mono fun n hn => by
        simpa [Real.dist_eq] using hn
  filter_upwards [hW R (ε / 2) (by positivity), h3] with n h1 h2 u hu i j
  have a1 := abs_le.1 (h1 u hu i j)
  have a2 := abs_le.1 (h2 i j)
  simp only [Matrix.sub_apply] at a1 a2 ⊢
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The exact normalized information `Δ_hI_h(ϑ₀+Δ_hu,e)Δ_h` of the true covariances is close to `Γ` on balls. -/
theorem P3CovData.tInfo_unif_56a (D : P3CovData q r) (A : P3Atoms q r D.N) {es : P3Vec r}
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ0 : Tendsto (fun n => (D.toModel A).Γn n D.η0) atTop (𝓝 Γ))
    (hinfo : (D.toModel A).InfoUnif es) (S : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ)
    (hloc : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ R → ∀ᶠ u' in 𝓝 u, S n u' es = D.Sig n u' es)
    (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ R → ∀ i j, |(tInfo_56a S n u es - Γ) i j| ≤ ε := by
  have h3 : ∀ᶠ n in atTop, ∀ i j, |((D.toModel A).Γn n D.η0 - Γ) i j| ≤ ε / 2 :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      have := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hΓ0.sub_const Γ) i) j
      rw [sub_self] at this
      exact (this.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (show 0 < ε / 2 by positivity))).mono fun n hn => by
        simpa [Real.dist_eq] using hn
  filter_upwards [hinfo R (ε / 2) (by positivity), hloc R, h3] with n h1 h2 h4 u hu i j
  have hS := h2 u hu
  have hsc : ∀ y, tScore_56a S n u es y = WithLp.toLp 2 fun a =>
      deriv (fun t : ℝ => D.logLikY n (u + t • EuclideanSpace.single a 1) es y) 0 := fun y => by
    unfold tScore_56a
    congr 1; funext a
    have hc : Continuous fun t : ℝ => u + t • (EuclideanSpace.single a 1 : P3Vec q) := by fun_prop
    have ht : Tendsto (fun t : ℝ => u + t • (EuclideanSpace.single a 1 : P3Vec q)) (𝓝 0) (𝓝 u) := by
      simpa using hc.tendsto 0
    have h5 : (fun t : ℝ => Real.log (Density.mvGaussianPDFReal (S n (u + t • EuclideanSpace.single a 1) es) y))
        =ᶠ[𝓝 0] fun t : ℝ => Real.log (Density.mvGaussianPDFReal
          (D.Sig n (u + t • EuclideanSpace.single a 1) es) y) :=
      (ht.eventually hS).mono fun t ht => by simp only [ht]
    rw [h5.deriv_eq]
    show _ = deriv (fun t : ℝ => _ - _) 0
    rw [deriv_sub_const]
  have e1 : tInfo_56a S n u es = P3norm ((D.toModel A).Δ n) ((D.toModel A).Info n u es) := by
    ext a b
    rw [P3norm_apply]
    show ∫ y, _ ∂_ = D.Δ n a * (D.infoU n u es a b / (D.Δ n a * D.Δ n b)) * D.Δ n b
    have ha := (D.Δ_pos n a).ne'
    have hb := (D.Δ_pos n b).ne'
    have e2 : D.Δ n a * (D.infoU n u es a b / (D.Δ n a * D.Δ n b)) * D.Δ n b = D.infoU n u es a b := by field_simp
    rw [e2]
    simp only [hsc, tLaw_56a, hS.self_of_nhds]
    rfl
  have a1 := abs_le.1 (h1 u hu i j)
  have a2 := abs_le.1 (h4 i j)
  rw [e1]
  have e3 : (D.toModel A).Γn n (D.toModel A).η0 = (D.toModel A).Γn n D.η0 := rfl
  rw [e3] at a1
  simp only [Matrix.sub_apply] at a1 a2 ⊢
  exact abs_le.2 ⟨by linarith, by linarith⟩

section unknown

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- On `cmTheta` (a neighbourhood of `ϑ₀ᶜ`) the model's covariance is the true covariance, and `f` is integrable. -/
theorem centNuisCov_Sig_true_56a (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (n : ℕ) {u : P3Vec (p + 2)}
    (hu : (ofJet x₀ + WithLp.toLp 2 fun b => Δ n b * u b) ∈ cmTheta d x₀ U (h n)) {e : P3Vec r} (he : e ∈ H) :
    gridSig_56a h m (fun ω => Real.exp (L e (jetPt_56a x₀ h Δ n u) ω)) n =
        (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n u e ∧
      Integrable (fun ω => Real.exp (L e (jetPt_56a x₀ h Δ n u) ω)) := by
  set M := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm e with hM
  have hpt : M.pt n u ∈ M.Θ' n := hu
  have hptS : M.ptS n u = M.pt n u := by unfold P3FoldModelN.ptS; rw [ite_eq_left hpt]
  have hf : M.fθ n (M.pt n u) = fun ω => Real.exp (L e (jetPt_56a x₀ h Δ n u) ω) := by
    show (fun ω => Real.exp (L (cnH H η0 e) _ ω)) = _
    rw [cnH_of_mem he]; rfl
  have hU' : jetPt_56a x₀ h Δ n u ∈ U := hu.1.1
  have hfd : FoldDens (h n) (fun ω => Real.exp (L e (jetPt_56a x₀ h Δ n u) ω)) := by
    refine foldDens_of_upper_56a (C := M.B n) (fun ω => (Real.exp_pos _).le) (fun ω => ?_) (M.s_gt n)
      ((hH.E e he).cont _ hU').measurable ((hH.E e he).even _ hU') (hh n) (hh1 n)
    · have := M.hi n _ hpt ω
      rwa [hf] at this
  refine ⟨?_, hfd.integrable⟩
  have h1 := specCov_grid_fold (hh n) (m n) hfd
  refine h1.trans ?_
  show _ = specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (foldE (h n) (M.fθ n (M.ptS n u))))
  rw [hptS, hf]

/-- The model's Whittle information at a local parameter in `cmTheta` is the Whittle information of `f_{ϑ(u)}`. -/
theorem centModel_JwS_true_56a {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (cD : ℝ) (n : ℕ) {u : P3Vec (p + 2)}
    (hu : (ofJet x₀ + WithLp.toLp 2 fun b => Δ n b * u b) ∈ cmTheta d x₀ U (h n)) :
    (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).JwS cD n u =
      p3JmatS h (fun n' a => centSym L (jetPt_56a x₀ h Δ n u) (h n') a) cD n := by
  set M := centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
  have hptS : M.ptS n u = M.pt n u := by
    unfold P3FoldModelN.ptS; rw [ite_eq_left (show M.pt n u ∈ M.Θ' n from hu)]
  have hs : ∀ a, M.symS n u a = centSym L (jetPt_56a x₀ h Δ n u) (h n) a := fun a => by
    funext ω
    unfold P3FoldModelN.symS
    rw [hptS]; rfl
  ext a b
  simp only [P3FoldModelN.JwS, p3JmatS, Matrix.of_apply, hs]
  rfl

set_option maxHeartbeats 1600000 in
/-- **`thm:onestep`, smoothness unknown (with a nuisance; `H = {η₀}` for none).** Assumption H (`AssHS`: `ass:H`(i) on
`U × H'`, Assumptions E–F at every `e ∈ H`, `U` the convex open neighbourhood of `ϑ₀` of Assumption F), Assumption G for
the model at `η* ∈ H` (`hG`, `hG2`, `Γ ≻ 0`), the grid `G_h = D ∩ hℤ^d`, `h → 0`; `Δ_h`, `Γ` computed at `η*`.
`S n u e` is the true covariance of the data at `(ϑ₀ᶜ+Δ_hu, e)`. For a pilot `ũ = Δ_h⁻¹(ϑ̃ᶜ-ϑ₀ᶜ) = O_P(1)` under `P₀`
(a function of the grid data) and `Î ∈ {I_h(ϑ̃,η*), Ĩ_h(ϑ̃,η*)}` (`W = Δ_hÎΔ_h`), the one-step estimator
`T = ũ + (Δ_hÎΔ_h)⁻¹Δ_h∇ℓ_h(ϑ̃,η*)`, `T = ũ` if `ϑ̃ ∉ U`, if `f_{ϑ̃,η*}` is not integrable (`ℓ_h`, `Î` undefined) or if
`Î` is singular, satisfies for every `η ∈ H`:
1. `T = Γ⁻¹Z_h(η) + o_P(1)` under `P_{ϑ₀,η}` (`Z_h(η)` the normalized score at `(ϑ₀,η)`);
2. (`T` measurable) `T - u ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀+Δ_hu,η}` for every `u`: `T ⇒ N(0,Γ⁻¹)` (`u = 0`), and `T` is
   regular and efficient at `(ϑ₀,η)`. -/
theorem onestep_unknown_56a (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let Δ := centDelta Dd (L ηs) x₀ h
    let S : ∀ n, P3Vec (p + 2) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ := fun n u e =>
      gridSig_56a h m (fun ω => Real.exp (L e (jetPt_56a x₀ h Δ n u) ω)) n
    let G : ℕ → Set (P3Vec (p + 2)) := fun n => {u | jetPt_56a x₀ h Δ n u ∈ U ∧
      Integrable (fun ω => Real.exp (L ηs (jetPt_56a x₀ h Δ n u) ω))}
    ∀ W : ℕ → P3Vec (p + 2) → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ,
      (W = (fun n u => tInfo_56a S n u ηs) ∨ W = (fun n u => P3norm (Δ n)
        (p3JmatS h (fun n' a => centSym (L ηs) (jetPt_56a x₀ h Δ n u) (h n') a) cD n))) →
    ∀ ut : ∀ n, EuclideanSpace ℝ (Fin (N n)) → P3Vec (p + 2),
      BddP (fun n => tLaw_56a S n 0 η0) (fun n y => ‖ut n y‖) →
      ∀ η ∈ H, ConvP (fun n => tLaw_56a S n 0 η)
          (fun n y => ‖tOneStep_56a S G W ηs ut n y - P3act Γ⁻¹ (tScore_56a S n 0 η y)‖) ∧
        ((∀ n, Measurable (tOneStep_56a S G W ηs ut n)) → ∀ u : P3Vec (p + 2),
          TendstoInDistribution (fun n y => tOneStep_56a S G W ηs ut n y - u) atTop id (fun n => tLaw_56a S n u η)
            (multivariateGaussian 0 Γ⁻¹)) := by
  intro cD Δ S G W hWc ut hut
  have hE := hH.E ηs hηs
  have hF := hH.F ηs hηs
  have hLS := hH.logScale ηs hηs
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hΔpos := centDelta_pos hF hd hh hh1 hDd0 hG
  set Cv := centNuisCov hH hU hUc hx₀ N Δ none h m hΔpos hh hh1 hm with hCv
  set D := Cv.toCovData with hD
  let A : P3Atoms (p + 2) r D.N := trivAtoms (p + 2) r D.N
  obtain ⟨hΓ0, hsc, hinfo, hJw, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm
    hDd hDd0 hDf hgrid hηs hG hG2 hΓ A
  obtain ⟨CG, hCG⟩ := hG
  have hES := centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔpos hcD (fun n a => rfl) hCG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  obtain ⟨-, hcond⟩ := centNuis_conds hH hU hUc hx₀ N Δ none h m hΔpos hh hh1 hm hDd hDd0 hgrid' hES A
  have hΔ0 := centDelta_tendsto_zero (fun n a => (hΔpos n a).le) hES
  have hΔlog := centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔpos n a).le) hES
  -- the balls lie in the neighbourhood where the model is the true one
  have hball : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ u : P3Vec (p + 2), ‖u‖ ≤ R →
      (ofJet x₀ + WithLp.toLp 2 fun b => Δ n b * u b) ∈ cmTheta d x₀ U (h n) := fun R => by
    filter_upwards [centModel_ball_sub hE hF hU hUc hx₀ hLS N ηs Δ none h m hΔpos hh hh1 hm hΔ0 hΔlog R] with n hn u hu
    have hu' : WithLp.ofLp u ∈ Metric.closedBall (0 : Fin (p + 2) → ℝ) R :=
      mem_closedBall_zero_iff.2 ((norm_ofLp_le_euclid u).trans hu)
    exact (hn hu').1
  have hopen : ∀ n, IsOpen {u : P3Vec (p + 2) | (ofJet x₀ + WithLp.toLp 2 fun b => Δ n b * u b) ∈
      cmTheta d x₀ U (h n)} := fun n =>
    ((centModel hE hF hU hUc hx₀ hLS N ηs Δ none h m hΔpos hh hh1 hm).isOpen n).preimage (by fun_prop)
  have hloc : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ u : P3Vec (p + 2), ‖u‖ ≤ R → u ∈ G n ∧
      ∀ e ∈ H, ∀ᶠ u' in 𝓝 u, S n u' e = D.Sig n u' e := fun R => by
    filter_upwards [hball R] with n hn u hu
    have h1 := hn u hu
    refine ⟨⟨h1.1.1, (centNuisCov_Sig_true_56a hH hU hUc hx₀ N Δ none h m hΔpos hh hh1 hm n h1 hηs).2⟩, fun e he => ?_⟩
    filter_upwards [(hopen n).mem_nhds h1] with u' hu'
    exact (centNuisCov_Sig_true_56a hH hU hUc hx₀ N Δ none h m hΔpos hh hh1 hm n hu' he).1
  have hW : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec (p + 2), ‖u‖ ≤ R → ∀ i j, |(W n u - Γ) i j| ≤ ε := by
    intro R ε hε
    rcases hWc with rfl | rfl
    · exact D.tInfo_unif_56a A hΓ0 hinfo S (fun R => (hloc R).mono fun n hn u hu => (hn u hu).2 ηs hηs) R ε hε
    · have h1 := unif_sub_56a hΓ0 hJw R ε hε
      filter_upwards [h1, hball R] with n h1 h2 u hu i j
      have e1 := centModel_JwS_true_56a hE hF hU hUc hx₀ hLS N ηs Δ none h m hΔpos hh hh1 hm cD n (h2 u hu)
      have h3 := h1 u hu i j
      rw [e1] at h3
      exact h3
  exact D.oneStep_true_56a A hH.η0_mem hηs hΓ hsc hinfo (fun η hη => by
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hcondH η hη
    exact ⟨(hcond η hη).1, hc1.2, hc2, hc3, hc4⟩) S hloc hW hut

end unknown

end MLEJets.Bridge

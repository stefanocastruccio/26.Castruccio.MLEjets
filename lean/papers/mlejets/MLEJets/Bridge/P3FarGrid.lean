import MLEJets.Bridge.IdentifyP3
import MLEJets.GridTaper.CorFarGridA

/-!
# The far bound of Part 3 (`P3FarBound`) from the density form (`farDensProb`)

`p3FarBound_of_farDensProb`: for the Gaussian model `M` (`P3IsCovAt`: the data at `(0, η₀)` are `N(0, Σₙ(0))`)
whose covariances are those of a `CovData` `C` (`M.Sig n u η = C.Sig n u η`), the far bound
`P₀(∃ (u,η) ∈ farₙ, Lₙ(u,η) ≥ -K) → 0` for every `K` (`P3FarBound`, the conclusion of `cor:far`) follows from
`κₙ → ∞` and `farDensProb C n Aₙ (κₙ/2) → 0` with `farₙ ⊆ Aₙ`. With `cor_far_grid_a` this discharges the
conclusion of `P3HypCorFarGrid` for the grid model.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton GaussianLean.Density
open scoped ENNReal

variable {q r : ℕ}

theorem p3FarBound_of_farDensProb (M : P3Model q r) {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (hcov : P3IsCovAt M Sig dSig)
    (C : CovData M.N q (P3Vec r)) (hη : C.η₀ = M.η0)
    (hSig : ∀ n u η, M.Sig n u η = C.Sig n (WithLp.ofLp u) η)
    {far : ℕ → Set (P3Vec q × P3Vec r)} {A : ℕ → Set ((Fin q → ℝ) × P3Vec r)}
    (hA : ∀ n p, p ∈ far n → (WithLp.ofLp p.1, p.2) ∈ A n) {κ : ℕ → ℝ} (hκ : Tendsto κ atTop atTop)
    (hD : Tendsto (fun n => farDensProb C n (A n) (κ n / 2)) atTop (𝓝 0)) :
    P3FarBound M far := by
  intro K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD (Eventually.of_forall fun _ => zero_le)
    ?_
  filter_upwards [hκ.eventually_ge_atTop (2 * K)] with n hn
  have hS₀ := C.Sig_pd n 0 C.η₀
  have hS0' : Sig n 0 = C.Sig n 0 C.η₀ := by
    rw [← hcov.Sig_eq, hSig, hη]; rfl
  have hlaw : (M.QM M.η0).map (M.data n) = (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp := by
    rw [M.Q_data n M.η0, hcov.Pn_eq, hS0']
  rw [farDensProb, withDensity_gaussDens hS₀, ← hlaw]
  refine le_trans (measure_mono ?_) (Measure.le_map_apply (hcov.data_meas n) _)
  rintro ω ⟨p, hp, hL⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  set y : Fin (M.N n) → ℝ := M.data n ω
  have h0 := mvGaussianPDFReal_pos hS₀ (WithLp.toLp 2 y)
  have h1 := mvGaussianPDFReal_pos (C.Sig_pd n (WithLp.ofLp p.1) p.2) (WithLp.toLp 2 y)
  have hle : Real.exp (-(κ n / 2)) * mvGaussianPDFReal (C.Sig n 0 C.η₀) (WithLp.toLp 2 y) ≤
      mvGaussianPDFReal (C.Sig n (WithLp.ofLp p.1) p.2) (WithLp.toLp 2 y) := by
    have hL' : -(κ n / 2) ≤ M.L n p.1 p.2 ω := by linarith
    have := Real.exp_le_exp.2 hL'
    have e0 : M.Sig n 0 M.η0 = C.Sig n 0 C.η₀ := by rw [hSig, hη]; rfl
    simp only [P3Model.L, P3Model.logLikY, hSig n p.1 p.2, e0] at this
    rw [← Real.log_div h1.ne' h0.ne', Real.exp_log (div_pos h1 h0), le_div_iff₀ h0] at this
    exact this
  refine le_trans ?_ (le_iSup₂_of_le (WithLp.ofLp p.1, p.2) (hA n p hp) le_rfl)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [gaussDens_eq_mvGaussianPDFReal] using hle

open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid Real in
/-- **Link of the Part-3 grid model with the concrete grid model of `cor:far`(a)** (`thm:grid`, unknown smoothness).
Data: the covariance data `C` of `M` (`M.Sig n u η = C.Sig n u η`), the grid design on `D` (`D°` open nonempty,
all its grid points observed, observed points in `|x| ≤ R_D`), `Lₙ = log(1/hₙ)`, the embedding `e` of `(u, η)` in the
paper's coordinates `p` (`𝒫 ⊆ 𝒫' = U'` convex, `𝒫` bounded, `e(0,η₀) = p₀`), `Σₙ = Σ_{hₙ}[f_{e(·)}]`.
Implications identifying the opaque atoms: `AssABunif` (Assumption K(i) uniformly on `Θ'`) gives the bounds of
`sec:far-brackets` (the class `𝒢` with exponents in `[s₋, s₊-1]`, the Euclidean log-score bound); `bandK`
(Assumption K(ii)) gives `eq:far-bandgrid` at `a = 0`; the far region in local coordinates
(`|Δ_{ββ}u_β| ≥ C₀/L`, `u ∈ Uₙ`, `η ∈ H`) lies in `{p ∈ 𝒫 : |β - β₀| ≥ C₀/L}` (`β - β₀ = Δ_{ββ}u_β`). -/
structure P3GridFarLink {M : P3Model q r} (G : P3Grid M) (iβ : Fin q) (Lh : ℕ → ℝ) (U : ℕ → Set (P3Vec q))
    (H : Set (P3Vec r)) where
  C : CovData M.N q (P3Vec r)
  hη : C.η₀ = M.η0
  hSig : ∀ n u η, M.Sig n u η = C.Sig n (WithLp.ofLp u) η
  d : ℕ
  hd : 0 < d
  B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ
  hBdot : ∀ ω x, B ω x = ∑ j, ω j * x j
  h : ℕ → ℝ
  hh : Tendsto h atTop (𝓝[>] 0)
  hLh : ∀ n, Lh n = Real.log (1 / h n)
  mdes : ∀ n, Fin (M.N n) → Fin d → ℤ
  hinj : ∀ n, Function.Injective (mdes n)
  Do : Set (EuclideanSpace ℝ (Fin d))
  hDo : IsOpen Do
  hDne : Do.Nonempty
  hdesign : ∀ n z, h n • zE z ∈ Do → z ∈ Set.range (mdes n)
  RD : ℝ
  hRD : 0 ≤ RD
  hDb : ∀ n i, ‖h n • zE (mdes n i)‖ ≤ RD
  q' : ℕ
  e : (Fin q → ℝ) × P3Vec r → (Fin q' → ℝ)
  f : (Fin q' → ℝ) → (Fin d → ℝ) → ℝ
  hSigGrid : ∀ n θ, C.Sig n θ.1 θ.2 = gridSig B (h n) (mdes n) (f (e θ))
  hFD : ∀ n θ, FoldDens (h n) (f (e θ))
  P : Set (Fin q' → ℝ)
  U' : Set (Fin q' → ℝ)
  hPU : P ⊆ U'
  hUc : Convex ℝ U'
  RP : ℝ
  hRP : 0 ≤ RP
  hPb : ∀ p ∈ P, ‖p‖ ≤ RP
  p₀ : Fin q' → ℝ
  hp₀ : p₀ ∈ U'
  he₀ : e (0, C.η₀) = p₀
  hfpos : ∀ p x, 0 < f p x
  iβ' : Fin q'
  class_of : G.AssABunif → ∃ (c Cc Acl sm sp Msc : ℝ) (sexp : (Fin q' → ℝ) → ℝ)
      (F' : (Fin d → ℝ) → (Fin q' → ℝ) → (Fin q' → ℝ) →L[ℝ] ℝ),
    0 < c ∧ c ≤ Cc ∧ (d : ℝ) < sm ∧ 0 ≤ Acl ∧ 0 ≤ Msc ∧
    (∀ p ∈ U', sm ≤ sexp p ∧ sexp p + 1 ≤ sp ∧ InFarClass c Cc Acl (sexp p) (f p)) ∧
    (∀ ω, ∀ x ∈ U', HasFDerivWithinAt (fun p => Real.log (f p ω)) (F' ω x) U' x) ∧
    (∀ ω, ∀ x ∈ U', ∀ a, |F' ω x (Pi.single a 1)| ≤
      Msc * (1 + Real.log (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖)))
  band_of : G.bandK → ∃ cb : ℝ, 0 < cb ∧ ∀ᶠ n in atTop, ∀ p ∈ P, 1 / Real.log (1 / h n) ≤ |p iβ' - p₀ iβ'| →
      cb * min ((p iβ' - p₀ iβ') ^ 2) 1 ≤ h n ^ d * ∫ ω in (closedAnnulus (π / (4 * h n)) (π / (2 * h n)) :
        Set (EuclideanSpace ℝ (Fin d))), min (logRatioFold (h n) (f p) (f p₀) ω ^ 2) 1
  far_of : ∀ C0 : ℝ, 1 ≤ C0 → ∀ n, ∀ p ∈ P3far M iβ Lh C0 U H n,
    e (WithLp.ofLp p.1, p.2) ∈ P ∧ C0 / Real.log (1 / h n) ≤ |e (WithLp.ofLp p.1, p.2) iβ' - p₀ iβ'|

/-- **`P3HypCorFarGrid` discharged** (`cor:far`(a) with the remark after it): for the Gaussian grid model linked by
`P3GridFarLink`, Assumption K(i) uniformly (`AssABunif`) and K(ii) (`bandK`) give the far bound on
`{|β-β₀| ≥ C₀/L} × H` for every `C₀ ≥ 1` (`cor_far_grid_a` + `p3FarBound_of_farDensProb`). -/
theorem P3GridFarLink.hypCorFarGrid {M : P3Model q r} {G : P3Grid M} {iβ : Fin q} {Lh : ℕ → ℝ}
    {U : ℕ → Set (P3Vec q)} {H : Set (P3Vec r)} (L : P3GridFarLink G iβ Lh U H)
    {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (hc : P3IsCovAt M Sig dSig) :
    P3HypCorFarGrid G iβ Lh U H := by
  intro hAu hbK C0 hC0
  obtain ⟨c, Cc, Acl, sm, sp, Msc, sexp, F', hc0, hcC, hsm, hA, hMsc, hclass, hF, hscore⟩ := L.class_of hAu
  obtain ⟨cb, hcb, hband⟩ := L.band_of hbK
  set A : ℕ → Set ((Fin q → ℝ) × P3Vec r) := fun n =>
    {θ | ∃ p ∈ P3far M iβ Lh C0 U H n, θ = (WithLp.ofLp p.1, p.2)} with hAdef
  obtain ⟨κ, hκ, -, hD⟩ := FarGridA.cor_far_grid_a L.hd L.C L.B L.hBdot L.hh L.mdes L.hinj L.hDo L.hDne
    L.hdesign L.hRD L.hDb L.e L.f L.hSigGrid L.hFD L.hPU L.hRP L.hPb L.p₀ L.hp₀ L.he₀ hc0 hcC hsm hA sexp
    hclass L.hfpos L.hUc hF hMsc hscore L.iβ' hcb hband hC0 (A := A) (by
      rintro n θ ⟨p, hp, rfl⟩
      exact L.far_of C0 hC0 n p hp)
  exact p3FarBound_of_farDensProb M hc L.C L.hη L.hSig (A := A) (fun n p hp => ⟨p, hp, rfl⟩) hκ hD

end MLEJets.Bridge

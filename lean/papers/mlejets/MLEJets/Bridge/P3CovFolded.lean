import MLEJets.Bridge.P3InfoUpperConcrete
import GaussianLean.Traces.SpecCovDeriv
import GaussianLean.Traces.DesignInfoSet
import GaussianLean.Lattice.FoldingEuclid
import GaussianLean.Tapers.GridCovarianceReal

/-!
# Part 3: a concrete `P3CovData` from folded spectral densities; `hSig`, `hdSig` and the derivative identity

`P3CovData.Sig` is an abstract field, so `P3_thm_info_concrete_upper` (upper half of D7) took the grid realization
`Σₙ = Σ[F_h1_{C_h}]`, `Σ'_{n,a} = Σ[s_aF_h1_{C_h}]` as hypotheses `hSig`, `hdSig`. Here the covariance data are
**built** from the folded spectral densities (the folded form `eq:form` of the grid covariance,
`bᵀΣb = ∫_{C_h} f_h|b̂|²`):

* `P3FoldCov q r d`: design points `xₙ`, mesh `hₙ`, the folded densities `F n u η = (f_{ϑ₀+Δₙu,η})_{hₙ}` on `C_h`
  (integrable on `C_h`) and their folded `ϑ_a`-derivatives `dF n η a = (∂_af_{ϑ₀,η})_{hₙ}`, with the `u`-derivative
  `∂_{u_a}F n u η|_{u=0} = Δₙₐ dF n η a` on `C_h`, a local Lipschitz bound in `u_a` integrable over `C_h`, and the
  positive definiteness of `Σ[F1_{C_h}]` (for distinct grid points this is the folding identity plus
  `specCov_posDef`);
* `P3FoldCov.toCovData`: `Sig n u η := Σ[F n u η · 1_{C_h}]`, `dSig n η a := Σ[dF n η a · 1_{C_h}]`; symmetry from
  `specCov_symm`, and **the derivative identity** `∂_{u_a}Σₙ(u,η)|_{u=0} = Δₙₐ Σ'ₐ(η)` (field `hasDeriv`) from
  `hasDerivAt_specCov` (differentiation under the integral sign, `∂Σ = Σ[∂f]`);
* `toCovData_hSig`, `toCovData_hdSig`: `hSig`, `hdSig` of `P3_thm_info_concrete_upper` hold for it, when
  `F n 0 η₀ = F_h` and `dF n η₀ a = s_a F_h` on `C_h` (`dF_eq_p3Sym_mul_foldE`: the case `F_h = (f)_h`,
  `dF = (g_a)_h`, `s_a = (g_a)_h/(f)_h`, `(f)_h > 0`);
* `P3_thm_info_folded_upper`: `thm:info` on the concrete model with the upper half of D7 proved and **no `hSig`,
  `hdSig` hypotheses**.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Metric GaussianLean GaussianLean.Skeleton
open GaussianLean.Christoffel GaussianLean.TaperGrid

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Folded covariance data** of the Part 3 grid model: design points, mesh, the folded densities
`F n u η = (f_{ϑ₀+Δₙu,η})_{hₙ}` and their folded `ϑ_a`-derivatives `dF n η a` on `C_h`. -/
structure P3FoldCov (q r d : ℕ) where
  N : ℕ → ℕ
  η0 : P3Vec r
  Δ : ℕ → Fin q → ℝ
  noise : Option (Fin q)
  h : ℕ → ℝ
  x : ∀ n, Fin (N n) → EuclideanSpace ℝ (Fin d)
  F : ℕ → P3Vec q → P3Vec r → EuclideanSpace ℝ (Fin d) → ℝ
  dF : ℕ → P3Vec r → Fin q → EuclideanSpace ℝ (Fin d) → ℝ
  Δ_pos : ∀ n a, 0 < Δ n a
  F_int : ∀ n u η, IntegrableOn (F n u η) (Ch (h n))
  dF_meas : ∀ n η a, AEStronglyMeasurable (dF n η a) (volume.restrict (Ch (h n)))
  /-- local Lipschitz bound in `u_a` at `u = 0`, integrable over `C_h` -/
  lip : ∀ n η a, ∃ ε > 0, ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, IntegrableOn b (Ch (h n)) ∧
    ∀ ω ∈ (Ch (h n) : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ ball (0 : ℝ) ε,
      |F n (t • EuclideanSpace.single a 1) η ω - F n 0 η ω| ≤ b ω * |t|
  /-- `∂_{u_a}F n u η|_{u=0} = Δₙₐ dF n η a` on `C_h` -/
  deriv : ∀ n η a, ∀ ω ∈ (Ch (h n) : Set (EuclideanSpace ℝ (Fin d))),
    HasDerivAt (fun t : ℝ => F n (t • EuclideanSpace.single a 1) η ω) (Δ n a * dF n η a ω) 0
  pd : ∀ n u η, (specCov volume (x n) ((Ch (h n) : Set (EuclideanSpace ℝ (Fin d))).indicator (F n u η))).PosDef

namespace P3FoldCov

variable (C : P3FoldCov q r d)

/-- `Σₙ(u,η) = Σ[F n u η · 1_{C_h}]`. -/
noncomputable def Sig (n : ℕ) (u : P3Vec q) (η : P3Vec r) : Matrix (Fin (C.N n)) (Fin (C.N n)) ℝ :=
  specCov volume (C.x n) ((Ch (C.h n) : Set E).indicator (C.F n u η))

/-- `Σ'ₐ(η) = Σ[dF n η a · 1_{C_h}]`. -/
noncomputable def dSig (n : ℕ) (η : P3Vec r) (a : Fin q) : Matrix (Fin (C.N n)) (Fin (C.N n)) ℝ :=
  specCov volume (C.x n) ((Ch (C.h n) : Set E).indicator (C.dF n η a))

open scoped Matrix.Norms.L2Operator in
/-- **The derivative identity** `∂_{u_a}Σₙ(u,η)|_{u=0} = Δₙₐ Σ'ₐ(η)` (`∂Σ = Σ[∂f]`). -/
theorem hasDerivAt_Sig (n : ℕ) (η : P3Vec r) (a : Fin q) :
    HasDerivAt (fun t : ℝ => C.Sig n (t • EuclideanSpace.single a 1) η) (C.Δ n a • C.dSig n η a) 0 := by
  obtain ⟨ε, hε, b, hb, hlip⟩ := C.lip n η a
  set S : Set E := Ch (C.h n)
  have hS : MeasurableSet S := measurableSet_Ch _
  have hw' : S.indicator (fun ω => C.Δ n a * C.dF n η a ω) = fun ω => C.Δ n a * S.indicator (C.dF n η a) ω := by
    funext ω; by_cases hω : ω ∈ S <;> simp [hω]
  have key := hasDerivAt_specCov (μ := volume) (C.x n)
    (w := fun t => S.indicator (C.F n (t • EuclideanSpace.single a 1) η))
    (w' := S.indicator (fun ω => C.Δ n a * C.dF n η a ω)) (b := S.indicator b) hε
    (fun t _ => (aestronglyMeasurable_indicator_iff hS).2 (C.F_int n _ η).aestronglyMeasurable)
    (by simpa using (integrable_indicator_iff hS).2 (C.F_int n 0 η))
    ((aestronglyMeasurable_indicator_iff hS).2 ((C.dF_meas n η a).const_mul _))
    ((integrable_indicator_iff hS).2 hb)
    (Eventually.of_forall fun ω t ht => by
      by_cases hω : ω ∈ S
      · simpa [Set.indicator_of_mem hω] using hlip ω hω t ht
      · simp [Set.indicator_of_notMem hω])
    (Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ S
      · simp only [Set.indicator_of_mem hω]; exact C.deriv n η a ω hω
      · simp only [Set.indicator_of_notMem hω]; exact hasDerivAt_const _ _)
  rw [hw', specCov_const_mul] at key
  exact key

open scoped Matrix.Norms.L2Operator in
/-- **The concrete covariance data**: `Sig := Σ[F1_{C_h}]`, `dSig := Σ[dF1_{C_h}]`. -/
noncomputable def toCovData : P3CovData q r where
  N := C.N
  η0 := C.η0
  Δ := C.Δ
  noise := C.noise
  Sig := C.Sig
  dSig := C.dSig
  Δ_pos := C.Δ_pos
  Sig_pd := C.pd
  dSig_symm _ _ _ := specCov_symm _ _
  hasDeriv := C.hasDerivAt_Sig

/-- **`hSig`** for the concrete data. -/
theorem toCovData_hSig {Fh : ℝ → E → ℝ} (hF0 : ∀ n, C.F n 0 C.η0 = Fh (C.h n)) (n : ℕ) :
    C.toCovData.Sig n 0 C.toCovData.η0 = specCov volume (C.x n) ((Ch (C.h n) : Set E).indicator (Fh (C.h n))) := by
  show C.Sig n 0 C.η0 = _
  rw [Sig, hF0]

/-- **`hdSig`** for the concrete data, when `dF n η₀ a = s_a F_h` on `C_h`. -/
theorem toCovData_hdSig {Fh : ℝ → E → ℝ} {sym : ℕ → Fin q → (Fin d → ℝ) → ℝ}
    (hdF : ∀ n a, ∀ ω ∈ (Ch (C.h n) : Set E), C.dF n C.η0 a ω = sym n a (WithLp.ofLp ω) * Fh (C.h n) ω)
    (n : ℕ) (a : Fin q) :
    C.toCovData.dSig n C.toCovData.η0 a = specCov volume (C.x n)
      (fun ω => sym n a (WithLp.ofLp ω) * (Ch (C.h n) : Set E).indicator (Fh (C.h n)) ω) := by
  show specCov volume (C.x n) ((Ch (C.h n) : Set E).indicator (C.dF n C.η0 a)) = _
  congr 1; funext ω
  by_cases hω : ω ∈ (Ch (C.h n) : Set E)
  · simp [Set.indicator_of_mem hω, hdF n a ω hω]
  · simp [Set.indicator_of_notMem hω]

end P3FoldCov

/-- The folded case: `(g_a)_h = s_a (f)_h` with `s_a = (g_a)_h/(f)_h`, wherever `(f)_h ≠ 0`. -/
lemma dF_eq_p3Sym_mul_foldE {h : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ} {g : Fin q → (Fin d → ℝ) → ℝ} (n : ℕ) (a : Fin q)
    (ω : E) (hf : foldE (h n) f ω ≠ 0) :
    foldE (h n) (g a) ω = p3Sym h f g n a (WithLp.ofLp ω) * foldE (h n) f ω := by
  simp only [p3Sym, foldE] at hf ⊢
  rw [div_mul_cancel₀ _ hf]

/-- **The field `pd` on a grid design** (round-28 merge): for grid points `xⱼ = h mⱼ` with injective `m` and positive
folded densities integrable on `C_h`, `Σ[F1_{C_h}] ≻ 0`. From the complex grid covariance
(`GaussianLean.TaperGrid.specCov_grid_posDef`: `specCov (hm_·)(1_{C_h}F) = Re Σ[F]`, `gridCovC_posDef`). -/
theorem P3FoldCov.pd_of_grid {N : ℕ → ℕ} {h : ℕ → ℝ} {x : ∀ n, Fin (N n) → E}
    {F : ℕ → P3Vec q → P3Vec r → E → ℝ} (m : ∀ n, Fin (N n) → (Fin d → ℤ))
    (hx : ∀ n j, x n j = h n • GaussianLean.Poisson.zE (m n j)) (hm : ∀ n, Function.Injective (m n))
    (hh : ∀ n, 0 < h n) (hpos : ∀ n u η ω, 0 < F n u η ω) (hint : ∀ n u η, IntegrableOn (F n u η) (Ch (h n))) :
    ∀ n u η, (specCov volume (x n) ((Ch (h n) : Set E).indicator (F n u η))).PosDef := by
  intro n u η
  have e : x n = fun j => h n • GaussianLean.Poisson.zE (m n j) := funext (hx n)
  rw [e]
  exact GaussianLean.TaperGrid.specCov_grid_posDef (hh n) (hpos n u η) (hint n u η) (hm n)

namespace P3CovData

/-- **`thm:info` on the concrete folded model, upper half of D7 proved**, with the grid realization `hSig`, `hdSig`
now proved (`P3FoldCov.toCovData_hSig`, `toCovData_hdSig`): for covariance data `D = C.toCovData` built from folded
densities with `F n 0 η₀ = F_h` and `dF n η₀ a = s_aF_h` on `C_h`. Remaining as in `P3_thm_info_concrete_upper`:
the lower half `P3PcInfoLower`, `s_a ∈ L²(C_h)`, distinct points, the inputs of `lem:pc-facts`. -/
theorem P3_thm_info_folded_upper (Cv : P3FoldCov q r d) (A : P3Atoms q r Cv.toCovData.N)
    (G : P3GridData (Cv.toCovData.toModel A) d)
    (hΔ : ∀ n a, Cv.toCovData.Δ n a = (G.cD / 2 * ∫ ω in gridCube (d := d) (G.h n) 0,
      p3Sym G.h G.f G.g n a ω * p3Sym G.h G.f G.g n a ω) ^ (-(1 : ℝ) / 2))
    (hL2 : ∀ n a, MemLp (p3Sym G.h G.f G.g n a) 2 (volume.restrict (gridCube (d := d) (G.h n) 0)))
    (Fh : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) {CF Mx Cg : ℝ} (hF : P3PcFactsHyp Fh CF Mx Cg)
    (hFe : ∀ h ω, Fh h (-ω) = Fh h ω) (hx : ∀ n, Function.Injective (Cv.x n))
    (hhG : G.h = Cv.h)
    (hF0 : ∀ n, Cv.F n 0 Cv.η0 = Fh (Cv.h n))
    (hdF : ∀ n a, ∀ ω ∈ (Ch (Cv.h n) : Set (EuclideanSpace ℝ (Fin d))),
      Cv.dF n Cv.η0 a ω = p3Sym G.h G.f G.g n a (WithLp.ofLp ω) * Fh (Cv.h n) ω)
    {Dd : Set (EuclideanSpace ℝ (Fin d))} {rc Cd : ℝ}
    (hdes : P3ChristDesignR Fh G.h (fun n => Finset.univ.image (Cv.x n)) Dd rc Cd)
    (htend : Tendsto G.h atTop (𝓝 0)) (hFint : ∀ n, IntegrableOn (Fh (G.h n)) (Ch (G.h n)))
    (hγ : ∀ a, 0 ≤ G.γ a) (hsm : ∀ n a, Measurable (p3Sym G.h G.f G.g n a))
    {K : ℝ} (hK : 0 ≤ K) (hsb : ∀ n a ω, |p3Sym G.h G.f G.g n a ω| ≤ K * mEnv (G.h n) (G.γ a) ω)
    (hcD : G.cD = (volume (closure Dd)).toReal / (2 * π) ^ d)
    (hlow : (∀ a, GridEnvSys (d := d) (fun n => G.h n) (fun n => mEnv (G.h n) (G.γ a))
        (fun n => (Cv.toCovData.toModel A).Δ n a) G.A) →
      P3PcSymbA G.h G.f G.g (G.gω (Cv.toCovData.toModel A).η0) G.γ G.s →
      P3PcInfoLower G.h G.f G.g G.γ (Cv.toCovData.toModel A).Δ (N := (Cv.toCovData.toModel A).N)
        (fun n u => Cv.toCovData.Sig n u Cv.toCovData.η0)
        (fun n a => Cv.toCovData.dSig n Cv.toCovData.η0 a) G.cD)
    (hA : G.toGrid.AssAB (Cv.toCovData.toModel A).η0) (hC1 : G.toGrid.AssC1) :
    Tendsto (fun n => P3norm ((Cv.toCovData.toModel A).Δ n)
      ((Cv.toCovData.toModel A).Info n 0 (Cv.toCovData.toModel A).η0 -
        G.toGrid.Jw n 0 (Cv.toCovData.toModel A).η0)) atTop (𝓝 0) := by
  refine Cv.toCovData.P3_thm_info_concrete_upper A G hΔ hL2 Fh hF hFe Cv.x hx hdes htend hFint
    (fun n => ?_) (fun n a => ?_) hγ hsm hK hsb hcD hlow hA hC1
  · rw [hhG]; exact Cv.toCovData_hSig hF0 n
  · rw [hhG]; exact Cv.toCovData_hdSig (sym := p3Sym Cv.h G.f G.g) (fun n a ω hω => by simpa only [hhG] using hdF n a ω hω) n a

end P3CovData

end MLEJets.Bridge

import MLEJets.Bridge.ComposePart3Info
import MLEJets.Bridge.ConcreteP3
import GaussianLean.Lattice.FoldingValue
import GaussianLean.Traces.GramFolding

/-!
# A concrete `P3Grid`: the grid links `P3GridEnvLink`, `P3GridInfoLink`, `P3GridKLink` discharged; `P3PcKSpec`

The Part 3 grid atoms (`P3Grid` of `MLEJets.Skeleton.Part3`: Whittle information `J_h`, Assumptions A–C, the envelope
system, the folded symbol bounds, the Assumption D integral) are opaque; the links of
`MLEJets.Bridge.ComposePart3Env` / `ComposePart3Info` identify them with the concrete objects of `sec:pc-verify`. Here a
grid is **built** from the folded densities of `sec:pc-verify` and the links are **proved** for it:

* `P3GridData M d`: mesh `hₙ ∈ (0,1]`, the spectral densities `f_{ϑ₀+Δₙu,η}` (`dens`) and their `ϑ_a`-derivatives
  (`ddens`), the `ω`-gradients of the derivatives at `ϑ₀` (`gω`), envelope exponents `γ_a ∈ [0,A]`, decay `s`, the
  constant `c_D`, and the atoms not read by these links (Assumptions A–B uniform, H, J(ii), K(ii)-(iii)) as given;
* `P3GridData.toGrid`: `J_h(u,η)_{ab} = (c_D/2)∫_{C_h} s_a s_b` with the folded symbols `s_a = (∂_af)_h / f_h` at
  `(ϑ₀+Δₙu, η)`; `AssAB η` = grid regime (`hₙ → 0`, `2γ_a ≤ d`) and (B1)–(B2) (`P3DensB`) at `(ϑ₀,η)`; `AssC1` = `∫_{C_h}m_{γ_a}² ≤ CJ_{h,aa}`;
  `envSys` = (e1)–(e4) for `(m_{γ_a}, Δ_{h,aa})`; `symb` = `lem:pc-symb`(a) folded (`P3PcSymbA`); `idInt` = `∫_{C_h}r_u²`;
* `envLink_toGrid`, `infoLink_toGrid`, `kLink_toGrid`: the three links hold for the construction (given `s_a ∈ L²(C_h)`
  for `infoLink`).

Then the input E11 `P3PcKSpec` (`lem:pc-K`, spectrum part) is **discharged** for grid covariance matrices
(`p3PcKSpec_of_dens`): if `Σₙ(u) = Σ[f_{u}]` is the covariance matrix of the grid design for the spectral density
`f_u = f_{ϑ₀+Δₙu,η₀}` (`covMat`) and the unfolded bounds `c(1+|ω|)^{-s} ≤ f_u, f_0 ≤ C(1+|ω|)^{-s}`, `s > d`, hold on `Uₙ`
under Assumptions A–B uniform (the `lo`/`hi`/`base` parts of `P3DensU`), then `c'Σ₀ ≤ Σ_u ≤ C'Σ₀` on `Uₙ`
(`lem:fold` (`fold_ratio_bounds`) and `covMat_posSemidef_of_foldSum_le`). All class 1.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton

set_option linter.unusedSectionVars false

variable {d q r : ℕ}

/-- **Grid data of `sec:pc-verify`** for a Part 3 model `M`: mesh, the spectral densities `f_{ϑ₀+Δₙu,η}` and their
`ϑ_a`-derivatives, the `ω`-gradients of the derivatives at `ϑ₀`, the envelope exponents and constants, and the atoms
of `P3Grid` not read by the links proved here. -/
structure P3GridData (M : P3Model q r) (d : ℕ) where
  h : ℕ → ℝ
  dens : ℕ → P3Vec q → P3Vec r → (Fin d → ℝ) → ℝ
  ddens : ℕ → P3Vec q → P3Vec r → Fin q → (Fin d → ℝ) → ℝ
  gω : P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ
  γ : Fin q → ℝ
  s : ℝ
  A : ℝ
  cD : ℝ
  hd : 1 ≤ d
  hγ : ∀ a, 0 ≤ γ a
  hγA : ∀ a, γ a ≤ A
  hh : ∀ n, 0 < h n
  hh1 : ∀ n, h n ≤ 1
  cD_pos : 0 < cD
  /-- the density at `ϑ₀` does not depend on `n` (`u = 0`) -/
  dens_zero : ∀ n η, dens n 0 η = dens 0 0 η
  ddens_zero : ∀ n η a, ddens n 0 η a = ddens 0 0 η a
  AssABunif : Prop
  AssH : Set (P3Vec r) → Prop
  AssH2 : Prop
  bandK : Prop
  AssKiii : Prop

namespace P3GridData

variable {M : P3Model q r} (G : P3GridData M d)

/-- `f = f_{ϑ₀,η₀}`. -/
noncomputable def f : (Fin d → ℝ) → ℝ := G.dens 0 0 M.η0

/-- `g_a = ∂_{ϑ_a}f_{ϑ,η₀}|_{ϑ₀}`. -/
noncomputable def g : Fin q → (Fin d → ℝ) → ℝ := G.ddens 0 0 M.η0

/-- The folded symbol `s_a = (∂_af_{ϑ,η})_h / (f_{ϑ,η})_h` at `ϑ = ϑ₀ + Δₙu`. -/
noncomputable def sym (n : ℕ) (u : P3Vec q) (η : P3Vec r) (a : Fin q) (ω : Fin d → ℝ) : ℝ :=
  foldSum (G.h n) (G.ddens n u η a) ω / foldSum (G.h n) (G.dens n u η) ω

/-- The densities along `u` at `η₀`, `fu n u = f_{ϑ₀+Δₙu,η₀}`. -/
noncomputable def fu (n : ℕ) (u : P3Vec q) : (Fin d → ℝ) → ℝ := G.dens n u M.η0

/-- **The concrete grid**: Whittle information `J_h(u,η)_{ab} = (c_D/2)∫_{C_h}s_as_b`, and the atoms `AssAB`, `AssC1`,
`envSys`, `symb`, `idInt` read as their concrete statements. -/
noncomputable def toGrid : P3Grid M where
  Jw n u η := Matrix.of fun a b =>
    G.cD / 2 * ∫ ω in gridCube (d := d) (G.h n) 0, G.sym n u η a ω * G.sym n u η b ω
  AssAB η := (Tendsto G.h atTop (𝓝 0) ∧ ∀ a, 2 * G.γ a ≤ d) ∧
    P3DensB (G.dens 0 0 η) (G.ddens 0 0 η) (G.gω η) G.γ G.s
  AssABunif := G.AssABunif
  AssC1 := ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (G.h n) 0, mEnv (G.h n) (G.γ a) ω ^ 2 ≤
    C * (G.cD / 2 * ∫ ω in gridCube (d := d) (G.h n) 0, G.sym n 0 M.η0 a ω * G.sym n 0 M.η0 a ω)
  envSys := ∀ a, GridEnvSys (d := d) (fun n => G.h n) (fun n => mEnv (G.h n) (G.γ a)) (fun n => M.Δ n a) G.A
  symb := P3PcSymbA G.h G.f G.g (G.gω M.η0) G.γ G.s
  idInt n u := p3RInt G.h G.fu n u
  AssH := G.AssH
  AssH2 := G.AssH2
  bandK := G.bandK
  AssKiii := G.AssKiii

lemma sym_zero (n : ℕ) (a : Fin q) : G.sym n 0 M.η0 a = p3Sym G.h G.f G.g n a := by
  funext ω
  simp only [sym, p3Sym, f, g, G.dens_zero, G.ddens_zero]

lemma Jw_zero (n : ℕ) (a b : Fin q) : G.toGrid.Jw n 0 M.η0 a b =
    G.cD / 2 * ∫ ω in gridCube (d := d) (G.h n) 0, p3Sym G.h G.f G.g n a ω * p3Sym G.h G.f G.g n b ω := by
  show G.cD / 2 * ∫ ω in gridCube (d := d) (G.h n) 0, G.sym n 0 M.η0 a ω * G.sym n 0 M.η0 b ω = _
  rw [G.sym_zero, G.sym_zero]

/-- **`P3GridEnvLink` holds for the concrete grid.** -/
theorem envLink_toGrid : P3GridEnvLink G.toGrid G.h G.f G.g (G.gω M.η0) G.γ G.s G.A where
  hd := G.hd
  hγ := G.hγ
  hγA := G.hγA
  hh := G.hh
  hh1 := G.hh1
  regime hAB := hAB.1
  dens hAB := hAB.2
  assC1 hC := by
    obtain ⟨C, hC⟩ := hC
    exact ⟨C, fun n a => by rw [G.Jw_zero n a a, ← G.sym_zero]; exact hC n a⟩
  envSys h := h
  symb h := h

/-- **`P3GridInfoLink` holds for the concrete grid**, given `s_a ∈ L²(C_h)`. -/
theorem infoLink_toGrid
    (hL2 : ∀ n a, MemLp (p3Sym G.h G.f G.g n a) 2 (volume.restrict (gridCube (d := d) (G.h n) 0))) :
    P3GridInfoLink G.toGrid G.h G.f G.g (G.gω M.η0) G.γ G.s G.A G.cD where
  cD_pos := G.cD_pos
  memL2 := hL2
  Jw_eq n a b := G.Jw_zero n a b
  envSys_conc h := h
  symb_conc h := h

/-- **`P3GridKLink` holds for the concrete grid** (with `fu n u = f_{ϑ₀+Δₙu,η₀}`). -/
theorem kLink_toGrid : P3GridKLink G.toGrid G.h G.fu where
  idInt_eq _ _ := rfl

end P3GridData

/-! ### `P3PcKSpec` for grid covariance matrices -/

section KSpec

variable {M : P3Model q r}

/-- **`lem:pc-K`, spectrum part (input E11 `P3PcKSpec`), for grid covariance matrices.** Let `Σₙ(u) = Σ[f_{n,u}]` be
the covariance matrix `(∫ f_{n,u}(ω) cos B(ω, tᵢ - tⱼ) dω)ᵢⱼ` of a design `tₙ` on the grid of mesh `hₙ ∈ (0,1]`
(`B((2π/hₙ)k, tᵢ) ∈ 2πℤ`), with measurable densities. If, under Assumptions A–B uniform, the unfolded bounds
`c(1+|ω|)^{-s} ≤ f_{n,u}, f_{n,0} ≤ C(1+|ω|)^{-s}`, `s > d`, hold for `u ∈ Uₙ` (eventually), then `c'Σ₀ ≤ Σ_u ≤ C'Σ₀`
on `Uₙ` (`fold_ratio_bounds` and `covMat_posSemidef_of_foldSum_le`). -/
theorem p3PcKSpec_of_dens (G : P3Grid M) (Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (U : ℕ → Set (P3Vec q)) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) (t : ∀ n, Fin (M.N n) → Fin d → ℝ)
    (hB : ∀ n i (k : Fin d → ℤ), ∃ m : ℤ, B ((2 * π / h n) • intVec k) (t n i) = m * (2 * π))
    (fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ) (hmeas : ∀ n u, Measurable (fu n u))
    (hSig : ∀ n u, Sig n u = covMat volume B (t n) (fu n u))
    (hdens : G.AssABunif → ∃ c C s : ℝ, 0 < c ∧ (d : ℝ) < s ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ ω,
      (c * (1 + ‖ω‖) ^ (-s) ≤ fu n u ω ∧ fu n u ω ≤ C * (1 + ‖ω‖) ^ (-s)) ∧
      (c * (1 + ‖ω‖) ^ (-s) ≤ fu n 0 ω ∧ fu n 0 ω ≤ C * (1 + ‖ω‖) ^ (-s))) :
    P3PcKSpec G Sig U := by
  intro hAB
  obtain ⟨c, C, s, hc, hs, hev⟩ := hdens hAB
  set K := max (foldOneConst C s d) 1
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨c / K, K / c, div_pos hc hK, ?_⟩
  filter_upwards [hev] with n hn u hu x
  have hlo := fun ω => (hn u hu ω).1.1
  have hhi := fun ω => (hn u hu ω).1.2
  have hlo0 := fun ω => (hn u hu ω).2.1
  have hhi0 := fun ω => (hn u hu ω).2.2
  have hpos : ∀ {g : (Fin d → ℝ) → ℝ}, (∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ g ω) → ∀ ω, 0 ≤ g ω :=
    fun hg ω => le_trans (by positivity) (hg ω)
  have hint : ∀ {g : (Fin d → ℝ) → ℝ}, Measurable g → (∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ g ω) →
      (∀ ω, g ω ≤ C * (1 + ‖ω‖) ^ (-s)) → Integrable g := fun hm hg hg' =>
    ((integrable_one_add_norm (μ := volume) (E := Fin d → ℝ) (r := s)
      (by rwa [Module.finrank_fin_fun])).const_mul C).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hpos hg ω)]; exact hg' ω)
  -- the folded ratio bounds: `g_{1,h} ≤ (K/c) g_{2,h}` for `(g₁,g₂) = (f_u,f_0), (f_0,f_u)`
  have hratio : ∀ (g₁ g₂ : (Fin d → ℝ) → ℝ), (∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ g₁ ω) →
      (∀ ω, g₁ ω ≤ C * (1 + ‖ω‖) ^ (-s)) → (∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ g₂ ω) →
      (∀ ω, g₂ ω ≤ C * (1 + ‖ω‖) ^ (-s)) → ∀ ω, foldSum (h n) g₁ ω ≤ K / c * foldSum (h n) g₂ ω :=
    fun g₁ g₂ h1 h1' h2 h2' ω => by
      obtain ⟨-, u1⟩ := fold_one hc h1 h1' hs (hh n) (hh1 n) ω
      obtain ⟨l2, -⟩ := fold_one hc h2 h2' hs (hh n) (hh1 n) ω
      have hm := (mEnv_pos (h n) s ω).le
      have e1 : foldOneConst C s d * mEnv (h n) s ω ≤ K * mEnv (h n) s ω :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hm
      have e2 : K * mEnv (h n) s ω ≤ K / c * foldSum (h n) g₂ ω := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc, mul_comm (mEnv _ _ _) c]
        exact mul_le_mul_of_nonneg_left l2 hK.le
      linarith
  have hPSD : ∀ (g₁ g₂ : (Fin d → ℝ) → ℝ), Measurable g₁ → Measurable g₂ →
      (∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ g₁ ω) → (∀ ω, g₁ ω ≤ C * (1 + ‖ω‖) ^ (-s)) →
      (∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ g₂ ω) → (∀ ω, g₂ ω ≤ C * (1 + ‖ω‖) ^ (-s)) →
      x ⬝ᵥ (covMat volume B (t n) g₁ *ᵥ x) ≤ K / c * (x ⬝ᵥ (covMat volume B (t n) g₂ *ᵥ x)) :=
    fun g₁ g₂ m1 m2 h1 h1' h2 h2' => by
      have hP := (covMat_posSemidef_of_foldSum_le B (t n) (hh n) (div_pos hK hc).le (hB n) (hint m1 h1 h1')
        (hint m2 h2 h2') m1 m2 (hpos h1) (hpos h2)
        (summable_fold_of_le (hh n) hs (hpos h1) h1') (summable_fold_of_le (hh n) hs (hpos h2) h2')
        (hratio g₁ g₂ h1 h1' h2 h2')).dotProduct_mulVec_nonneg x
      simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hP
      linarith
  have h1 := hPSD _ _ (hmeas n u) (hmeas n 0) hlo hhi hlo0 hhi0
  have h2 := hPSD _ _ (hmeas n 0) (hmeas n u) hlo0 hhi0 hlo hhi
  rw [hSig n u, hSig n 0]
  refine ⟨?_, h1⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  have := mul_le_mul_of_nonneg_left h2 hc.le
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at this
  linarith

end KSpec

/-! ### Concrete restatements: `thm:info` and `lem:pc-K` on the concrete model and grid -/

section ConcreteThms

variable (D : P3CovData q r) (Aₜ : P3Atoms q r D.N) (G : P3GridData (D.toModel Aₜ) d)

/-- **`thm:info` on the concrete Gaussian grid model and the concrete grid**: `Δ(I - J)Δ → 0`, with the links
`P3IsCovAt`, `P3GridEnvLink`, `P3GridInfoLink` proved (`isCovAt_toModel`, `envLink_toGrid`, `infoLink_toGrid`); the
named input `P3PcInfoInput` (`lem:pc-facts`(i)–(ii), `lem:pc-lower`) and the statement's assumptions remain. -/
theorem P3_thm_info_concrete
    (hL2 : ∀ n a, MemLp (p3Sym G.h G.f G.g n a) 2 (volume.restrict (gridCube (d := d) (G.h n) 0)))
    (hin : (∀ a, GridEnvSys (d := d) (fun n => G.h n) (fun n => mEnv (G.h n) (G.γ a)) (fun n => (D.toModel Aₜ).Δ n a) G.A) →
      P3PcSymbA G.h G.f G.g (G.gω (D.toModel Aₜ).η0) G.γ G.s →
      P3PcInfoInput G.h G.f G.g G.γ (D.toModel Aₜ).Δ (N := (D.toModel Aₜ).N) (fun n u => D.Sig n u D.η0)
        (fun n a => D.dSig n D.η0 a) G.cD)
    (hnorm : G.toGrid.normJ) (hA : G.toGrid.AssAB (D.toModel Aₜ).η0) (hC1 : G.toGrid.AssC1) :
    Tendsto (fun n => P3norm ((D.toModel Aₜ).Δ n)
      ((D.toModel Aₜ).Info n 0 (D.toModel Aₜ).η0 - G.toGrid.Jw n 0 (D.toModel Aₜ).η0)) atTop (𝓝 0) := by
  have hc := D.isCovAt_toModel Aₜ
  have L := G.envLink_toGrid
  have LI := G.infoLink_toGrid hL2
  exact P3_thm_info_paper_info hc L LI hin hnorm hA hC1

/-- **`lem:pc-K` on the concrete model and grid**: Assumption D on `Uₙ` gives (K) on `Uₙ` (`HypPcK`), with the links
`P3IsCovAt`, `P3GridKLink` proved and the input `P3PcKSpec` discharged (`p3PcKSpec_of_dens`) for grid covariance
matrices `Σₙ(u,η₀) = Σ[f_{ϑ₀+Δₙu,η₀}]` under the unfolded density bounds; the named input `P3PcKLower`
(`lem:pc-lower`) remains. -/
theorem hypPcK_concrete (U : ℕ → Set (P3Vec q))
    (B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) (t : ∀ n, Fin (D.N n) → Fin d → ℝ)
    (hB : ∀ n i (k : Fin d → ℤ), ∃ m : ℤ, B ((2 * π / G.h n) • intVec k) (t n i) = m * (2 * π))
    (hmeas : ∀ n u, Measurable (G.fu n u))
    (hSig : ∀ n u, D.Sig n u D.η0 = covMat volume B (t n) (G.fu n u))
    (hdens : G.AssABunif → ∃ c C s : ℝ, 0 < c ∧ (d : ℝ) < s ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ ω,
      (c * (1 + ‖ω‖) ^ (-s) ≤ G.fu n u ω ∧ G.fu n u ω ≤ C * (1 + ‖ω‖) ^ (-s)) ∧
      (c * (1 + ‖ω‖) ^ (-s) ≤ G.fu n 0 ω ∧ G.fu n 0 ω ≤ C * (1 + ‖ω‖) ^ (-s)))
    (hlow : P3PcKLower G.toGrid G.h G.fu (fun n u => D.Sig n u D.η0) U) :
    G.toGrid.HypPcK U :=
  hypPcK_of_link (D.isCovAt_toModel Aₜ) G.kLink_toGrid U hlow
    (p3PcKSpec_of_dens G.toGrid (fun n u => D.Sig n u D.η0) U G.h G.hh G.hh1 B t hB G.fu hmeas hSig hdens)

end ConcreteThms

end MLEJets.Bridge

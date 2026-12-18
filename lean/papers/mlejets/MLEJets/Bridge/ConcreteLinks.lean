import MLEJets.Bridge.ComposePart1
import GaussianLean.Densities.WhitenedLikelihood
import GaussianLean.GaussianMeasures.KLComparison

/-!
# The structural links discharged: `thm:lk-main`, `cor:lk-near`, `thm:semipar` on the concrete Gaussian experiment

The `_paper` theorems of `MLEJets.Bridge.ComposePart1` (`likThm_of_paperHyps`, `mle_near_far_paper`, `semipar_paper`)
take, besides the paper's hypotheses, four **structural links**: `IsCovExper X C` (the skeleton experiment `X` is the
Gaussian model `N(0,Σₙ(u,η))` of the covariance data `C`), `PaperHyp0 C F V` (the finite representation `F` whitens
`Σ`, `Σ'` is the derivative of `Σ`, and the local hypotheses hold at `η₀`), `RepMatches X R C F` and
`AllMatches X R C F` (the skeleton's opaque representation atoms `R` mean the matrix forms for `F`). Here they are
removed:

* `IsCovExper` by **restatement** on the concrete experiment `C.toExper` (laws `N(0,Σₙ(u,η))`, the Gaussian
  log-likelihood ratio, score and information; `CovData.isCovExper_toExper`).
* `RepMatches`, `AllMatches` by **construction**: `FinRep.toRep F C 𝒰 H` is a skeleton representation built from
  `F` whose pointwise atoms *are* the matrix forms ((F1) spectrum, `σ(∂_{u_a}R)` of (F2), Bessel bound (F3), (E),
  the Gaussian divergence `klM` of (K)), and whose remaining atoms (`N1pt`, `N2pt`, `Bpt`: the (N) bounds and (B),
  which in finite form are statements on sets, not at points) and measure-level data (`μ = 0`, `M = 0`: (F4), (F5) are
  carried by `F`) are fixed by the sets `𝒰ₙ × H` of the statement. Both links are proved for this construction
  (`repMatches_toRep`, `allMatches_toRep`), and the skeleton's hypotheses `AllHyp` follow from the paper's
  hypotheses in finite form (`allHyp_toRep`).
* `PaperHyp0` is the paper's own setting and local hypotheses at the truth (`sec:lk-setting`, `sec:lk-hyp`): `Σ` has
  the representation `Σ₀^{-1/2}Σ_{u,η}Σ₀^{-1/2} = I + Φᵀdiag(r_{u,η})Φ`, `Σ'` is the derivative of `Σ`, and (F2)–(F4),
  (E) at `η₀`; it is kept as such, inside `FinHyps`.

`FinHyps C F V U 𝒰 H` bundles the paper's hypotheses (F1)–(F5), (E), (N), (K), (B) on `Uₙ`, `𝒰ₙ × H` in finite
matrix form for `F`; the sets (P) are `HypP`. The concrete theorems (`likThm_concrete`, `mle_near_far_concrete`,
`semipar_concrete`) take only these and the statement's own assumptions; their conclusions are about `C.toExper`
and do not mention the skeleton representation. All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-! ### The Gaussian divergence `𝒦ₙ` is Mathlib's Kullback–Leibler divergence -/

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- **`𝒦ₙ(u,η₀)` is the Kullback–Leibler divergence** of the concrete laws:
`KL(N(0,Σₙ(0,η₀)) ‖ N(0,Σₙ(u,η₀))) = C.klM n u η₀ = ½(log det(I+E) - tr(E(I+E)⁻¹))`. Proof: with `E = V diag(λ) Vᵀ`
(`real_spectral`) and `B = Vᵀ Σ₀^{-1/2}`, `BΣ₀Bᵀ = I` and `BΣₙ(u,η₀)Bᵀ = diag(1+λ)`; then
`klDiv_multivariateGaussian_reverse` and `klPart_eq_sum_phi`. -/
theorem CovData.toReal_klDiv_eq_klM (C : CovData m q N) (n : ℕ) (u : Fin q → ℝ) :
    (InformationTheory.klDiv (multivariateGaussian 0 (C.Sig n 0 C.η₀))
      (multivariateGaussian 0 (C.Sig n u C.η₀))).toReal = C.klM n u C.η₀ := by
  have hP : (1 + C.Ef n u C.η₀).PosDef := C.posDef_one_add_Ew n C.η₀ u
  have hE : (C.Ef n u C.η₀).IsHermitian := by
    have h := hP.isHermitian
    have e : C.Ef n u C.η₀ = (1 + C.Ef n u C.η₀) - 1 := by abel
    rw [e]; exact h.sub isHermitian_one
  have hpos : ∀ i, 0 < 1 + hE.eigenvalues i := one_add_eigenvalues_pos hE hP
  obtain ⟨hEq, hVV⟩ := real_spectral _ hE
  set V : Matrix (Fin (m n)) (Fin (m n)) ℝ := (hE.eigenvectorUnitary : Matrix (Fin (m n)) (Fin (m n)) ℝ)
  set W := C.wh n C.η₀
  set B := Vᵀ * W
  have hcj : ∀ S : Matrix (Fin (m n)) (Fin (m n)) ℝ, B * S * Bᵀ = Vᵀ * (W * S * Wᵀ) * V := fun S => by
    simp only [B, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hB0 : B * C.Sig n 0 C.η₀ * Bᵀ = 1 := by
    rw [hcj, C.wh_whiten, Matrix.mul_one, hVV]
  have hB1 : B * C.Sig n u C.η₀ * Bᵀ = diagonal (fun i => 1 + hE.eigenvalues i) := by
    have h1 : W * C.Sig n u C.η₀ * Wᵀ = 1 + C.Ef n u C.η₀ := by simp [W, CovData.Ef]
    have h2 : Vᵀ * (V * diagonal (fun i => hE.eigenvalues i) * Vᵀ) * V =
        (Vᵀ * V) * diagonal (fun i => hE.eigenvalues i) * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
    rw [hcj, h1]
    conv_lhs => rw [hEq]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hVV, h2, hVV, Matrix.one_mul, Matrix.mul_one]
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  have hBu : IsUnit B := by
    refine (Matrix.isUnit_iff_isUnit_det B).2 ?_
    rw [det_mul]
    refine IsUnit.mul ?_ (C.isUnit_det_wh n C.η₀)
    have h := congrArg det hVV
    rw [det_mul, det_one] at h
    exact isUnit_iff_ne_zero.2 fun h0 => by rw [h0, zero_mul] at h; exact zero_ne_one h
  rw [klDiv_multivariateGaussian_reverse _ _ B (C.Sig_pd n 0 C.η₀) (C.Sig_pd n u C.η₀) hBu _ hpos hB0 hB1,
    CovData.klM_eq_klPart, klPart_eq_sum_phi hE hpos]
  rfl

/-! ### The skeleton representation of a finite representation -/

/-- **The skeleton representation built from `F`** (for the covariance data `C` and the sets `𝒰ₙ × H`): `μ = 0`,
`M = 0`, `w' = 0` (the measure-level (F3)–(F5) are carried by `F`); (F1) at a point is the spectrum of
`I + Φᵀdiag(r_{u,η})Φ` in `[c, C]`; `σ(∂_{u_a}R_{u,η}) = ‖diag(∂_{u_a}r_{u,η})Φ‖`; (F3) at `n` is the Bessel bound
for `F`; (E) at a point is `F.Ept`; `KL(P₀ ‖ P_{u,η₀})` (both `kl₁`, `kl₂`) is the Gaussian divergence `C.klM`; the
(N) atoms and (B) are membership in `𝒰ₙ × H`, resp. `H` (their finite forms are hypotheses on these sets). -/
noncomputable def FinRep.toRep (F : FinRep q N m) (C : CovData m q N) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) :
    Rep q N 0 where
  μ _ := 0
  M _ _ _ := 0
  w' _ := 0
  F1pt c C' n u η := ∀ i : Fin (m n),
    c ≤ 1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i ∧
      1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i ≤ C'
  sigDR n a u η := sig (F.Φ n) (F.dr n a u η)
  Bessel n := ∀ g : Fin (F.K n) → ℝ,
    ((diagonal g * F.Φ n)ᵀ * (diagonal g * F.Φ n)).trace ≤ ∑ j, g j ^ 2 * F.μ n j ∧
    (symMat (F.Φ n) (fun j => |g j|)).trace ≤ ∑ j, |g j| * F.μ n j
  Ept := F.Ept
  N1pt _ n u η := u ∈ 𝒰 n ∧ η ∈ H
  N2pt _ n u η := u ∈ 𝒰 n ∧ η ∈ H
  Bpt η := η ∈ H
  kl₁ n u := C.klM n u C.η₀
  kl₂ n u := C.klM n u C.η₀

/-- **The paper's hypotheses in finite matrix form** on `Uₙ`, `𝒰ₙ × H` (`sec:lk-hyp`), for the covariance data `C`
and its finite representation `F`:
* `h0`: the setting and the local hypotheses at `η₀` (`PaperHyp0`: whitening, `Σ'` the derivative, (F2)–(F4), (E));
* `f1`: (F1), the spectrum of `I + E_{u,η}` in `[c₁, C₁]` on `𝒰ₙ × H`;
* `f2`: (F2) on `H`;
* `eig`: (F4), eigenvalue part: the eigenvalues of `Γₙ` in `[c, C]`;
* `nuis`: (F5) with reference weight `lam`, the nuisance envelope `w` (`HW`), the first-order bounds of (N) on
  `𝒰ₙ × H` (`HN1on`) and along the segments `[η₀, η]`, `η ∈ H` (`HN1seg`), the mixed and second-order bounds of (N)
  (`HNmixOn`, `HN2on`) for a field `Lη = ∂_η r`;
* `hE`, `c2`: (E) on `𝒰ₙ × H`, with `r` jointly `C²` in `(u,η)` (`HC2on`);
* `K`: (K), `KL(P₀ ‖ P_{u,η₀}) ≥ c‖u‖² - C` on `Uₙ` (Mathlib's `klDiv` of the laws `N(0,Σₙ(·,η₀))`);
* `B`: (B) at every `η ∈ H`: a representation `F'` whitened at `η` with the local hypotheses and continuous second
  `u`-derivatives of its symbols on balls. -/
structure FinHyps (C : CovData m q N) (F : FinRep q N m) (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop where
  h0 : PaperHyp0 C F V
  f1 : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ F.SpecOn 𝒰 H c₁ C₁
  f2 : F.HF2 H
  eig : EigBdd (fun n => C.info n C.η₀)
  nuis : ∃ (lam : ∀ n, Fin (F.K n) → ℝ) (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ)
      (Lη : ∀ n, (Fin q → ℝ) → N → Fin (F.K n) → N →L[ℝ] ℝ),
    F.HF5 lam C₀ d' ∧ F.HW w lam ∧ F.HN1on w 𝒰 H ∧ (∀ η ∈ H, F.HN1seg w η) ∧ F.HNmixOn w 𝒰 H Lη ∧
      F.HN2on w 𝒰 H Lη
  hE : F.HE 𝒰 H
  c2 : F.HC2on 𝒰 H
  K : ∃ c C' : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - C' ≤
    (InformationTheory.klDiv (multivariateGaussian 0 (C.Sig n 0 C.η₀))
      (multivariateGaussian 0 (C.Sig n u C.η₀))).toReal
  B : ∀ η ∈ H, ∃ (F' : FinRep q N m) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ),
    F'.η₀ = η ∧ F'.WhitensCov C.Sig V' ∧ F'.LocalM ∧
      ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a j, ContinuousOn (fun u => F'.D2r n a u F'.η₀ j) (Metric.closedBall 0 T)

/-! ### Monotonicity of the finite forms in the sets -/

namespace FinRep

variable (F : FinRep q N m)

/-- `𝒰'ₙ × H'` lies in `𝒰ₙ × H` pointwise, for all large `n`. -/
def SetsSub (𝒰' : ℕ → Set (Fin q → ℝ)) (H' : Set N) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop :=
  ∀ᶠ n in atTop, ∀ u ∈ 𝒰' n, ∀ η ∈ H', u ∈ 𝒰 n ∧ η ∈ H

variable {F} {𝒰' 𝒰 : ℕ → Set (Fin q → ℝ)} {H' H : Set N}

lemma HN1on.mono {w : ℝ → ℝ} (h : F.HN1on w 𝒰 H) (hs : SetsSub 𝒰' H' 𝒰 H) : F.HN1on w 𝒰' H' := by
  obtain ⟨Cn, hev⟩ := h
  refine ⟨Cn, ?_⟩
  filter_upwards [hev, hs] with n hn hsn u hu j
  rcases H'.eq_empty_or_nonempty with he | ⟨η₁, hη₁⟩
  · exact ⟨0, fun η hη => by simp [he] at hη⟩
  · obtain ⟨L, hL⟩ := hn u (hsn u hu η₁ hη₁).1 j
    have hH : H' ⊆ H := fun η hη => (hsn u hu η hη).2
    exact ⟨L, fun η hη => ⟨((hL η (hH hη)).1).mono hH, (hL η (hH hη)).2⟩⟩

lemma HC2on.mono (h : F.HC2on 𝒰 H) (hs : SetsSub 𝒰' H' 𝒰 H) : F.HC2on 𝒰' H' := by
  filter_upwards [h, hs] with n hn hsn j
  obtain ⟨Dj, D2j, h1, h2, h3, h4⟩ := hn j
  have hsub : 𝒰' n ×ˢ H' ⊆ 𝒰 n ×ˢ H := fun x hx => hsn x.1 hx.1 x.2 hx.2
  exact ⟨Dj, D2j, fun x hx => (h1 x (hsub hx)).mono hsub, fun x hx => (h2 x (hsub hx)).mono hsub,
    h3.mono hsub, fun a => (h4 a).mono hsub⟩

lemma HNmixOn.mono {w : ℝ → ℝ} {Lη : ∀ n, (Fin q → ℝ) → N → Fin (F.K n) → N →L[ℝ] ℝ}
    (h : F.HNmixOn w 𝒰 H Lη) (hs : SetsSub 𝒰' H' 𝒰 H) : F.HNmixOn w 𝒰' H' Lη := by
  filter_upwards [h, hs] with n hn hsn u hu η hη j
  have hH : H' ⊆ H := fun η' hη' => (hsn u hu η' hη').2
  have hU : 𝒰' n ⊆ 𝒰 n := fun u' hu' => (hsn u' hu' η hη).1
  obtain ⟨h1, Lm, h2, h3⟩ := hn u (hU hu) η (hH hη) j
  exact ⟨h1.mono hH, Lm, h2.mono hU, h3⟩

lemma HN2on.mono {w : ℝ → ℝ} {Lη : ∀ n, (Fin q → ℝ) → N → Fin (F.K n) → N →L[ℝ] ℝ}
    (h : F.HN2on w 𝒰 H Lη) (hs : SetsSub 𝒰' H' 𝒰 H) : F.HN2on w 𝒰' H' Lη := by
  obtain ⟨Cn, hev⟩ := h
  refine ⟨Cn, ?_⟩
  filter_upwards [hev, hs] with n hn hsn u hu η hη j
  have hH : H' ⊆ H := fun η' hη' => (hsn u hu η' hη').2
  obtain ⟨L2, h1, h2⟩ := hn u (hsn u hu η hη).1 η (hH hη) j
  exact ⟨L2, h1.mono hH, h2⟩

end FinRep

/-! ### The links hold for the construction -/

section Links

variable {C : CovData m q N} {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- The (N) atoms of `F.toRep C 𝒰 H` on `𝒰'ₙ × H'` place `𝒰'ₙ × H'` inside `𝒰ₙ × H`. -/
lemma setsSub_of_HN1 {𝒰' : ℕ → Set (Fin q → ℝ)} {H' : Set N} (h : HN1 (F.toRep C 𝒰 H) 𝒰' H') :
    FinRep.SetsSub 𝒰' H' 𝒰 H := by
  obtain ⟨_, hev⟩ := h
  exact hev

/-- **`RepMatches` holds for the construction**, under the paper's hypotheses in finite form. -/
theorem repMatches_toRep (h : FinHyps C F V U 𝒰 H) (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ 𝒰 n) :
    RepMatches C.toExper (F.toRep C 𝒰 H) C F where
  sigDR_eq _ _ _ _ := rfl
  bessel _ hn := hn
  hf4 _ := h.h0.loc.2.2.1
  ept _ _ _ hE := hE
  f1 _ _ _ _ hn := hn
  nuis η _ hN := by
    obtain ⟨lam, w, C₀, d', Lη, h5, hW, -, hseg, -⟩ := h.nuis
    obtain ⟨_, hev⟩ := hN
    obtain ⟨n, hn⟩ := hev.exists
    exact ⟨lam, w, C₀, d', h5, hW, hseg η (hn 0 rfl η (right_mem_segment ℝ _ _)).2⟩
  bpt η hη := by
    refine ⟨?_, h.B η hη⟩
    filter_upwards [h.hE, hball 0] with n hn hb
    exact hn 0 (hb (Metric.mem_closedBall_self le_rfl)) η hη

/-- **`AllMatches` holds for the construction**, under the paper's hypotheses in finite form. -/
theorem allMatches_toRep (h : FinHyps C F V U 𝒰 H) : AllMatches C.toExper (F.toRep C 𝒰 H) C F where
  f1 _ _ _ _ _ hn := hn
  kl₂_eq _ _ := rfl
  nuis 𝒰' H' _ hN := by
    obtain ⟨lam, w, C₀, d', Lη, h5, hW, hN1, -⟩ := h.nuis
    exact ⟨lam, w, C₀, d', h5, hW, hN1.mono (setsSub_of_HN1 hN)⟩
  reg 𝒰' H' _ hE hN _ := by
    obtain ⟨lam, w, C₀, d', Lη, h5, hW, hN1, -, hmix, hN2⟩ := h.nuis
    have hs := setsSub_of_HN1 hN
    exact ⟨lam, w, C₀, d', Lη, h5, hW, hN1.mono hs, hE, h.c2.mono hs, hmix.mono hs, hN2.mono hs⟩

/-- **The skeleton's hypotheses `AllHyp` for the construction**, from the sets (P) and the paper's hypotheses in
finite form. -/
theorem allHyp_toRep {H₁ : Set N} (hP : HypP U 𝒰 H H₁ C.η₀) (h : FinHyps C F V U 𝒰 H) :
    AllHyp C.toExper (F.toRep C 𝒰 H) U 𝒰 H H₁ := by
  obtain ⟨c₁, C₁, hc₁, hF1⟩ := h.f1
  obtain ⟨c, C', hc, hK⟩ := h.K
  refine ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, h.f2, h.h0.loc.2.1, ⟨h.eig, fun _ _ _ => le_rfl, ⟨0, ?_⟩, fun _ => ?_,
    fun _ _ ε hε => Eventually.of_forall fun _ _ _ => hε.le⟩, ⟨0, fun _ _ _ _ _ => ⟨fun _ _ => ?_, ?_⟩⟩,
    h.hE, ⟨0, Eventually.of_forall fun _ _ hu _ hη => ⟨hu, hη⟩⟩,
    ⟨0, Eventually.of_forall fun _ _ hu _ hη => ⟨hu, hη⟩⟩,
    ⟨c, C', hc, hK.mono fun n hn u hu => by
      have e := C.toReal_klDiv_eq_klM n u
      exact ⟨by show _ ≤ C.klM n u C.η₀; rw [← e]; exact hn u hu,
        by show _ ≤ C.klM n u C.η₀; rw [← e]; exact hn u hu⟩⟩, fun _ hη => hη⟩
  all_goals first
    | exact Eventually.of_forall fun _ _ => by simp [FinRep.toRep]
    | simp [FinRep.toRep]

end Links

/-! ### The concrete theorems -/

section Concrete

variable [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
  {C : CovData m q N} {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **`thm:lk-main` (a)–(d), (f) on the concrete Gaussian experiment** `P_{u,η} = N(0,Σₙ(u,η))` (`C.toExper`), from
the paper's hypotheses only: the sets (P) (`HypP U 𝒰 H H₁`) and (F1)–(F5), (E), (N), (K), (B) on `Uₙ`, `𝒰ₙ × H` in
finite form (`FinHyps`). Conclusions: (a) LAN at `η₀`, the exact score moments, the score CLT and the Hájek–Le Cam
bound; (c1)–(c4) at every `η ∈ H`; (b) the one-step estimator and (c5) for `η*, η ∈ H`; (d1) for every admissible
`D` and every maximizer of `Lₙ + Dₙ` over `Uₙ × H₁`; (f) Bernstein–von Mises over `Uₙ × H₁`, and its last statement
(`Uₙ` the near region of any `U'ₙ ⊇ Uₙ`). Proof: `likThm_of_paperHyps` for the skeleton representation
`F.toRep C 𝒰 H`, with `IsCovExper`, `RepMatches`, `AllMatches` and `AllHyp` proved. -/
theorem likThm_concrete {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hP : HypP U 𝒰 H H₁ C.η₀)
    (h : FinHyps C F V U 𝒰 H) :
    let X := C.toExper
    (LANAt X X.η₀ ∧ ScoreMoments X ∧ ScoreCLT X ∧ LamAt X X.η₀) ∧
    (∀ η ∈ H, (∀ i j, Tendsto (fun n => X.Γ n η i j - X.Γ n X.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb X X.η₀) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖) ∧ MutContig (Pb X X.η₀) (Pb X η) ∧
      LANAt X η ∧ ConvP (Pb X η) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖)) ∧
    (∀ ηs ∈ H, ∀ η ∈ H,
      (∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ, BddP (Pb X X.η₀) (fun n ω => ‖T n ω‖) →
        ∀ Ihat : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Matrix (Fin q) (Fin q) ℝ,
        (∀ i j, ConvP (Pb X X.η₀) (fun n ω => Ihat n ω i j - X.I n (T n ω) ηs i j)) →
        ExpandsUnder X (oneStepEst X.sc Ihat T ηs) η η) ∧
      ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ,
        ExpandsUnder X T ηs ηs → ExpandsUnder X T η η ∧ AttainsAt X T η) ∧
    (∀ D : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D U H → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel (fun n u η ω => X.L n u η ω + D n u η) (Pb X X.η₀) U H₁ S →
      ConvP (Pb X X.η₀) (fun n ω => ‖(S n ω).1 - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n X.η₀ ω‖)) ∧
    BvMAt X U H₁ ∧
    (∀ (U' : ℕ → Set (Fin q → ℝ)) (t logdet : ℕ → ℝ), (∀ n, U n ⊆ U' n) →
      Tendsto (fun n => Pb X X.η₀ n {ω | ∃ u ∈ U' n \ U n, ∃ η ∈ H₁, -t n ≤ X.L n u η ω}) atTop (𝓝 0) →
      Tendsto (fun n => t n + logdet n) atTop atTop →
      (∀ n, MeasurableSet (U' n)) → (∀ n, MeasurableSet (U n)) →
      (∃ C : ℝ, ∀ᶠ n in atTop, volume (U' n) ≤ ENNReal.ofReal (C * Real.exp (-logdet n))) → BvMAtTV X U' H₁) := by
  intro X
  have hAll := allHyp_toRep hP h
  have hX := C.isCovExper_toExper
  have hC0 : HypC X (F.toRep C 𝒰 H) X.η₀ := hAll.hypC hP.2.2.2.2.2.2.1
  have hL : LikThm X (F.toRep C 𝒰 H) (⟨True, fun _ => True, fun _ _ => True⟩ : Opq _ q N) :=
    likThm_of_paperHyps hX h.h0 (repMatches_toRep h hP.2.1) (allMatches_toRep h) hC0
  have hloc := hC0.1
  have ha := hL.a hloc
  refine ⟨⟨ha.1, ha.2.1, ha.2.2, hL.a_lam hloc⟩, fun η hη => ?_, fun ηs hηs η hη => ?_, fun D hD S hS =>
    hL.d1 U 𝒰 H H₁ hAll D hD S hS, hL.f U 𝒰 H H₁ hAll, fun U' t logdet hsub hfar ht hm hm' hvol =>
    hL.f_far U' U 𝒰 H H₁ t logdet hAll hsub hfar ht hm hm' hvol⟩
  · have hc := hAll.hypC hη
    exact ⟨hL.c1 η hc, hL.c2 η hc, hL.c3 η hc, hL.c4 η hc⟩
  · exact ⟨hL.b ηs η (hAll.hypC hηs) (hAll.hypC hη), hL.c5 ηs η (hAll.hypC hηs) (hAll.hypC hη)⟩

/-- **`cor:lk-near` / `prop:qumle` on the concrete Gaussian experiment**, from the paper's hypotheses only: the sets
(P) and (F1)–(K), (B) on the near region `Uₙ^near`, `𝒰ₙ × H` in finite form, `Uₙ^near ⊆ Uₙ`, the far-region bound
`P₀(∃ (u,η) ∈ (Uₙ \ Uₙ^near) × H₁, Lₙ(u,η) ≥ -M) → 0` for every `M`, and `η₁ ∈ H₁`: every maximizer over
`Uₙ × H₁` satisfies `û = Γₙ⁻¹Zₙ + o_P(1)`. (`mle_near_far_paper` with the links proved.) -/
theorem mle_near_far_concrete {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}
    (hP : HypP Unear 𝒰 H H₁ C.η₀) (h : FinHyps C F V Unear 𝒰 H) (hsub : ∀ n, Unear n ⊆ U n)
    (hfar : ∀ M : ℝ, Tendsto (fun n => Pb C.toExper C.η₀ n
      {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -M ≤ C.toExper.L n u η ω}) atTop (𝓝 0))
    {η₁ : N} (hη₁ : η₁ ∈ H₁)
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N} (hS : MaxSel C.toExper.L (Pb C.toExper C.η₀) U H₁ S) :
    ConvP (Pb C.toExper C.η₀)
      (fun n ω => ‖(S n ω).1 - (C.toExper.Γ n C.η₀)⁻¹ *ᵥ C.toExper.Z n C.η₀ ω‖) :=
  mle_near_far_paper C.isCovExper_toExper h.h0 (repMatches_toRep h hP.2.1) (allMatches_toRep h)
    (allHyp_toRep hP h) hsub hfar hη₁ hS

/-- **`thm:semipar` on the concrete Gaussian (augmented) experiment**, from the paper's hypotheses only: the
augmented truth `(η₀, 1)`, the sets (P) for `H`, `Uₙ`, `𝒰ₙ` (`H` compact convex, `η₀, η* ∈ H`, `H × [0,1]` with
nonempty relative interior), and (F1)–(K), (B) of the augmented family on `Uₙ`, `𝒰ₙ × (H × [0,1])` in finite form.
Conclusions as in `semipar_paper`. -/
theorem semipar_concrete {C : CovData m q (N × ℝ)} {F : FinRep q (N × ℝ) m}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {H : Set N} {η₀ ηs : N}
    (hE₀ : C.η₀ = (η₀, 1)) (hH : IsCompact H) (hHc : Convex ℝ H) (hη₀ : η₀ ∈ H)
    (hηs : ηs ∈ H) (hint : (intrinsicInterior ℝ (H ×ˢ Icc (0 : ℝ) 1)).Nonempty)
    {U 𝒰 : ℕ → Set (Fin q → ℝ)}
    (hUsets : (∀ n, Convex ℝ (𝒰 n)) ∧ (∀ T, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ 𝒰 n) ∧
      (∀ T, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ U n) ∧ (∀ᶠ n in atTop, cubeHull (U n) ⊆ 𝒰 n))
    (h : FinHyps C F V U 𝒰 (H ×ˢ Icc 0 1)) :
    let E := C.toExper
    ((∀ i j, Tendsto (fun n => E.Γ n (ηs, 0) i j - E.Γ n E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb E E.η₀) (fun n ω => ‖E.Z n (ηs, 0) ω - E.Z n E.η₀ ω‖) ∧ LANAt E E.η₀) ∧
    (∀ H₁ ∈ ({{(ηs, 0)}, H ×ˢ {0}} : Set (Set (N × ℝ))), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × (N × ℝ),
      MaxSel E.L (Pb E E.η₀) U H₁ S →
      ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖)) ∧
    (∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ, BddP (Pb E E.η₀) (fun n ω => ‖T n ω‖) →
      ∀ Ihat : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Matrix (Fin q) (Fin q) ℝ,
      (∀ i j, ConvP (Pb E E.η₀) (fun n ω => Ihat n ω i j - E.I n (T n ω) (ηs, 0) i j)) →
      ExpandsUnder E (oneStepEst E.sc Ihat T (ηs, 0)) E.η₀ E.η₀) ∧
    (∀ H₁ ∈ ({{(ηs, 0)}, H ×ˢ {0}} : Set (Set (N × ℝ))), BvMAt E U H₁) := by
  intro E
  obtain ⟨hcpt, hcvx, htruth, hslice, -, -, -⟩ := semipar_sets hH hHc hη₀ hηs
  have hP : HypP U 𝒰 (H ×ˢ Icc 0 1) {(ηs, 0)} C.η₀ :=
    ⟨hUsets.1, hUsets.2.1, hUsets.2.2.1, hUsets.2.2.2, hcpt, hcvx, hE₀ ▸ htruth, hint,
      singleton_subset_iff.2 hslice, isClosed_singleton, singleton_nonempty _⟩
  obtain ⟨-, h1, h2, h3, h4, h5, hE, hN1, hN2, hK, hB⟩ := allHyp_toRep hP h
  exact semipar_paper (d := 0) C.isCovExper_toExper h.h0 (repMatches_toRep h hUsets.2.1) (allMatches_toRep h)
    hE₀ hH hHc hη₀ hηs hint hUsets ⟨h1, h2, h3, h4, h5, hE, hN1, hN2, hK, hB⟩

end Concrete

end MLEJets.Bridge

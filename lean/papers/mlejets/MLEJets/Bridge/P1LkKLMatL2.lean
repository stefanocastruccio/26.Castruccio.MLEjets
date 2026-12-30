import MLEJets.Bridge.P1L2Mle
import MLEJets.Bridge.L2KLLower
import MLEJets.Bridge.P1ScoreMleTheta

/-!
# Part 1, `L²` route: `LkKLMat` (Step 1 of the proof of `thm:lk-main`(d)) from (K) at `η₀`

`LkKLMat X R C` (`𝒦ₙ(u,η) ≥ c‖u‖² − C₀` on `Uₙ × H` under `AllHyp`) is one of the three fields of `P1LkL2`. Here
it is derived for a Part 1 model on the `L²` route (`M.R = C.toRep …`, `kl₂ = 𝒦ₙ(·,η₀)`) by `klM_lower_of_l2` for
the square-root `L²` representation with zero envelope (`C.l2Rep Wh DrE D2rE 0`): (F1) and (K) come from `AllHyp`;
(F5) from the density bound (`l2Rep_HF5`), `HW` for `w = (1+t)^{-γ'}` (`l2Rep_HW`), `RegEnv` (zero envelope); the
bounded symbols and the first-order nuisance bound (N) on the model's `𝒰ₙ × Hs` are inputs (`hrange`, `hN1`),
transferred to `AllHyp`'s `𝒰ₙ × H` through (N) and (B) of `AllHyp`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK GaussianLean.L2Compression Matrix
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- `RegEnv` of `C.l2Rep` with zero envelope, for `w = (1+|t|)^{-γ'}`. -/
lemma P1CovData.l2Rep_regEnv0 (C : P1CovData q N d) (Wh : C.Whitening)
    (DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)) (γ' : ℝ) :
    (C.l2Rep Wh DrE D2rE 0).RegEnv (wN γ') := by
  have hρ : ∀ n, Measurable ((C.l2Rep Wh DrE D2rE 0).ρ n) := fun n =>
    show Measurable fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => ‖p.1‖ from measurable_fst.norm
  refine ⟨hρ, fun n => ?_, fun n a => aestronglyMeasurable_const, Eventually.of_forall fun n a =>
    ⟨0, fun x => le_refl _⟩⟩
  exact (((measurable_const.add (hρ n).abs).pow_const (-γ'))).aestronglyMeasurable

/-- **`LkKLMat` for a Part 1 model on the `L²` route** (see the module docstring). -/
theorem lkKLMat_P1L2 (C : P1CovData q N d) {hx : ∀ n, Function.Injective (C.x n)}
    {hpos : ∀ n u η ω, 0 < C.F n u η ω} {Wh : C.Whitening}
    {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {Δ : ℕ → Fin q → ℝ} {m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {Cs : ℝ} {𝒰s : ℕ → Set (Fin q → ℝ)}
    {Hs : Set N} {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}
    (M : Model (fun n => EuclideanSpace ℝ (Fin (C.K n))) q N d)
    (hR : M.R = C.toRep Wh DrE D2rE Δ m Cs 𝒰s Hs kl₁ kl₂) (hη : M.E.η₀ = C.η0)
    (hkl₂ : ∀ n u, kl₂ n u = (C.toCovData hx hpos DrE).klM n u C.η0)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀)
    {γ' : ℝ} (hγ' : (d : ℝ) < 2 * γ')
    (hHs : ∃ D, ∀ η ∈ Hs, ‖η - C.η0‖ ≤ D)
    (hrange : ∃ c C' : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰s n, ∀ η ∈ Hs, ∀ ω, c ≤ 1 + C.rE n u η ω ∧ 1 + C.rE n u η ω ≤ C')
    (hN1 : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰s n, ∀ x, ∃ L : N → N →L[ℝ] ℝ, ∀ η ∈ Hs,
      HasFDerivAt (fun e => (C.l2Rep Wh DrE D2rE 0).r n u e x) (L η) η ∧
        ‖L η‖ ≤ Cn * wN γ' ((C.l2Rep Wh DrE D2rE 0).ρ n x)) :
    LkKLMat M.E M.R (C.toCovData hx hpos DrE) := by
  intro U 𝒰 H H₁ hA
  obtain ⟨hP, hF1, -, -, -, -, -, hNs, -, hK, hB⟩ := hA
  obtain ⟨-, -, -, hcube, -, hHc, h0H, -, -, -, -⟩ := hP
  rw [hR] at hF1 hNs hK hB
  have h0 : C.η0 ∈ H := hη ▸ h0H
  have hHHs : H ⊆ Hs := fun η hη => hB η hη
  have h𝒰 : ∀ᶠ n in atTop, 𝒰 n ⊆ 𝒰s n := by
    obtain ⟨Cn, hev⟩ := hNs
    filter_upwards [hev] with n hn u hu using (hn u hu C.η0 h0).1
  obtain ⟨c₁, C₁, hc₁, hF1ev⟩ := hF1
  obtain ⟨D, hD⟩ := hHs
  obtain ⟨ck, Ck, hck, hKev⟩ := hK
  obtain ⟨C₀, h5⟩ := l2Rep_HF5 (Wh := Wh) (DrE := DrE) (D2rE := D2rE) hdens 0
  obtain ⟨cr, Cr, hrev⟩ := hrange
  obtain ⟨Cn, hNev⟩ := hN1
  have hU : ∀ᶠ n in atTop, U n ⊆ 𝒰 n := hcube.mono fun n hn => (subset_cubeHull _).trans hn
  refine klM_lower_of_l2 (R := C.l2Rep Wh DrE D2rE 0) (C.l2Rep_whitens DrE D2rE 0) rfl hU hHc h0
    (fun η hη => hD η (hHHs hη)) hc₁ hF1ev ⟨ck, Ck, hck, hKev.mono fun n hn u hu => ?_⟩ h5 (l2Rep_HW hγ' 0)
    (C.l2Rep_regEnv0 Wh DrE D2rE γ') ?_ ⟨Cn, ?_⟩
  · have := (hn u hu).2
    show ck * ‖u‖ ^ 2 - Ck ≤ (C.toCovData hx hpos DrE).klM n u C.η0
    rw [← hkl₂]; exact this
  · filter_upwards [hrev, h𝒰] with n hn h𝒰n u hu η hη
    refine ⟨|cr - 1| + |Cr - 1|, ((((C.F_meas n u η).div C.f0_meas).sub_const 1).comp
      measurable_fst).aestronglyMeasurable, Eventually.of_forall fun p => ?_⟩
    obtain ⟨h1, h2⟩ := hn u (h𝒰n hu) η (hHHs hη) p.1
    show |C.rE n u η p.1| ≤ _
    rw [abs_le]
    constructor <;> cases abs_cases (cr - 1) <;> cases abs_cases (Cr - 1) <;> linarith
  · filter_upwards [hNev, h𝒰] with n hn h𝒰n u hu x
    obtain ⟨L, hL⟩ := hn u (h𝒰n hu) x
    exact ⟨L, fun η hη => ⟨(hL η (hHHs hη)).1.hasFDerivWithinAt, (hL η (hHHs hη)).2⟩⟩

namespace P1ScoreFamily

variable (P : P1ScoreFamily q N d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))

/-- **Bounded symbols on `locSet Δ U × H'`**: `1 + r_{u,η} = f_{θ,η}/f₀ ∈ [e^{-K_r}, e^{K_r}]` (`ratio_bd`). -/
lemma range_locSet (Δ : ℕ → Fin q → ℝ) :
    ∃ c C' : ℝ, ∀ᶠ n in atTop, ∀ u ∈ P.locSet Δ P.U n, ∀ η ∈ P.H', ∀ ω,
      c ≤ 1 + (P.cov K x Δ).rE n u η ω ∧ 1 + (P.cov K x Δ).rE n u η ω ≤ C' := by
  refine ⟨Real.exp (-P.Kr), Real.exp P.Kr, Eventually.of_forall fun n u hu η hη ω => ?_⟩
  have h := P.ratio_bd hu hη ω
  have e : 1 + (P.cov K x Δ).rE n u η ω =
      Real.exp (P.ℓ (p3Loc P.θ0 (Δ n) u) η ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) := by
    simp only [P1CovData.rE, cov]; ring
  rw [e]; exact h

/-- **First-order nuisance bound (N) on `locSet Δ U × H'`** for `C.l2Rep` with zero envelope:
`∂_η r_{u,η}(ω) = (f_{θ,η}/f₀)∂_η log f_{θ,η}(ω)`, of norm `≤ e^{K_r}C_ℓw_{γ'}(|ω|)` (`ass:score`(a)). -/
lemma hN1_locSet (Δ : ℕ → Fin q → ℝ) (Wh : (P.cov K x Δ).Whitening)
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)) :
    ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ u ∈ P.locSet Δ P.U n, ∀ y, ∃ L : N → N →L[ℝ] ℝ, ∀ η ∈ P.H',
      HasFDerivAt (fun e => ((P.cov K x Δ).l2Rep Wh (P.DrE Δ) D2rE 0).r n u e y) (L η) η ∧
        ‖L η‖ ≤ Cn * wN P.γ' (((P.cov K x Δ).l2Rep Wh (P.DrE Δ) D2rE 0).ρ n y) := by
  refine ⟨Real.exp P.Kr * P.Cℓ, Eventually.of_forall fun n u hu y => ?_⟩
  set θ := p3Loc P.θ0 (Δ n) u
  set ω := y.1
  refine ⟨fun e => (Real.exp (P.ℓ P.θ0 P.η0 ω))⁻¹ • (Real.exp (P.ℓ θ e ω) • P.Dηℓ θ e ω), fun η hη => ⟨?_, ?_⟩⟩
  · have e1 : (fun e => ((P.cov K x Δ).l2Rep Wh (P.DrE Δ) D2rE 0).r n u e y) =
        fun e => Real.exp (P.ℓ θ e ω) * (Real.exp (P.ℓ P.θ0 P.η0 ω))⁻¹ - 1 := by
      funext e; show Real.exp (P.ℓ θ e ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1 = _; rw [div_eq_mul_inv]
    rw [e1]
    exact (((P.dη θ hu η hη ω).exp).mul_const _).sub_const 1
  · have hC := P.Cℓ_nonneg
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _), ← mul_assoc, inv_mul_eq_div]
    have hr := (P.ratio_bd hu hη ω).2
    have hb := P.bη θ hu η hη ω
    show _ ≤ _ * wN P.γ' ‖ω‖
    calc Real.exp (P.ℓ θ η ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) * ‖P.Dηℓ θ η ω‖
        ≤ Real.exp P.Kr * (P.Cℓ * wN P.γ' ‖ω‖) := mul_le_mul hr hb (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- **`LkKLMat` for the Part 1 model of a family** (`P.model` with `kl₂ = klM'`): `lkKLMat_P1L2` with the density
bound (`hdens`), the bounded symbols and (N) on `locSet Δ U × H'` derived. -/
theorem lkKLMat_model [Nontrivial (EuclideanSpace ℝ (Fin d))] (hx : ∀ n, Function.Injective (x n))
    {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
    {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ : ℕ → (Fin q → ℝ) → ℝ}
    (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) :
    LkKLMat (P.model K x hx Θ Dset O trE2 kl₁ (P.klM' K x hx)).E
      (P.model K x hx Θ Dset O trE2 kl₁ (P.klM' K x hx)).R
      ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))) :=
  lkKLMat_P1L2 (P.cov K x (P.Δn K x hx)) _ rfl rfl (fun _ _ => rfl) (P.hdens K x _ hD hx hxD) P.γ'_gt
    ⟨P.RH, fun η hη => P.H'_bd η hη⟩ (P.range_locSet K x _) (P.hN1_locSet K x _ _ _)

end P1ScoreFamily

section GenmleTheta'

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

/-- **`thm:genmle`(b) for `P : P1ScoreLocal'` with the paper's `Θ`, `LkKLMat` derived**: `genmle_paper_F'` with the
field `kl` of `P1LkL2` discharged (`lkKLMat_model`). Kept: `FieldThm`, `ass:info`, `ass:ident`, and the two remaining
maximum-likelihood inputs `SigC1Hyp` (`C¹` of `Σₙ` in `(u,p)` + the `HS` residual estimate) and `LkTailHS`. -/
theorem genmle_paper_F'' (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N] [MeasurableSpace N]
    (hF : FieldThm (𝓜).E (𝓜).R (𝓜).O (𝓜).Dense (𝓜).Equiv) (hinfo : InfoAss (𝓜))
    (hsig : SigC1Hyp (𝓜).E (𝓜).R (((Pe).cov K x (𝓜).Δ).toCovData hx
      (fun _ _ _ _ => Real.exp_pos _) ((Pe).DrE (𝓜).Δ)))
    (htail : LkTailHS (𝓜).E (𝓜).R (((Pe).cov K x (𝓜).Δ).toCovData hx
      (fun _ _ _ _ => Real.exp_pos _) ((Pe).DrE (𝓜).Δ)))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) (𝓜).Uθ H₁ S →
      ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖(S n ω).1 - ((𝓜).E.Γ n (𝓜).E.η₀)⁻¹ *ᵥ (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder (𝓜).E (fun n ω => (S n ω).1) η η ∧ AttainsAt (𝓜).E (fun n ω => (S n ω).1) η) ∧
    ((𝓜).Dense → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) (𝓜).Uθ H S → (𝓜).O.etaConv H S) :=
  genmle_paper_F' P hR hx hΘc hΘcv hΘU hΘ hD hxD hK hKt hγd hF hinfo
    ⟨hsig, P1ScoreFamily.lkKLMat_model (Pe) K x hx hD hxD, htail⟩ hid hH hHR hηs

end GenmleTheta'

end MLEJets.Bridge

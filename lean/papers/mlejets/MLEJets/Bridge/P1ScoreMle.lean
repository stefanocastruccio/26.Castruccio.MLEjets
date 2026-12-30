import MLEJets.Bridge.P1ScoreModel
import MLEJets.Bridge.P1ScoreLocalF
import MLEJets.Bridge.P1L2Mle

/-!
# Part 1: `thm:genmle`(b) for a `P1ScoreFamily`, without `LikThm`

`genmle_P1Score`: as `genlan_P1Score`, with `genmle_b_P1L2_wN` in place of `genlan_P1L2_wN`: the family-side inputs
(`hdr`, `hC2`, `hdom`, `hmm`, `hFη`, `hdens`, (N) `HN1seg`, the symbol part of `hmain`/`hglob`) are derived as there;
the maximum-likelihood inputs are `P1LkL2` (the `L²` analogue of `AllMatches`: `SigC1Hyp`, `LkKLMat`, `LkTailHS`),
`KLComparable` and `ass:ident` (`IdentAss`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK Matrix
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

namespace P1ScoreFamily

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} {hx : ∀ n, Function.Injective (x n)}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (K n))) q N d)
  {Wh : (P.cov K x M.Δ).Whitening} {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {Hs : Set N}
  {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

/-- **`thm:genmle`(b) for a parametric family satisfying `ass:ellip`, `ass:score`(a)** (`P1ScoreFamily`) on a
design in a bounded set, no `LikThm`: the hypotheses of `genlan_P1Score` (model/design side), `ass:ident` for `H`,
and the maximum-likelihood inputs `P1LkL2`, `KLComparable`. -/
theorem genmle_P1Score [FiniteDimensional ℝ N] [MeasurableSpace N]
    (hR : M.R = (P.cov K x M.Δ).toRep Wh (P.DrE M.Δ) (P.D2rE M.Δ) M.Δ P.m Cs 𝒰 Hs kl₁ kl₂)
    (hX : IsCovExper M.E ((P.cov K x M.Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE M.Δ)))
    {Dset : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hR𝒰 : ∀ n, M.𝒰 n ⊆ 𝒰 n ∧ M.𝒰θ n ⊆ 𝒰 n) (hRH : M.H' ⊆ Hs) (hH' : M.H' ⊆ P.H')
    (h𝒰 : ∀ n, ∀ u ∈ M.𝒰 n, p3Loc P.θ0 (M.Δ n) u ∈ P.U) (h𝒰θ : ∀ n, ∀ u ∈ M.𝒰θ n, p3Loc P.θ0 (M.Δ n) u ∈ P.U)
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ M.𝒰 n)
    (hballsθ : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ M.𝒰θ n)
    (hΔ0 : ∀ n a, 0 ≤ M.Δ n a) (hCs1 : 1 ≤ Cs) (hCs : P.Cb ≤ Cs)
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a,
      ∫⁻ ω, ENNReal.ofReal ((M.Δ n a * P.m a ω) ^ 2) ∂(volume.withDensity ((P.cov K x M.Δ).DT n)) ≤
        ENNReal.ofReal C')
    (hP : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀)
    (hL : P1LkL2 M.E M.R ((P.cov K x M.Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE M.Δ)))
    (hKL : KLComparable M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    {H : Set N} (hid : IdentAss M H) (hH : H ⊆ M.H') (hFH : M.Ellip → M.ScoreA → M.Equiv H)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → M.O.etaConv H S) := by
  have hdens := P.hdens K x M.Δ hD hx hxD
  have hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1SymbInputs M (P.cov K x M.Δ) (P.DrE M.Δ) (P.D2rE M.Δ) P.m Cs M.𝒰 Hc :=
    fun Hc _ _ _ hHcH _ _ _ => P.symbInputs M K x hΔ0 hCs1 hCs h𝒰 (hHcH.trans hH') hballs hL2
      (P1ScoreFamily.nuis_base_mono hR (fun n => (hR𝒰 n).1) (hHcH.trans hRH))
  have hglob : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀ ∧
        P1SymbInputs M (P.cov K x M.Δ) (P.DrE M.Δ) (P.D2rE M.Δ) P.m Cs M.𝒰θ H :=
    fun H H₁ h1 h2 h3 h4 h5 h6 h7 h8 => ⟨hP H H₁ h1 h2 h3 h4 h5 h6 h7 h8,
      P.symbInputs M K x hΔ0 hCs1 hCs h𝒰θ (h2.trans hH') hballsθ hL2
        (P1ScoreFamily.nuis_base_mono hR (fun n => (hR𝒰 n).2) (h2.trans hRH))⟩
  have hN : ∀ η ∈ H, ((P.cov K x M.Δ).l2Rep Wh (P.DrE M.Δ) (P.D2rE M.Δ) (envP1 M.Δ P.m Cs)).HN1seg
      (wN P.γ') η := fun η hη => P.hN1seg K x M.Δ hΔ0 hCs (hH' (hH hη))
  have hFη : ∀ η ∈ H, ∀ n, (P.cov K x M.Δ).F n 0 η = (P.cov K x M.Δ).F 0 0 η :=
    fun η _ n => P.hFη K x M.Δ η n
  exact genmle_b_P1L2_wN (C := P.cov K x M.Δ) (hx := hx) (hpos := fun _ _ _ _ => Real.exp_pos _)
    (DrE := P.DrE M.Δ) (D2rE := P.D2rE M.Δ) (Wh := Wh) (m := P.m) (Cs := Cs) M hR hX (P.hdr M.Δ)
    (P.hC2 K x M.Δ) hdens hmain hglob (P.hdom K x M.Δ) P.measurable_m P.γ'_gt hN hFη hL hKL hF hΓ hΔ hpsd hJ
    hel hsc hinfo hid hH hFH hηs

end P1ScoreFamily

section GenmleModel

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset O trE2 kl₁ kl₂

/-- **`thm:genmle`(b) for a family satisfying `ass:ellip`, `ass:score`(a), on its model** (`P1ScoreFamily.model`):
`genmle_P1Score` with the model/design links, the balls, the norming bound, (P) of `ass:ident`, `GammaLink`, `hΔ`,
`hpsd`, `Ellip`, `ScoreA` and the spectral Feldman–Hájek `hFH` derived as in `genlan_P1Score_model`. Kept:
`FieldThm` (named theorem; (iv) used for the joint case with dense points), `ass:info` (`InfoAss`), `ass:ident`
(`IdentAss`), `KLComparable`, and the maximum-likelihood inputs `P1LkL2`. -/
theorem genmle_P1Score_model [FiniteDimensional ℝ N] [MeasurableSpace N]
    (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hF : FieldThm (𝓜).E (𝓜).R (𝓜).O (𝓜).Dense (𝓜).Equiv)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜))
    (hL : P1LkL2 (𝓜).E (𝓜).R ((P.cov K x (𝓜).Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (𝓜).Δ)))
    (hKL : KLComparable (𝓜))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) (𝓜).Uθ H₁ S →
      ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖(S n ω).1 - ((𝓜).E.Γ n (𝓜).E.η₀)⁻¹ *ᵥ (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder (𝓜).E (fun n ω => (S n ω).1) η η ∧ AttainsAt (𝓜).E (fun n ω => (S n ω).1) η) ∧
    ((𝓜).Dense → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) (𝓜).Uθ H S → (𝓜).O.etaConv H S) := by
  have hJ : ∀ a, Tendsto (fun n => (𝓜).Jm n a) atTop atTop := P.Jm_tendsto hKt hγd
  have hΓ : GammaLink (𝓜) := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hΔ : ∀ n a, (𝓜).Δ n a = 1 / √((𝓜).I n a a) := fun _ _ => rfl
  have hpsd : ∀ n, ((𝓜).I n).PosSemidef := fun n => CovData.info_posSemidef _ n _
  have hnorm := info_norming (𝓜) hΓ hΔ hpsd hJ hinfo
  have hΔ0 : ∀ n a, 0 ≤ (𝓜).Δ n a := fun n a => by
    show 0 ≤ 1 / √(P.Iθ K x hx n a a); positivity
  have hUn : P.U ∈ 𝓝 P.θ0 := by
    obtain ⟨ε, hε, hU⟩ := hΘU
    exact Metric.mem_nhds_iff.2 ⟨ε, hε, fun θ' h =>
      hU P.θ0 (mem_of_mem_nhds hΘ) θ' (by rwa [Metric.mem_ball, dist_eq_norm] at h)⟩
  have hballs := P.balls_locSet hnorm.2.1 hUn
  have hL2 := P.L2_model hx hD hxD hK hnorm.2.2.1
  have hP : ∀ H H₁ : Set N, IdentAss (𝓜) H → H ⊆ (𝓜).H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → (𝓜).Ellip →
      (𝓜).ScoreA → Norming (𝓜) → HypP (𝓜).Uθ (𝓜).𝒰θ H H₁ (𝓜).E.η₀ :=
    fun H H₁ hI _ h1 h2 h3 _ _ hN => ⟨P.locSet_convex _ P.U_convex, P.balls_locSet hN.2.1 hUn,
      P.balls_locSet hN.2.1 hΘ, P.cubeHull_locSet hN.2.1 hΘU, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1,
      h1, h2, h3⟩
  exact P.genmle_P1Score (𝓜) (K := K) (x := x) (hx := hx)
    (Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx) (Cs := P.Cs) (𝒰 := P.locSet (P.Δn K x hx) P.U)
    (Hs := P.H') (kl₁ := kl₁) (kl₂ := kl₂) rfl (CovData.isCovExper_toExper _) hD hxD
    (fun _ => ⟨subset_rfl, subset_rfl⟩) subset_rfl subset_rfl (fun _ _ hu => hu) (fun _ _ hu => hu) hballs hballs
    hΔ0 (le_max_left _ _) (le_max_right _ _) hL2 hP hL hKL hF hΓ hΔ hpsd hJ P.ellipP P.scoreP hinfo hid hH
    (fun _ _ η hη => P.fieldEquiv hD (hH hη)) hηs

end GenmleModel

/-! ### `thm:genmle`(b) for `P1ScoreLocal'` -/

section GenmleF

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ} {Θ : Set (Fin q → ℝ)}

local notation "𝓜" => P1ScoreFamily.model (P.toLocal.extend R hR) K x hx Θ Dset
  (P1ScoreFamily.fieldO (P.toLocal.extend R hR) K x hx Dset) trE2 kl₁ kl₂

/-- **`thm:genmle`(b) for `P : P1ScoreLocal'`** (`ass:ellip` at the truth, `ass:score`(a) on `U × H'`), on the model
of its extension with the field objects `fieldO`, for every `Θ ∈ 𝓝ϑ₀` inside `B̄(ϑ₀,r/2)` (`r = P.toLocal.rr`, the
radius on which the extension equals the family) and every nuisance set `H ⊆ H' ∩ B(η₀,R)` satisfying `ass:ident`.
Kept: `FieldThm` (field objects; (iv) is used in the joint dense case), `ass:info`, `ass:ident`, `KLComparable`,
`P1LkL2`. -/
theorem genmle_paper_F [FiniteDimensional ℝ N] [MeasurableSpace N]
    (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hΘ : Θ ∈ 𝓝 P.θ0) (hΘr : Θ ⊆ Metric.closedBall P.θ0 (P.toLocal.rr / 2))
    (hF : FieldThm (𝓜).E (𝓜).R (𝓜).O (𝓜).Dense (𝓜).Equiv) (hinfo : InfoAss (𝓜))
    (hL : P1LkL2 (𝓜).E (𝓜).R (((P.toLocal.extend R hR).cov K x (𝓜).Δ).toCovData hx
      (fun _ _ _ _ => Real.exp_pos _) ((P.toLocal.extend R hR).DrE (𝓜).Δ)))
    (hKL : KLComparable (𝓜))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) (𝓜).Uθ H₁ S →
      ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖(S n ω).1 - ((𝓜).E.Γ n (𝓜).E.η₀)⁻¹ *ᵥ (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder (𝓜).E (fun n ω => (S n ω).1) η η ∧ AttainsAt (𝓜).E (fun n ω => (S n ω).1) η) ∧
    ((𝓜).Dense → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) (𝓜).Uθ H S → (𝓜).O.etaConv H S) := by
  have hr := P.toLocal.rr_pos
  refine genmle_P1Score_model (P.toLocal.extend R hR) hx hD hxD hK hΘ
    ⟨P.toLocal.rr / 2, by positivity, fun θ hθ θ' h => ?_⟩ hF hKt hγd hinfo hL hKL hid
    (fun η hη => ⟨hH hη, hHR hη⟩) hηs
  show θ' ∈ Metric.ball P.toLocal.θ0 P.toLocal.rr
  have h2 : ‖θ - P.θ0‖ ≤ P.toLocal.rr / 2 := by rw [← dist_eq_norm]; exact hΘr hθ
  have h1 : ‖θ' - θ‖ < P.toLocal.rr / 2 := h
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖θ' - P.toLocal.θ0‖ = ‖(θ' - θ) + (θ - P.θ0)‖ := by rw [sub_add_sub_cancel]; rfl
    _ ≤ ‖θ' - θ‖ + ‖θ - P.θ0‖ := norm_add_le _ _
    _ < P.toLocal.rr := by linarith

end GenmleF

end MLEJets.Bridge

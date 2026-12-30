import MLEJets.Bridge.P1LkKLMatL2

/-!
# Part 1: `FieldThm` from `thm:lk-field`(iv) alone ((ii), (iii) derived), and `thm:genmle`(b) with only (iv)

`P1ScoreFamily.fieldThm_of_iv`: on the model of a family with the field objects `fieldO`, `thm:lk-field`(ii), (iii)
are derived exactly as in `genlan_P1Score_field` (`GaussCond0` at the truth from `gaussCond0_of_symb`, `law0`,
`dense_of`, `p1FieldIndep_of_gc`, `p1FieldExpConv_of_gc`), so `FieldThm` reduces to its component (iv) (the argmax
of the field log-likelihood over `U × H₁` converges in the joint dense case).

`genmle_paper_F3`: `genmle_paper_F''` with `FieldThm` replaced by (iv) only.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK Matrix
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

section FieldIv

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset (P.fieldO K x hx Dset) trE2 kl₁ kl₂

/-- **`FieldThm` from (iv)**: (ii), (iii) derived on the `L²` route (as in `genlan_P1Score_field`). -/
theorem P1ScoreFamily.fieldThm_of_iv (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜))
    (hiv : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), (𝓜).Dense → (𝓜).Equiv H →
      AllHyp (𝓜).E (𝓜).R U 𝒰 H H₁ → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
        MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) U H₁ S → (𝓜).O.etaConv H₁ S) :
    FieldThm (𝓜).E (𝓜).R (𝓜).O (𝓜).Dense (𝓜).Equiv := by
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
  have hη0H : {P.η0} ⊆ P.H' := singleton_subset_iff.2 P.η0_mem
  have I := P.symbInputs (𝓜) K x (Cs := P.Cs) (𝒰 := P.locSet (P.Δn K x hx) P.U) hΔ0 (le_max_left _ _)
    (le_max_right _ _) (fun _ _ hu => hu) hη0H hballs hL2
    (P1ScoreFamily.nuis_base_mono (M := 𝓜) rfl (fun _ => subset_rfl) hη0H)
  have g0 := gaussCond0_of_symb (hx := hx) (hpos := fun _ _ _ _ => Real.exp_pos _)
    ((P.cov K x (P.Δn K x hx)).sqrtWhitening hx) I (mem_singleton _) (P.hdr _) (P.hC2 K x _) P.measurable_m
    hnorm.2.1 (P.hdens K x _ hD hx hxD) (l2Rep_HW P.γ'_gt _)
    (fun η hη => P.hN1seg K x _ hΔ0 (le_max_right _ _) (by rw [mem_singleton_iff.1 hη]; exact P.η0_mem))
    (P.hdom K x _)
  have hX := CovData.isCovExper_toExper
    ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx)))
  exact ⟨fun hd _ => p1FieldIndep_of_gc hX g0 (P.law0 K x hx) (P1ScoreFamily.dense_of hK hxD hd).subset,
    fun H hd he _ => p1FieldExpConv_of_gc hX g0 (P.law0 K x hx) (P1ScoreFamily.dense_of hK hxD hd) P.Qf_prob he,
    hiv⟩

end FieldIv

section GenmleF3

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

/-- **`thm:genmle`(b) for `P : P1ScoreLocal'`, the paper's `Θ`, with `FieldThm` reduced to (iv)**. Hypotheses:
the paper's (`P1ScoreLocal'` = `ass:ellip` + `ass:score`(a); design; `2γ_a ≤ d`; `ass:info`; `ass:ident` for
`Θ × H`, `Θ` compact convex in `U` with `ϑ₀` interior, `H ⊆ H' ∩ B(η₀,R)`), plus the three remaining named inputs:
`SigC1Hyp`, `LkTailHS` (maximum likelihood, the matrix fields of `thm:lk-main`(d)) and `thm:lk-field`(iv) (used only
for the joint dense conclusion). -/
theorem genmle_paper_F3 (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N] [MeasurableSpace N]
    (hiv : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), (𝓜).Dense → (𝓜).Equiv H →
      AllHyp (𝓜).E (𝓜).R U 𝒰 H H₁ → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
        MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) U H₁ S → (𝓜).O.etaConv H₁ S)
    (hinfo : InfoAss (𝓜))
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
  genmle_paper_F'' P hR hx hΘc hΘcv hΘU hΘ hD hxD hK hKt hγd
    (P1ScoreFamily.fieldThm_of_iv (Pe) hx hD hxD hK hΘ
      (P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) hKt hγd hinfo hiv)
    hinfo hsig htail hid hH hHR hηs

end GenmleF3

end MLEJets.Bridge

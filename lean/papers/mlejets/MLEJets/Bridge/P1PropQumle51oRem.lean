import MLEJets.Bridge.P1PropQumle51o

/-!
# (d3) over a nuisance set: reduction to the nuisance remainder

The last named input of `prop_qumle_paper_51o` is (d3) (`LkD3`): the uniform quadratic approximation of
`Lₙ(u,η) − Lₙ(0,η)` on balls, uniformly in `η ∈ H₁`. It splits as the same statement at `η₀` (proved for the
noiseless data with unbounded envelopes) plus the **nuisance remainder**
`Rₙ(u,η) = Lₙ(u,η) − Lₙ(0,η) − (Lₙ(u,η₀) − Lₙ(0,η₀))`, which must be `o_P(1)` uniformly on balls × `H₁`: this is
the content of `thm:lk-main`(c1)–(c2) made uniform in `η` (supp/tool_lik.tex, proof of (d3)), the transfer of the
score and the information from `η` to `η₀`. Here:

* `LkNuisRem`: the named nuisance remainder statement (trivial when `H₁ = {η₀}`, `lkNuisRem_of_singleton`);
* `lkD3_of_base_rem`: (d3) on `{η₀}` and `LkNuisRem` give `LkD3` (general);
* **`lkD3_base_repQ`**: (d3) on `{η₀}` for `repQ` with **any** nuisance set (the round-51n `L²` route,
  `L2Rep.unifQuadApproxOn_base_L4`), from `AllHyp` and the `C²` clause at `η₀`;
* **`prop_qumle_paper_51o_rem`**: `prop:qumle` (both claims), general `H ∋ η₀`, with the paper's nuisance clauses
  and the `C²` clause at `η₀`; the only named input is the nuisance remainder `LkNuisRem`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace GaussianLean.Skeleton.LK

open MeasureTheory Filter Topology Set MLEJets.Bridge

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*} [NormedAddCommGroup N]
  [NormedSpace ℝ N] [MeasurableSpace N] {d : ℕ}

/-- **The nuisance remainder of (d3)** (named hypothesis; `thm:lk-main`(c1)–(c2) uniformly in `η ∈ H₁`): under
`AllHyp`, `Rₙ(u,η) = Lₙ(u,η) − Lₙ(0,η) − (Lₙ(u,η₀) − Lₙ(0,η₀))` is `o_P(1)` under `P₀` uniformly on
`{‖u‖ ≤ T} × H₁`. -/
def LkNuisRem (E : Exper Ω q N) (R : Rep q N d) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
    ∀ T ε : ℝ, 0 < ε → Tendsto (fun n => Pb E E.η₀ n {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
      ε ≤ |E.L n u η ω - E.L n 0 η ω - (E.L n u E.η₀ ω - E.L n 0 E.η₀ ω)|}) atTop (𝓝 0)

/-- **(d3) from (d3) at `η₀` and the nuisance remainder.** -/
theorem lkD3_of_base_rem {E : Exper Ω q N} {R : Rep q N d}
    (hbase : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
      AsymptoticStats.UnifQuadApproxOn (Pb E E.η₀) (fun n u η ω => E.L n u η ω - E.L n 0 η ω)
        (fun n => E.Z n E.η₀) (fun n => E.Γ n E.η₀) {E.η₀})
    (hrem : LkNuisRem E R) : LkD3 E R := by
  intro U 𝒰 H H₁ hA T ε hε
  have h1 := hbase U 𝒰 H H₁ hA T (ε / 2) (half_pos hε)
  have h2 := hrem U 𝒰 H H₁ hA T (ε / 2) (half_pos hε)
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun n => ?_
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro ω ⟨u, hu, η, hη, hεu⟩
  by_cases hR : ε / 2 ≤ |E.L n u η ω - E.L n 0 η ω - (E.L n u E.η₀ ω - E.L n 0 E.η₀ ω)|
  · exact Or.inr ⟨u, hu, η, hη, hR⟩
  · refine Or.inl ⟨u, hu, E.η₀, mem_singleton _, ?_⟩
    rw [not_le] at hR
    have htri := abs_sub_abs_le_abs_sub
      (E.L n u η ω - E.L n 0 η ω - AsymptoticStats.quadCrit (E.Γ n E.η₀) (E.Z n E.η₀ ω) u)
      (E.L n u η ω - E.L n 0 η ω - (E.L n u E.η₀ ω - E.L n 0 E.η₀ ω))
    have e : E.L n u η ω - E.L n 0 η ω - AsymptoticStats.quadCrit (E.Γ n E.η₀) (E.Z n E.η₀ ω) u -
        (E.L n u η ω - E.L n 0 η ω - (E.L n u E.η₀ ω - E.L n 0 E.η₀ ω)) =
        E.L n u E.η₀ ω - E.L n 0 E.η₀ ω - AsymptoticStats.quadCrit (E.Γ n E.η₀) (E.Z n E.η₀ ω) u := by ring
    rw [e] at htri
    show ε / 2 ≤ |E.L n u E.η₀ ω - E.L n 0 E.η₀ ω - AsymptoticStats.quadCrit (E.Γ n E.η₀) (E.Z n E.η₀ ω) u|
    linarith

/-- **The nuisance remainder vanishes when the nuisance is known**: if every admissible `H` of `R` is `{η₀}`
((B) for a representation built on `{η₀}`), `LkNuisRem` holds (`Rₙ(u,η₀) = 0`). -/
theorem lkNuisRem_of_singleton {E : Exper Ω q N} {R : Rep q N d} (hB : ∀ η, R.Bpt η → η = E.η₀) :
    LkNuisRem E R := by
  intro U 𝒰 H H₁ hA T ε hε
  have hP := hA.1
  have hH₁ : H₁ ⊆ H := hP.2.2.2.2.2.2.2.2.1
  have hBH : ∀ η ∈ H, R.Bpt η := hA.2.2.2.2.2.2.2.2.2.2
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  symm
  refine measure_mono_null (fun ω hω => ?_) (measure_empty (μ := Pb E E.η₀ n))
  obtain ⟨u, -, η, hη, hεu⟩ := hω
  have h0 : η = E.η₀ := hB η (hBH η (hH₁ hη))
  subst h0
  simp at hεu
  linarith

end GaussianLean.Skeleton.LK

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
  MLEJets.QuClose MLEJets.Part1Lower GaussianLean.Taper
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **(d3) at `η₀` for `repQ` with any nuisance set** (the round-51n `L²` route with unbounded envelopes,
`L2Rep.unifQuadApproxOn_base_L4`): for every admissible `(U,𝒰,H',H₁)`, the log-likelihood ratio at `η₀` is uniformly
quadratic on balls. Inputs besides `AllHyp`: measurable weights and the `C²` clause of Assumption F at `η₀`. -/
theorem lkD3_base_repQ (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    (hx : ∀ n, Function.Injective (x n)) (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (w : Fin q → E → ℝ)
    (hw : ∀ j, Measurable (w j)) (b : ℕ → ℝ) (RΘ CF BH : ℝ) (Θc : Set (Fin q → ℝ)) (H : Set (P2Vec r))
    (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ)
    (hD2 : ∀ θ ∈ Θc, ∀ ω b', HasFDerivAt (fun t => P.Dℓ t P.η0 ω (Pi.single b' 1)) (D2ℓ θ P.η0 ω b') θ)
    (hD2c : ∀ ω b', ContinuousOn (fun θ => D2ℓ θ P.η0 ω b') Θc) :
    ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H' H₁ : Set (P2Vec r)),
      AllHyp ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper
        (P.repQ L Kd x Δ Wh D2ℓ w b RΘ CF BH Θc H kl₁ kl₂) U 𝒰 H' H₁ →
      AsymptoticStats.UnifQuadApproxOn
        (Pb ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper P.η0)
        (fun n u η ω => ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper.L n u η ω -
          ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper.L n 0 η ω)
        (fun n => ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper.Z n P.η0)
        (fun n => ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper.Γ n P.η0)
        {P.η0} := by
  intro U 𝒰 H' H₁ hA
  obtain ⟨hP, -, h2, -, h4, -, hE, hN1, -, -, -⟩ := hA
  obtain ⟨-, h𝒰b, -, -, -, -, hη0, -, -, -, -⟩ := hP
  obtain ⟨CN, hN1'⟩ := hN1
  have hη0' : P.η0 ∈ H' := hη0
  have h2' : HF2 (P.repQ L Kd x Δ Wh D2ℓ w b RΘ CF BH Θc H kl₁ kl₂) {P.η0} := fun T ε hε =>
    (h2 T ε hε).mono fun n hn u hu η hη a => hn u hu η (by rw [mem_singleton_iff.1 hη]; exact hη0') a
  have hMm : ∀ n a, Measurable (P.MeC w L Δ b (CsN RΘ CF BH) n a) := fun n a =>
    P.measurable_MeC w hw L Δ b _ n a
  have hLM := P1CovData.l2_localM_of_tr Wh hMm h𝒰b hη0' h2' h4 hE
  have hR := P1CovData.l2_regL4_of_tr Wh hMm (fun n a => P.DrC_meas L Δ n P.η0 a) h4
  have hdv := P.isDeriv_p1CovC L Kd x Δ hx
  have hW := L2Rep.whitensAt_of_whitensCov (P1CovData.l2Rep_whitens (C := P.p1CovC L Kd x Δ) (Wh := Wh)
    (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b (CsN RΘ CF BH)))
  have hη := L2Rep.nuisCondEigen_base_L4 (C := (P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ)
    (P.DrC L Δ)) hdv hW rfl hLM hR
  have hc1 : ∀ i j, Tendsto (fun n => ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ)
      (P.DrC L Δ)).info n P.η0 i j - ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ)
      (P.DrC L Δ)).info n P.η0 i j) atTop (𝓝 0) :=
    fun i j => tendsto_const_nhds.congr fun n => (sub_self _).symm
  have hball : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u ∈ closedBall (0 : Fin q → ℝ) T, P.cptN L Δ n u ∈ Θc := fun T => by
    filter_upwards [h𝒰b T, hN1'] with n hb hn u hu
    exact (hn u (hb hu) P.η0 hη0').1.1
  have hC2 : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a y, ContinuousOn
      (fun u => ((P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ)
        (P.MeC w L Δ b (CsN RΘ CF BH))).D2r n a u P.η0 y) (closedBall 0 T) := fun T =>
    (hball T).mono fun n hn a y => P.continuousOn_D2rN D2ℓ L Δ n a hn hD2 hD2c y.1
  exact L2Rep.unifQuadApproxOn_base_L4 (CovData.isCovExper_toExper _) hdv hW rfl hLM hR hC2 hη hc1

/-- **`prop:qumle`, both claims, general nuisance set, the only named input the nuisance remainder**: the
hypotheses of `prop_qumle_paper_51o` with (d3) (`LkD3`) replaced by the `C²` clause of Assumption F at `η₀`
(`hD2c`, as in `prop_qumle_paper_51n_full`) and the nuisance remainder `LkNuisRem` (`thm:lk-main`(c1)–(c2) uniformly
in `η ∈ H₁`); (d3) at `η₀` is derived (`lkD3_base_repQ`). -/
theorem prop_qumle_paper_51o_rem [MeasurableSpace (P2Vec r)]
    (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => P.ℓ P.ϑ0 P.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (hK1 : ∀ n, 1 ≤ Kd n)
    {Θn Θc : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) RΘ CF BH)
    {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H (fun j => wP (γ j)) CF D2ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hHi : (intrinsicInterior ℝ H).Nonempty) (hH₁ : H₁ ⊆ H)
    (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty)
    {H' : Set (P2Vec r)} {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη)
    (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    (O : Opq (fun n => EuclideanSpace ℝ (Fin (Kd n))) q (P2Vec r))
    (hD2c : ∀ ω b', ContinuousOn (fun θ => D2ℓ θ P.η0 ω b') Θc)
    (hrem : LkNuisRem ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
      (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H
        (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)))
    {CG : ℝ} (hF3 : P.QuNearF3w Θc γ CG)
    {c4 C4 : ℝ} (hc4 : 0 < c4)
    (hIV : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n,
        c4 * P.QpT L (P.ΔP L Kd x hx) n u γ (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)) ≤
          (∫ ω in closedBall (0 : E) (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)),
            (P.p1CovC L Kd x (P.ΔP L Kd x hx)).rE n u P.η0 ω ^ 2) + C4)
    {βm βp cP CP Mη G cb K₀ : ℝ}
    (hFarB : P.QuFarB Θc Θn H H₁ βm βp cP CP Mη cb K₀) (hMη : 0 ≤ Mη) (hC0' : 1 < C0)
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (P.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (P.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁) (hη₁0 : η₁ = P.η0)
    {S : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → (Fin q → ℝ) × P2Vec r}
    (hS : MaxSel ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.L
      (Pb ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀) (fun n => {u | P.cptN L (P.ΔP L Kd x hx) n u ∈ Θn}) H₁ S) :
    (ConvP (Pb ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀)
      (fun n ω => ‖(S n ω).1 - (((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.Γ n
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀)⁻¹ *ᵥ
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.Z n
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀ ω‖)) ∧
      ∃ c CL : ℝ, 0 < c ∧
      Tendsto (fun n => Pb ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx
          (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx)) (P.DrC L (P.ΔP L Kd x hx))).toExper
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
          (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀ n
        {ω | ∃ θ ∈ P.farSet L (P.ΔP L Kd x hx) Θn H₁ (cutP C0 L) n, -(c / 2 * Kd n * Real.log (Kd n) ^ (-CL)) ≤
          ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
            (P.DrC L (P.ΔP L Kd x hx))).toExper.L n θ.1 θ.2 ω})
        atTop (𝓝 0) := by
  have hwm : ∀ j, Measurable (fun ω : E => GaussianLean.R1.wP (γ j) ω) := fun j =>
    (measurable_const.add measurable_norm).pow_const _
  have hd3 := lkD3_of_base_rem (P.lkD3_base_repQ L Kd x (P.ΔP L Kd x hx) hx Wh D2ℓ _ hwm (cutP (2 * C0) L) RΘ CF BH Θc
    H (P.klG1 L Kd x hx) (P.klG2 L Kd x hx) (fun θ hθ ω b' => hN2.D2 θ hθ P.η0 hN.η0mem ω b') hD2c) hrem
  exact P.prop_qumle_paper_51o hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl
    hDb hxD hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHi hH₁ hH₁c hH₁n hSB Wh O hd3
    hF3 hc4 hIV hFarB hMη hC0' hgradAll hη₁ hη₁0 hS

end NlBetaFamily

end MLEJets.NlBeta

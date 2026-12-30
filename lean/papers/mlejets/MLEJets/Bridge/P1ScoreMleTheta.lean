import MLEJets.Bridge.P1ScoreMle
import MLEJets.Bridge.P1ScoreLocalTheta
import MLEJets.Bridge.P1KLComparableL2

/-!
# Part 1: `thm:genmle`(b) for `P1ScoreLocal'` with the paper's `Θ` and the Gaussian divergences

`genmle_paper_F` restricted `Θ` to `B̄(ϑ₀,r/2)` (`r` the radius of the local retraction) and left the atoms `kl₁`,
`kl₂`, `trE2` of the model free (so `ass:ident`, stated through `kl₁`, had no fixed meaning) and `KLComparable` as a
hypothesis. Here:
* `P1ScoreFamily.klG`, `klM'`, `trG`: the Gaussian atoms of the model — `kl₁ = KL(N(0,Σₙ(u,η₀)) ‖ N(0,Σₙ(0,η₀)))`
  (the divergence of `ass:ident`: "the Kullback–Leibler divergence of the law of the data at `(ϑ,η₀)` from that at
  `(ϑ₀,η₀)`"), `kl₂ = 𝒦ₙ(u,η₀) = KL(P₀ ‖ P_u)`, `trE2 = tr(Eₙ(u)²)` for the square-root `L²` representation;
* `P1ScoreFamily.klComparable_model`: `KLComparable` of the model with these atoms (`klComparable_P1L2`);
* `genmle_paper_F'`: `thm:genmle`(b) for `P : P1ScoreLocal'` on the model of the extension along `retΘ` (equal to
  the family on a convex neighbourhood of `Θ`), for every compact convex `Θ ⊆ U` with `ϑ₀` in its interior (the
  paper's `Θ` of `ass:ident`, a compact box, is one), with `KLComparable` discharged and `ass:ident` read with the
  true divergence.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK Matrix ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

namespace P1ScoreFamily

variable (P : P1ScoreFamily q N d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (hx : ∀ n, Function.Injective (x n))

/-- `kl₁ = KL(N(0,Σₙ(u,η₀)) ‖ N(0,Σₙ(0,η₀)))`, the divergence of `ass:ident`. -/
noncomputable def klG (n : ℕ) (u : Fin q → ℝ) : ℝ :=
  (InformationTheory.klDiv (multivariateGaussian 0 ((P.cov K x (P.Δn K x hx)).Sig n u (P.cov K x (P.Δn K x hx)).η0))
    (multivariateGaussian 0 ((P.cov K x (P.Δn K x hx)).Sig n 0 (P.cov K x (P.Δn K x hx)).η0))).toReal

/-- `kl₂ = 𝒦ₙ(u,η₀) = KL(P₀ ‖ P_u)`. -/
noncomputable def klM' (n : ℕ) (u : Fin q → ℝ) : ℝ :=
  ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))).klM n u
    (P.cov K x (P.Δn K x hx)).η0

/-- `trE2 = tr(Eₙ(u)²)`, `Eₙ(u) = ΠR_{u,η₀}Π` for the square-root `L²` representation. -/
noncomputable def trG (n : ℕ) (u : Fin q → ℝ) : ℝ :=
  (((P.cov K x (P.Δn K x hx)).l2Rep ((P.cov K x (P.Δn K x hx)).sqrtWhitening hx) (P.DrE (P.Δn K x hx))
      (P.D2rE (P.Δn K x hx)) 0).Eη n u (P.cov K x (P.Δn K x hx)).η0 *
    ((P.cov K x (P.Δn K x hx)).l2Rep ((P.cov K x (P.Δn K x hx)).sqrtWhitening hx) (P.DrE (P.Δn K x hx))
      (P.D2rE (P.Δn K x hx)) 0).Eη n u (P.cov K x (P.Δn K x hx)).η0).trace

/-- **`KLComparable` for the Part 1 model with the Gaussian atoms.** -/
theorem klComparable_model (Θ : Set (Fin q → ℝ)) (Dset : Set (EuclideanSpace ℝ (Fin d)))
    (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N) :
    KLComparable (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)) :=
  klComparable_P1L2 (P.cov K x (P.Δn K x hx)) (hx := hx) _ rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)

end P1ScoreFamily

section GenmleTheta

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

/-- **`thm:genmle`(b) (maximum likelihood, nuisance fixed or maximised jointly) for `P : P1ScoreLocal'`, with the
paper's `Θ`.** For every compact convex `Θ ⊆ U` with `ϑ₀` in its interior (`ass:ident`: "`Θ` a compact box
containing `ϑ₀` in its interior"; `ass:score`(a) holds on the neighbourhood `U` of it), on the model of the extension
along `retΘ` (equal to the family with its derivatives on a convex neighbourhood of `Θ` times `H' ∩ B(η₀,R)`), with
the field objects `fieldO` and the Gaussian atoms `trG`, `klG`, `klM'`, and every nuisance set `H ⊆ H' ∩ B(η₀,R)`
satisfying `ass:ident` (`IdentAss`, read with `kl₁ = KL(P_{ϑ,η₀} ‖ P_{ϑ₀,η₀})`). `KLComparable` is discharged.
Kept: `FieldThm` ((iv) used in the joint dense case), `ass:info`, `ass:ident`, `P1LkL2`. -/
theorem genmle_paper_F' (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N] [MeasurableSpace N]
    (hF : FieldThm (𝓜).E (𝓜).R (𝓜).O (𝓜).Dense (𝓜).Equiv) (hinfo : InfoAss (𝓜))
    (hL : P1LkL2 (𝓜).E (𝓜).R (((Pe).cov K x (𝓜).Δ).toCovData hx
      (fun _ _ _ _ => Real.exp_pos _) ((Pe).DrE (𝓜).Δ)))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) (𝓜).Uθ H₁ S →
      ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖(S n ω).1 - ((𝓜).E.Γ n (𝓜).E.η₀)⁻¹ *ᵥ (𝓜).E.Z n (𝓜).E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder (𝓜).E (fun n ω => (S n ω).1) η η ∧ AttainsAt (𝓜).E (fun n ω => (S n ω).1) η) ∧
    ((𝓜).Dense → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel (𝓜).E.L (Pb (𝓜).E (𝓜).E.η₀) (𝓜).Uθ H S → (𝓜).O.etaConv H S) :=
  genmle_P1Score_model (Pe) hx hD hxD hK hΘ
    (P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) hF hKt hγd hinfo hL
    (P1ScoreFamily.klComparable_model (Pe) K x hx Θ Dset _) hid (fun η hη => ⟨hH hη, hHR hη⟩) hηs

end GenmleTheta

end MLEJets.Bridge

import MLEJets.Bridge.SemiparNoisyKL_52l
import MLEJets.Bridge.SemiparNoisyNorming_52f
import MLEJets.Bridge.NoisyEigIE1_52b
import MLEJets.GaussianPartC5

/-!
# `thm:semipar`(c), measurement error: the ML expansion on the working family's scale `Δₙ`

The 52f ML clauses of `thm:semipar`(c), branches (ii), (iii), give the expansion
`v̂ₙ − Γₙ⋆⁻¹Zₙ⋆ → 0` with `v̂ₙ = Δ⋆ₙ⁻¹(ϑ̂ − ϑ₀)` on the scale `Δ⋆ₙ = diag(I⋆ₙ)^{-1/2}` of the `h*`-model, and the limit
law also on the working scale (`semipar_noisy_law_working_52f`). The paper states the expansion on the working
family's scale: `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ⋆ + o_P(1)` (supp/semipar.tex, proof of (c)). Here:

* `convP_rescale_52l` (generic): `T − Y = o_P(1)`, `Y = O_P(1)`, `ρₙ → 1` coordinatewise ⇒ `ρₙ ⊙ T − Y = o_P(1)`;
* `bddP_inv_score_52l` (generic, Gaussian experiments): `EigBdd Γₙ` ⇒ `Γₙ⁻¹Zₙ = O_P(1)` under `P₀`;
* **`semipar_noisy_expand_working_ii_52l`**, **`semipar_noisy_expand_working_iii_52l`**: for the working ML
  (nuisance fixed at `η*` or maximised over `H`, `σ_ε²` over the compact `S`),
  `(Δ⋆ₙₐ/Δₙₐ)v̂ₙₐ = Δₙₐ⁻¹(ϑ̂ − ϑ₀)ₐ` satisfies `Δₙ⁻¹(ϑ̂ − ϑ₀) − Γₙ⋆⁻¹Zₙ⋆ → 0` in `P⋆`-probability, with
  `ass:identeps` for the `h*`-model in the paper's form.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- **Rescaling by factors tending to one** (generic): if `‖Tₙ − Yₙ‖ = o_P(1)`, `‖Yₙ‖ = O_P(1)` and `ρₙₐ → 1` for every
coordinate, then `‖ρₙ ⊙ Tₙ − Yₙ‖ = o_P(1)`. -/
theorem convP_rescale_52l {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {k : ℕ}
    {T Y : ∀ n, Ω n → Fin k → ℝ} {ρ : ℕ → Fin k → ℝ}
    (hTY : AsymptoticStats.ConvP P (fun n ω => ‖T n ω - Y n ω‖))
    (hY : AsymptoticStats.BddP P (fun n ω => ‖Y n ω‖)) (hρ : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1)) :
    AsymptoticStats.ConvP P (fun n ω => ‖(fun a => ρ n a * T n ω a) - Y n ω‖) := by
  rw [AsymptoticStats.convP_norm_iff] at hTY ⊢
  rw [AsymptoticStats.bddP_norm_iff] at hY
  intro a
  have hb : AsymptoticStats.BddP P (fun n _ => ρ n a) := by
    have hev := (hρ a).eventually (Metric.ball_mem_nhds (1 : ℝ) one_pos)
    refine AsymptoticStats.BddP.of_bound 2 (hev.mono fun n hn => ae_of_all _ fun _ => ?_)
    rw [Real.dist_eq, abs_lt] at hn
    rw [abs_le]
    constructor <;> linarith [hn.1, hn.2]
  have h1 : AsymptoticStats.ConvP P (fun n ω => ρ n a * (T n ω a - Y n ω a)) :=
    AsymptoticStats.BddP.mul_convP hb (by simpa using hTY a)
  have h2 : AsymptoticStats.ConvP P (fun n ω => (ρ n a - 1) * Y n ω a) := by
    have hc : Tendsto (fun n => ρ n a - 1) atTop (𝓝 0) := by
      simpa using (hρ a).sub_const 1
    exact AsymptoticStats.ConvP.mul_bddP (AsymptoticStats.ConvP.of_tendsto hc) (hY a)
  refine (h1.add h2).of_abs_le fun n ω => le_of_eq ?_
  congr 1
  simp only [Pi.sub_apply]
  ring

/-- **`Γₙ⁻¹Zₙ = O_P(1)` under `P₀`** for the Gaussian experiment of covariance data, from `EigBdd Γₙ(η₀)`. -/
theorem bddP_inv_score_52l {m : ℕ → ℕ} {q : ℕ} {N : Type*} (C : CovData m q N)
    (hEig : EigBdd fun n => C.toExper.Γ n C.toExper.η₀) :
    AsymptoticStats.BddP (Pb C.toExper C.toExper.η₀)
      (fun n ω => ‖(C.toExper.Γ n C.toExper.η₀)⁻¹ *ᵥ C.toExper.Z n C.toExper.η₀ ω‖) := by
  obtain ⟨Kc, hKc⟩ := exists_inv_mulVec_bound_of_eigBdd hEig
  obtain ⟨c, Cu, hc, hev⟩ := hEig
  have hZ := bddP_score_of_cov (CovData.isCovExper_toExper C) (K := Cu) (hev.mono fun n hn x => (hn x).2)
  have hprod := AsymptoticStats.BddP.mul (AsymptoticStats.BddP.const (P := Pb C.toExper C.toExper.η₀)
    (c := fun _ => Kc) |Kc| fun _ => le_rfl) hZ
  refine hprod.of_abs_le_ae (hKc.mono fun n hn => ae_of_all _ fun ω => ?_)
  rw [abs_norm]
  exact (hn _).trans (le_abs_self _)

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {r' : ℕ} (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')

local notation "PA" => P.augN A hs

local notation "ΔA" => P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq

local notation "CA" => P1ScoreFamily.noisyCov (P.augN A hs) K x (P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq)
  (P1ScoreFamily.natΔ_pos (P.augN A hs) K x σ0sq) σ0sq hσ

include hσ in
/-- **Generic step**: if an estimator `v̂ₙ` on the `h*`-model's scale expands as `Γₙ⋆⁻¹Zₙ⋆ + o_P(1)` under `P⋆`,
then on the working scale `Δₙ⁻¹(ϑ̂ − ϑ₀) = (Δ⋆ₙ/Δₙ) ⊙ v̂ₙ` it expands in the same way. Inputs: `ass:infoeps` of the
working family and of the `h*`-model at the truth (`JetInfoLower`). -/
theorem expand_working_of_star_52l (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.JetInfoLower K x σ0sq)
    (hjetA : (PA).JetInfoLower K x σ0sq) {T : ∀ n, EuclideanSpace ℝ (Fin ((CA).K n)) → Fin (q + 1) → ℝ}
    (hT : ConvP (Pb (CA).covData.toExper (PA).η0) (fun n ω => ‖T n ω -
      ((CA).covData.toExper.Γ n (PA).η0)⁻¹ *ᵥ (CA).covData.toExper.Z n (PA).η0 ω‖)) :
    ConvP (Pb (CA).covData.toExper (PA).η0) (fun n ω =>
      ‖(fun a => (ΔA) n a / P.natΔ K x σ0sq n a * T n ω a) -
        ((CA).covData.toExper.Γ n (PA).η0)⁻¹ *ᵥ (CA).covData.toExper.Z n (PA).η0 ω‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hρ := fun a => P.augN_natΔ_ratio_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK hjet a
  have hEig := (PA).noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjetA hD hxD (PA).η0_mem hjetA
  exact convP_rescale_52l hT (bddP_inv_score_52l (CA).covData hEig) hρ

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(c), branch (ii), the working ML expansion on the working scale**: with the hypotheses of
`semipar_noisy_ii_klfwd_52l` (`ass:identeps` for the `h*`-model in the paper's form), for the working ML with the
nuisance fixed at `η*` or maximised over `H` (`H₁ = {ι(η*,0)}` or `ι(H × {0})`), `Δₙ⁻¹(ϑ̂ − ϑ₀) − Γₙ⋆⁻¹Zₙ⋆ → 0` in
`P⋆`-probability (`Δₙ⁻¹(ϑ̂ − ϑ₀) = (Δ⋆ₙ/Δₙ) ⊙ v̂ₙ`, `v̂ₙ = (S n ω).1`). -/
theorem semipar_noisy_expand_working_ii_52l (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal) :
    let X := (CA).covData.toExper
    ∀ H₁ ∈ ({{A.ι (ηs, 0)}, A.ι '' (H ×ˢ {0})} : Set (Set (P2Vec r'))),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((CA).K n)) → (Fin (q + 1) → ℝ) × P2Vec r',
      MaxSel X.L (Pb X (PA).η0) ((PA).noisyLocSetS (ΔA) σ0sq Θ Sσ) H₁ S →
      ConvP (Pb X (PA).η0) (fun n ω =>
        ‖(fun a => (ΔA) n a / P.natΔ K x σ0sq n a * (S n ω).1 a) - (X.Γ n (PA).η0)⁻¹ *ᵥ X.Z n (PA).η0 ω‖) := by
  intro X H₁ hH₁ S hS
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjet' := P.jetInfoLower_of_infoEpsJet hK hγd hjet
  have hjetA := P.augN_jetInfoLower_of_c1_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK hjet'
  have hml := P.semipar_noisy_ii_klfwd_52l K x σ0sq hσ A hs hU hd hγd hK hD hxD hjet hJ hHc hHv hη₀ hH hηs hΘ hΘU
    hSc hSpos hS0 hkl
  exact P.expand_working_of_star_52l K x σ0sq hσ A hs hU hd hγd hK hD hxD hjet' hjetA
    ((hml.2.2 H₁ hH₁ S hS).1)

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(c), branch (iii), the working ML expansion on the working scale** (designs without large gaps,
`ass:nlnondeg` at the truth): the conclusion of `semipar_noisy_expand_working_ii_52l`. -/
theorem semipar_noisy_expand_working_iii_52l (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt P.η0) {D : Set E} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K x)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal) :
    let X := (CA).covData.toExper
    ∀ H₁ ∈ ({{A.ι (ηs, 0)}, A.ι '' (H ×ˢ {0})} : Set (Set (P2Vec r'))),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((CA).K n)) → (Fin (q + 1) → ℝ) × P2Vec r',
      MaxSel X.L (Pb X (PA).η0) ((PA).noisyLocSetS (ΔA) σ0sq Θ Sσ) H₁ S →
      ConvP (Pb X (PA).η0) (fun n ω =>
        ‖(fun a => (ΔA) n a / P.natΔ K x σ0sq n a * (S n ω).1 a) - (X.Γ n (PA).η0)⁻¹ *ᵥ X.Z n (PA).η0 ω‖) := by
  intro X H₁ hH₁ S hS
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjet' : P.JetInfoLower K x σ0sq := by
    obtain ⟨-, D₂, hDi, Ch, hfill⟩ := hQ
    obtain ⟨a, b, c, e, f⟩ := hnd
    exact P.rawInfo_jet_lower_rep K x σ0sq hσ hd hγd a b c e f hDi hK hfill
  have hjetA := P.augN_jetInfoLower_52f K x σ0sq hσ A hs hd hγd hnd hQ hK
  have hml := P.semipar_noisy_iii_klfwd_52l K x σ0sq hσ A hs hU hd hγd hnd hD hQ hK hJ hHc hHv hη₀ hH hηs hΘ hΘU
    hSc hSpos hS0 hkl
  exact P.expand_working_of_star_52l K x σ0sq hσ A hs hU hd hγd hK hD hQ.1 hjet' hjetA
    ((hml.2.2 H₁ hH₁ S hS).1)

end P1ScoreFamily

end

end MLEJets.Bridge

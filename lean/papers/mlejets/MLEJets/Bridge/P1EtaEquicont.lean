import MLEJets.Bridge.P1MleDerived
import MLEJets.Bridge.L2EtaC1

/-!
# Part 1: asymptotic equicontinuity of `η ↦ Lₙ(0,η)` on `H` (the part of (d3) used by `thm:lk-field`(iv))

`P1ScoreFamily.asymEquicont_L_model`: on the Part 1 model of a jointly `C²` family, for every admissible
`(Uₙ, 𝒰ₙ, H, H₁)` (`AllHyp`) with `int H ≠ ∅`, `η ↦ Lₙ(0,η)` is asymptotically equicontinuous in probability on `H`
under `P_{ϑ₀,η₀}`. This replaces `LkNuisLip` (the Lipschitz part of (d3)) in the `thm:lk-field`(iv) argument
(`AsymptoticStats.unifConv_and_argmax_of_expansion_equicont`). Proof: the `L²` analysis `etaC1_l2` (with the inputs
of `lkTailHS_model`: whitening, (F1), (F5), `HW`, `RegEnv`, `BddOn`, (N) first order, `HC1on`), then the Gaussian
chaos/Morrey bound `AsymptoticStats.asymEquicontInProb_whitenedQuad` with `s = dim N + 2` (as
`p3_asymEquicont_L_of_etaC1`), and the exact identity `Lₙ(0,η) = ½(xᵀNx - tr N) - 𝒦` (`logLik_eq_chaos_sub_kl`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK GaussianLean.L2Compression
open MLEJets.DeriveSup MLEJets.DeriveRes MLEJets.HSAnalysis
open AsymptoticStats (MatC1On dirMat)
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

namespace P1ScoreFamily

section Model

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
  (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset O trE2 kl₁ kl₂

/-- **`η ↦ Lₙ(0,η)` is asymptotically equicontinuous in probability on `H`** for the Part 1 model of a jointly
`C²` family (see the module docstring). -/
theorem asymEquicont_L_model (hJ : P.JointC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp (𝓜).E (𝓜).R U 𝒰 H H₁)
    (hHi : (interior H).Nonempty) :
    AsymptoticStats.AsymEquicontInProb (Pb (𝓜).E (𝓜).E.η₀) (fun n η ω => (𝓜).E.L n 0 η ω) H := by
  obtain ⟨hP, hF1, -, -, -, -, hE, hN, -, -, hB⟩ := hAll
  obtain ⟨h𝒰c, hball, -, hcube, hcpt, hconv, hη₀, -, hsub, -, -⟩ := hP
  obtain ⟨c₁, C₁, hc₁, hF1ev⟩ := hF1
  obtain ⟨Cn, hNev⟩ := hN
  have hHH' : H ⊆ P.H' := fun η hη => hB η hη
  have h𝒰' : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, u ∈ P.locSet (P.Δn K x hx) P.U n :=
    hNev.mono fun n hn u hu => (hn u hu _ hη₀).1
  set Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx
  set C := (P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))
  have hW : (P.rep K x (P.Δn K x hx) Wh).WhitensCov C.Sig Wh.W := (P.cov K x (P.Δn K x hx)).l2Rep_whitens _ _ _
  have hspec : (P.rep K x (P.Δn K x hx) Wh).SpecOn 𝒰 H c₁ C₁ := hF1ev
  obtain ⟨C₀, h5⟩ := l2Rep_HF5 (Wh := Wh) (DrE := P.DrE (P.Δn K x hx)) (D2rE := P.D2rE (P.Δn K x hx))
    (P.hdens K x _ hD hx hxD) (envP1 (P.Δn K x hx) P.m P.Cs)
  have hw : (P.rep K x (P.Δn K x hx) Wh).HW (wN P.γ') := l2Rep_HW P.γ'_gt _
  have h𝒰0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ 𝒰 n :=
    (hball 1).mono fun n hn => hn (Metric.mem_closedBall_self zero_le_one)
  obtain ⟨Nη', kη', Cg, Ck, hC1, hbd⟩ := etaC1_l2 hW rfl h𝒰0 hcpt hconv hHi hη₀ hc₁ hspec h5 hw
    (P.rep_RegEnv K x _ Wh) (P.rep_BddOn K x _ Wh h𝒰' hHH') (P.rep_HN1on K x _ Wh h𝒰' hHH')
    (P.rep_HC1on K x _ Wh h𝒰' hHH' hJ)
  set s : ℝ := (Module.finrank ℝ N : ℝ) + 2 with hs
  have hs0 : 0 ≤ s := by positivity
  set bE := Module.finBasis ℝ N
  set Cb : ℝ := ∑ i, ‖bE i‖
  have hb1 : ∀ i, ‖bE i‖ ≤ Cb := fun i =>
    Finset.single_le_sum (f := fun i => ‖bE i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  set Cm : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (2 * (|Cg| * Cb ^ 2))) ^ s + ENNReal.ofReal (|Ck| * Cb) ^ s with hCm
  have hCm : Cm ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg hs0 ENNReal.ofReal_ne_top,
    ENNReal.rpow_ne_top_of_nonneg hs0 ENNReal.ofReal_ne_top⟩
  have hbd' : ∀ᶠ n in atTop, ∀ η ∈ H, ∀ i,
      AsymptoticStats.chaosMom s (dirMat (Nη' n η) (bE i)) (kη' n η (bE i)) ≤ Cm := by
    filter_upwards [hbd] with n hn η hη i
    obtain ⟨h1, h2⟩ := hn η hη (bE i)
    have hbi := hb1 i
    have hbi0 := norm_nonneg (bE i)
    refine add_le_add (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)) hs0)
      (ENNReal.rpow_le_rpow ?_ hs0)
    · have : Cg * ‖bE i‖ ^ 2 ≤ |Cg| * Cb ^ 2 :=
        (mul_le_mul_of_nonneg_right (le_abs_self Cg) (by positivity)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbi0 hbi 2) (abs_nonneg _))
      linarith
    · rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self Ck) hbi0).trans
        (mul_le_mul_of_nonneg_left hbi (abs_nonneg _))))
  have key := AsymptoticStats.asymEquicontInProb_whitenedQuad (P := Pb (𝓜).E (𝓜).E.η₀) (k := K)
    (y := fun n ω => ω) (fun n => measurable_id.aemeasurable)
    (Sg := fun n => C.Sig n 0 C.η₀) (B := fun n => C.wh n C.η₀) (fun n => Measure.map_id)
    (fun n => (C.Sig_pd n 0 C.η₀).posSemidef) (fun n => C.wh_whiten n C.η₀) Measure.addHaar bE hconv
    hcpt hHi hC1 (s := s) (by rw [hs]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Module.finrank ℝ N)])
    (by rw [hs]; linarith) hCm hbd'
  refine key.congr_ae fun n => Eventually.of_forall fun ω η _ => ?_
  exact (C.logLik_eq_chaos_sub_kl n 0 η ω).trans (sub_eq_add_neg _ _)

end Model

end P1ScoreFamily

end MLEJets.Bridge

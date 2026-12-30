import MLEJets.Bridge.RemlAffKFix0_53f

/-!
# `cor:reml` clause F for the affine-link Matérn model: admissibility of the profile term at `η₀` (53f)

Paper: `supp/tool_lik.tex` l.357–361 (the profile term `D_n`: `|∂_{u_a}D_n| ≤ C r₀ σ(∂_{u_a}R_{u,η}) → 0` by (F2)).

* `affRepK_53f`: the representation of `affModelK s` (envelopes `e^s·Δ·affEnv(κₙ)`), the one whose (E) holds on the
  near region (`affModelK_hypE_near`).
* **`affK_dadm_fix0_53f`**: `Dpr` is eventually admissible on the near part `× {η₀}` (`MeanData.dAdm_Dpr_ev_L4`
  with (F1) from the Loewner bracket, (E) on `P2near(4, box)`, (F2) at `η₀`, `EnvInt` from `RegL4`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open GaussianLean.Skeleton.LK MLEJets.MeanE
open scoped ENNReal Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- The `L²` representation of `affModelK s` (envelopes `e^s·Δ·affEnv(κₙ)`). -/
abbrev affRepK_53f (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) :=
  (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyRepM L K xd
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ
      (affDrE a η0 L ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
      (affD2rE a η0 L ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
      (fun n b z => Real.exp s * ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b *
        affEnv a η0 L σ0sq (affKap ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) L
          ((2 * β0 - d) / 16)) n b z))

set_option maxHeartbeats 4000000 in
/-- **The profile term `Dpr` is eventually admissible on the near part `× {η₀}`** (no named input; `s` large, as
in the ML theorem `affFamilyK_nlbeta_c_raw_51m`). -/
theorem affK_dadm_fix0_53f (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    (hsτ : max |tlo| |thi| + 4 + 6 ≤ s)
    (hsσ : (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s + 1)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk) :
    ∃ D' : ℕ → (Fin (2 + 1) → ℝ) → P2Vec r → ℝ, DAdm D' (fun n => {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
        P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (fun n => {v : P2Vec (2 + 1) |
            rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}) n})
        ({η0} : Set (P2Vec r)) ∧ ∀ᶠ n in atTop, D' n = Dm.Dpr n := by
  subst hDm
  set M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  set R := affRepK_53f a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ
  have hβ0 : 0 < β0 := by
    have h1 := P.dim_lt
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have e : P.β0 = β0 := rfl
    rw [e] at h1; linarith
  have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
  have hLt := affNat_L_tendsto hd L K hL hK hβ0
  set Bv : Fin (2 + 1) → ℝ := ![max |tlo| |thi| + 4, max blo bhi + 1,
      σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1] with hBv
  set 𝒰 : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈ P2near M 1 L 4 (P2box Δ Bv) n} with h𝒰
  set Un : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
      P2near M 1 L 2 (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n} with hUn
  have hW : R.WhitensCov (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Sig
      (P.noisyBase L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ).W :=
    P.noisyRepM_whitens L K xd Δ _ σ0sq hσ _ _ _
  -- (F1) on `𝒰 × {η₀}` from the bracket
  obtain ⟨cb, Cb, hcb, hbr⟩ := affModelK_bracket_near4H_52j a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn Bv
    (H := {η0}) (alo := a η0) (ahi := a η0) (ha η0) le_rfl
    (fun η hη => by rw [Set.mem_singleton_iff.1 hη]; exact ⟨le_rfl, le_rfl⟩)
  have hspec : R.SpecOn 𝒰 ({η0} : Set (P2Vec r)) cb Cb :=
    R53f.specOn_of_bracket_53f hW (hbr.mono fun n hn u hu η hη x => hn u hu η hη x)
  -- (E) on `𝒰 × {η₀}`
  have hE : R.HE 𝒰 ({η0} : Set (P2Vec r)) := by
    have h := affModelK_hypE_near a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
      (calU := P2box Δ Bv) (T0 := Bv 0) (T2 := Bv 2 / σ0sq) (by simpa [hBv] using hsτ) (by simpa [hBv] using hsσ)
      (Eventually.of_forall fun n u hu => ⟨hu 0, by
        rw [abs_div, abs_of_pos hσ]; exact div_le_div_of_nonneg_right (hu 2) hσ.le⟩)
    have e4 : (2 * 2 : ℝ) = 4 := by norm_num
    exact h.mono fun n hn u hu η hη => hn (WithLp.toLp 2 u) (by rw [e4]; exact hu) η hη
  -- (F2) at `η₀`: that of `affL2RepNat` (same symbol derivatives)
  have hF2 : R.HF2 ({η0} : Set (P2Vec r)) :=
    (affL2Rep_localM_nat a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill).1
  have hrm : ∀ n u η, AEStronglyMeasurable (R.r n u η) (R.ν n) := fun n u η => by
    refine (measurable_fun_sum ?_ measurable_const).aestronglyMeasurable
    exact ((((Real.measurable_exp.comp (P.meas _ _)).div (Real.measurable_exp.comp (P.meas _ _))).sub_const
      1).comp measurable_fst)
  have hdm' : ∀ n b u η, AEStronglyMeasurable (R.dr n b u η) (R.ν n) := fun n b u η =>
    (measurable_affDr a η0 L _ σ0sq n u η b).aestronglyMeasurable
  have hεb : (0 : ℝ) ≤ (2 * β0 - d) / 16 := by linarith
  have hI : ∀ᶠ n in atTop, R.EnvInt n :=
    L2Rep.envInt_of_regL4 (affL2RepK_regL4 a ha hdm hmβ Wq τ0 η0 s L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ hD hxD
      (affKap Δ L ((2 * β0 - d) / 16)) (fun n => affKap_nonneg Δ L hεb n) (fun n => affKap_le Δ L _ n))
  have hr0 : ∀ᶠ n in atTop, ∀ η ∈ ({η0} : Set (P2Vec r)),
      Integrable (fun x => |R.r n 0 η x| * chrW (R.φ n) x) (R.ν n) := by
    refine Eventually.of_forall fun n η hη => ?_
    rw [Set.mem_singleton_iff.1 hη]
    have hz : ∀ x, R.r n 0 R.η₀ x = 0 := fun x => R.r_zero n x
    have e : (fun x => |R.r n 0 η0 x| * chrW (R.φ n) x) = fun _ => (0 : ℝ) := funext fun x => by
      rw [show η0 = R.η₀ from rfl, hz x, abs_zero, zero_mul]
    rw [e]; exact integrable_zero _ _ _
  have hU : ∀ᶠ n in atTop, Un n ⊆ 𝒰 n := by
    filter_upwards [hLt.eventually_gt_atTop 0] with n hLn u hu
    refine ⟨fun b => rawV_near_box hσ hslo hΘr n u hu.1 hu.2 b, ?_⟩
    have h2 : |Δ n 1 * u 1| < 2 / L n := hu.2
    have h24 : 2 / L n ≤ 4 / L n := div_le_div_of_nonneg_right (by norm_num) hLn.le
    exact lt_of_lt_of_le h2 h24
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ⊆ 𝒰 n := fun T => by
    filter_upwards [rawNear_ball_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn Θr
      hΘ0 T, hU] with n h1 h2
    exact h1.trans h2
  exact (meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk).dAdm_Dpr_ev_L4
    hW rfl hcb hspec hE hF2 hrm hdm' hI hr0 hball hU

end MLEJets.NlBetaW

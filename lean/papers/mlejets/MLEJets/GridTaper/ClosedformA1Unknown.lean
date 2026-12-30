import MLEJets.GridTaper.ClosedformCLT
import MLEJets.GridTaper.Delta3Unknown
import MLEJets.GridTaper.Companion5bMeas
import MLEJets.Bridge.GridCompanion5bMaternHB
import GaussianLean.Matrices.InverseDiagLimit
import MLEJets.GammaSD4Log
import MLEJets.GridTaper.ClosedformABundle
import MLEJets.Bridge.GridCompanion5bPilot
/-!
# `cor:closedform` (a1) with the smoothness unknown: Matérn range, `d = 4`

With `ν` unknown the spectral moment estimator of the companion (Theorem 5(b)) fits the two-function Matérn basis
`b_j(ω; β') = (α_r² + |ω|²)^{-(β'+j)}` (`β' = ν' + d/2`) together with `β`, and returns `(μ̂₀, μ̂₁, β̂)`
(`gnStep`). The range estimator is the plug-in

  `α̃² = α_r² − μ̂₁/(β̂ μ̂₀)`.

* `bJ1β`, **`thm5b'_bJ1β`**: companion `Thm5b'` for this `J = 1` family, any design (HB from joint measurability).
* **`regC2_bJ1β`**: the companion's regularity `RegC2` for this family (any interval), so it is no longer an input.
* `gnStep_measurable`, `thetaHatC_measurable`: measurability of the one-step output (general).
* `tendsto_log_pow_mul_h4`: `log(1/h)^k h⁴ → 0` (general).
* **`closedform_a1_d4_unknown`**: on the Matérn `d = 4` grid model, for any measurable pilot with the companion's
  pilot rate, `G_{e,c}` is positive definite, `(G_{e,c}⁻¹)₁₁ = 1`, and
  `√D_{N,11}(α̃² − α₀²) ⇒ N(0, κ_χ/β²)`: the same norming and the same limit law as with `ν` known
  (`closedform_a_d4_clt`). The leading coefficient `μ̂₀` is off by `2μ₀(β̂ − β) log N = O_P(h²log(1/h))`, which is
  `o_P(log(1/h)^{-1/2})`, the rate of `μ̂₁`, so it does not enter (`Delta3.delta3_recentred`).

* `closedform_a1_d4_unknown_ratio`: the same with the companion's gridded ratio pilot (`η = 3/8`), no pilot input.
* **`closedform_a1_d4_unknown_bound`**: the ML bound with `ν` unknown, `(J_h⁻¹)_{αα}` (`thm:gammaS` Whittle
  information of `(τ, α², β)`), satisfies `(J_h⁻¹)_{αα} J_{h,αα} → 1` (equal to the known-`ν` bound `1/J_{h,αα}` to
  first order: decoupling) and `(J_h⁻¹)_{αα}/var_N → eff_tap`.
* **`closedform_a1_d4_unknown_bundle`**: CLT ∧ bound equivalence ∧ bound/var → eff_tap ∧ `0 < eff_tap ≤ 1` ∧ `< 1`
  unless flat.

Remaining input: the companion's Assumption 4 (`AssD`) for the family `bJ1β` (a hypothesis of the companion's
Theorem 5(b) itself).

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean ProbabilityTheory AsymptoticStats Microergodic
open GaussianLean.Poisson
open scoped RealInnerProductSpace

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (N : ℕ)

/-- **Measurability of the Gauss–Newton step** `(β̃, y) ↦ gnStep`, given HB. -/
theorem gnStep_measurable (hB : ∀ j m, Measurable fun β' => Bh D bβ N β' j m) :
    Measurable fun z : ℝ × (Fin (D.n N) → ℝ) => gnStep D bβ N z.1 z.2 := by
  have hB1 : ∀ j m, Measurable fun z : ℝ × (Fin (D.n N) → ℝ) => Bh D bβ N z.1 j m :=
    fun j m => (hB j m).comp measurable_fst
  have hdB : ∀ j m, Measurable fun z : ℝ × (Fin (D.n N) → ℝ) => dBh D bβ N z.1 j m :=
    fun j m => (measurable_deriv (fun β'' => Bh D bβ N β'' j m)).comp measurable_fst
  have ha : ∀ m, Measurable fun z : ℝ × (Fin (D.n N) → ℝ) =>
      (fun m j => Bh D bβ N z.1 j m / Bh D bβ N z.1 0 m) m :=
    fun m => measurable_pi_iff.2 fun j => (hB1 j m).div (hB1 0 m)
  have hmu : Measurable fun z : ℝ × (Fin (D.n N) → ℝ) => muTilde D bβ N z.1 z.2 := by
    simp only [muTilde_eq]
    exact measurable_lsPgram' _ _ ha (fun m => hB1 0 m) measurable_snd
  have hg : ∀ m, Measurable fun z : ℝ × (Fin (D.n N) → ℝ) => gradm D bβ N (muTilde D bβ N z.1 z.2) z.1 m := by
    intro m
    refine measurable_snoc (measurable_pi_iff.2 fun j => (hB1 j m).div (hB1 0 m)) ?_
    refine Finset.measurable_sum _ fun j _ => ?_
    exact (((measurable_pi_apply j).comp hmu).mul (hdB j m)).div (hB1 0 m)
  have hZ : ∀ m, Measurable fun z : ℝ × (Fin (D.n N) → ℝ) => Zk D bβ N z.1 z.2 m :=
    fun m => ((measurable_coefVal_normSq (D.w N m)).comp measurable_snd).div (hB1 0 m)
  have hm : ∀ m, Measurable fun z : ℝ × (Fin (D.n N) → ℝ) =>
      mk D bβ N z.1 (muTilde D bβ N z.1 z.2) z.1 m := by
    intro m
    refine Finset.measurable_sum _ fun j _ => ?_
    exact (((measurable_pi_apply j).comp hmu).mul (hB1 j m)).div (hB1 0 m)
  unfold gnStep
  refine (measurable_snoc hmu measurable_fst).add ?_
  refine measurable_mulVec' (measurable_matrix_inv.comp (measurable_gramOn _ hg)) ?_
  exact Finset.measurable_sum _ fun m _ => ((hZ m).sub (hm m)).smul (hg m)

/-- Measurability of the recentred output `θ̂^c`, given HB. -/
theorem thetaHatC_measurable (β : ℝ) (hB : ∀ j m, Measurable fun β' => Bh D bβ N β' j m) :
    Measurable fun z : ℝ × (Fin (D.n N) → ℝ) => thetaHatC D bβ N β z.1 z.2 := by
  have hgn := gnStep_measurable D bβ N hB
  refine measurable_pi_iff.2 fun i => ?_
  unfold thetaHatC
  by_cases hi : i = 0
  · subst hi
    simp only [Function.update_self]
    have h0 := (measurable_pi_apply 0).comp hgn
    have hl := (measurable_pi_apply (Fin.last _)).comp hgn
    exact h0.sub (((h0.const_mul 2).mul (hl.sub_const β)).mul_const _)
  · simp only [Function.update_of_ne hi]
    exact (measurable_pi_apply i).comp hgn

end Microergodic.C5b

namespace MLEJets.ClosedformA1Unknown

/-- `log(1/h)^k h⁴ → 0` as `h → 0⁺` (general). -/
theorem tendsto_log_pow_mul_h4 {h : ℕ → ℝ} (hpos : ∀ N, 0 < h N) (h0 : Tendsto h atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun N => Real.log (1 / h N) ^ k * h N ^ 4) atTop (𝓝 0) := by
  have h0' : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall hpos⟩
  have ht : Tendsto (fun N => (1 / h N) ^ 4) atTop atTop := by
    have : Tendsto (fun N => (h N)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp h0'
    exact (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp (this.congr fun N => by simp [one_div])
  have H := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp ht
  have H' := H.const_mul ((4 : ℝ) ^ k)⁻¹
  rw [mul_zero] at H'
  refine H'.congr fun N => ?_
  have hh := hpos N
  simp only [Function.comp_apply, one_mul, add_zero, Real.log_pow]
  field_simp
  ring

end MLEJets.ClosedformA1Unknown

namespace MLEJets.Bridge.MaternGrid

namespace MaternParams

variable {d : ℕ} (P : MaternParams d)

/-- The `J = 1` Matérn basis as a family in `β' = ν' + d/2`: `b_j(ω; β') = (α_r² + |ω|²)^{-(β'+j)}`. -/
def bJ1β : ℝ → Fin 2 → Freq d → ℝ := fun β' j ω => (P.a' ^ 2 + ‖ω‖ ^ 2) ^ (-(β' + (j : ℕ)))

lemma bJ1β_pw : P.bJ1β P.pw = P.bJ1 := rfl

/-- HB for the `J = 1` Matérn family, any design. -/
theorem measurable_Bh_bJ1β (D : Microergodic.GridDesign d 1) :
    ∀ N j m, Measurable fun β' => Microergodic.C5b.Bh D P.bJ1β N β' j m :=
  Microergodic.C5b.measurable_Bh_of_joint D fun _ =>
    (measurable_const.add ((continuous_norm.measurable.comp measurable_snd).pow_const 2)).pow
      (measurable_fst.add_const _).neg

/-- **Companion Theorem 5(b) for the `J = 1` Matérn family**, any design and parameters. -/
theorem thm5b'_bJ1β (D : Microergodic.GridDesign d 1) {eβ ℓ : ℝ → Fin (1 + 1) → Freq d → ℝ}
    {f : Freq d → ℝ} {μ : Fin (1 + 1) → ℝ} {β : ℝ} {γ : Fin (1 + 1) → ℝ} {γR lo hi : ℝ} :
    Microergodic.C5b.Thm5b' D P.bJ1β eβ ℓ f μ β γ γR lo hi :=
  Microergodic.C5b.thm5b'_of_HB (P.measurable_Bh_bJ1β D)

lemma gramDiag_aE_castSucc {J : ℕ} (D : Microergodic.GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (N : ℕ)
    (μ : Fin (J + 1) → ℝ) (β : ℝ) (j : Fin (J + 1)) :
    gramDiag (D.K N) (Microergodic.C5b.aE D bβ N μ β) j.castSucc =
      gramDiag (D.K N) ((Microergodic.C5b.withBasis D (bβ β)).a N) j := by
  simp [gramDiag, Microergodic.C5b.aE, Microergodic.C5b.snoc_castSucc]

/-- **Deterministic rates for the unknown-`ν` delta method**, from a lower bound `c_β ≤ D_{N,ββ} h⁴`, an upper bound
`D_{N,11} ≤ C log(1/h)` and `L_N² ≤ 4 log(1/h)²` (general). -/
theorem rates_of_bounds {h D11 Dbb L : ℕ → ℝ} (hpos : ∀ N, 0 < h N) (h0 : Tendsto h atTop (𝓝 0))
    {cb C : ℝ} (hcb : 0 < cb) (hlow : ∀ᶠ N in atTop, cb ≤ Dbb N * h N ^ 4)
    (hup : ∀ᶠ N in atTop, 0 ≤ D11 N ∧ D11 N ≤ C * Real.log (1 / h N))
    (hLb : ∀ᶠ N in atTop, L N ^ 2 ≤ 4 * Real.log (1 / h N) ^ 2) :
    Tendsto Dbb atTop atTop ∧ Tendsto (fun N => D11 N / Dbb N) atTop (𝓝 0) ∧
      Tendsto (fun N => D11 N * L N ^ 2 / Dbb N) atTop (𝓝 0) ∧
      Tendsto (fun N => L N ^ 2 / Dbb N) atTop (𝓝 0) := by
  have l1 := MLEJets.ClosedformA1Unknown.tendsto_log_pow_mul_h4 hpos h0 1
  have l2 := MLEJets.ClosedformA1Unknown.tendsto_log_pow_mul_h4 hpos h0 2
  have l3 := MLEJets.ClosedformA1Unknown.tendsto_log_pow_mul_h4 hpos h0 3
  have hDpos : ∀ᶠ N in atTop, 0 < Dbb N := hlow.mono fun N hN => by
    have := hpos N
    by_contra hc
    push Not at hc
    have : Dbb N * h N ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
    linarith
  -- `X / Dbb ≤ X h⁴ / cb` for `X ≥ 0`
  have key : ∀ᶠ N in atTop, ∀ X : ℝ, 0 ≤ X → X / Dbb N ≤ X * h N ^ 4 / cb := by
    filter_upwards [hlow, hDpos] with N hN hD X hX
    have hh := hpos N
    rw [div_le_div_iff₀ hD hcb]
    nlinarith [mul_le_mul_of_nonneg_left hN hX]
  have hℓ : ∀ᶠ N in atTop, 0 ≤ Real.log (1 / h N) := by
    have : ∀ᶠ N in atTop, h N ≤ 1 := h0.eventually (ge_mem_nhds one_pos)
    filter_upwards [this] with N hN
    exact Real.log_nonneg (by rw [le_div_iff₀ (hpos N)]; linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0' : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall hpos⟩
    have ht : Tendsto (fun N => cb * (h N ^ 4)⁻¹) atTop atTop := by
      have : Tendsto (fun N => (h N ^ 4)) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => Set.mem_Ioi.2 (by have := hpos N; positivity)⟩
        simpa using h0.pow 4
      exact (tendsto_inv_nhdsGT_zero.comp this).const_mul_atTop hcb
    refine tendsto_atTop_mono' atTop ?_ ht
    filter_upwards [hlow] with N hN
    have hh : 0 < h N ^ 4 := by have := hpos N; positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hh]; exact hN
  · have hb := (l1.const_mul C).div_const cb
    rw [mul_zero, zero_div] at hb
    refine squeeze_zero' ?_ ?_ hb
    · filter_upwards [hup, hDpos] with N hN hD; exact div_nonneg hN.1 hD.le
    · filter_upwards [hup, key, hℓ] with N hN hk hl
      refine (hk _ hN.1).trans ?_
      have hh : 0 ≤ h N ^ 4 := by have := hpos N; positivity
      refine div_le_div_of_nonneg_right ?_ hcb.le
      calc D11 N * h N ^ 4 ≤ C * Real.log (1 / h N) * h N ^ 4 := mul_le_mul_of_nonneg_right hN.2 hh
        _ = _ := by ring
  · have hb := ((l3.const_mul (4 * C)).div_const cb)
    rw [mul_zero, zero_div] at hb
    refine squeeze_zero' ?_ ?_ hb
    · filter_upwards [hup, hDpos] with N hN hD; exact div_nonneg (mul_nonneg hN.1 (sq_nonneg _)) hD.le
    · filter_upwards [hup, key, hℓ, hLb] with N hN hk hl hL
      refine (hk _ (mul_nonneg hN.1 (sq_nonneg _))).trans ?_
      have hh : 0 ≤ h N ^ 4 := by have := hpos N; positivity
      refine div_le_div_of_nonneg_right ?_ hcb.le
      have hC : 0 ≤ C * Real.log (1 / h N) := hN.1.trans hN.2
      calc D11 N * L N ^ 2 * h N ^ 4 ≤ (C * Real.log (1 / h N)) * (4 * Real.log (1 / h N) ^ 2) * h N ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul hN.2 hL (sq_nonneg _) hC) hh
        _ = _ := by ring
  · have hb := ((l2.const_mul 4).div_const cb)
    rw [mul_zero, zero_div] at hb
    refine squeeze_zero' ?_ ?_ hb
    · filter_upwards [hDpos] with N hD; exact div_nonneg (sq_nonneg _) hD.le
    · filter_upwards [key, hLb] with N hk hL
      refine (hk _ (sq_nonneg _)).trans ?_
      have hh : 0 ≤ h N ^ 4 := by have := hpos N; positivity
      refine div_le_div_of_nonneg_right ?_ hcb.le
      calc L N ^ 2 * h N ^ 4 ≤ 4 * Real.log (1 / h N) ^ 2 * h N ^ 4 := mul_le_mul_of_nonneg_right hL hh
        _ = _ := by ring

/-! ### The regularity `RegC2` for the `J = 1` Matérn family -/

/-- `∂_β^r A^{-(β+j)} = (−log A)^r A^{-(β+j)}`, `A > 0` (general). -/
lemma iteratedDeriv_rpow_neg_add {A : ℝ} (hA : 0 < A) (j : ℝ) (r : ℕ) :
    iteratedDeriv r (fun b : ℝ => A ^ (-(b + j))) = fun b => (-Real.log A) ^ r * A ^ (-(b + j)) := by
  induction r with
  | zero => funext b; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext b
    have h1 : HasDerivAt (fun b : ℝ => -(b + j)) (-1) b := ((hasDerivAt_id b).add_const j).neg
    have h2 := (h1.const_rpow hA).const_mul ((-Real.log A) ^ n)
    rw [h2.deriv]
    ring

lemma contDiff_add_norm_sq_rpow {A : ℝ} (hA : 0 < A) (s : ℝ) :
    ContDiff ℝ 2 (fun ω : Freq d => (A + ‖ω‖ ^ 2) ^ s) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun ω => by
    have : 0 < A + ‖ω‖ ^ 2 := by positivity
    exact this.ne'

/-- **`RegC2` for the `J = 1` Matérn family** `bJ1β`, `e ≡ 1`, `f = fC`, any interval. -/
theorem regC2_bJ1β (lo hi : ℝ) : Microergodic.C5b.RegC2 P.bJ1β (fun _ => eJ1) P.fC lo hi := by
  have ha : 0 < P.a' ^ 2 := pow_pos P.a'_pos 2
  have hα : 0 < P.α0 ^ 2 := pow_pos P.α0_pos 2
  refine ⟨fun _ _ i => ?_, fun β' _ j => ?_, ?_, fun β' _ r _ j => ?_⟩
  · have : Microergodic.C5b.dirExt (eJ1 (d := d) i) = fun _ => 1 := rfl
    rw [this]; exact contDiffOn_const
  · exact (contDiff_add_norm_sq_rpow ha _).contDiffOn
  · have e : P.fC = fun ω => P.μM 0 * (P.α0 ^ 2 + ‖ω‖ ^ 2) ^ (-P.pw) := by
      funext ω; rw [P.fC_eq, P.bM_eq]
    rw [e]
    exact (contDiff_const.mul (contDiff_add_norm_sq_rpow hα _)).contDiffOn
  · have e : (fun ω : Freq d => iteratedDeriv r (fun β'' => P.bJ1β β'' j ω) β') =
        fun ω => (-Real.log (P.a' ^ 2 + ‖ω‖ ^ 2)) ^ r * (P.a' ^ 2 + ‖ω‖ ^ 2) ^ (-(β' + (j : ℕ))) := by
      funext ω
      have hA : 0 < P.a' ^ 2 + ‖ω‖ ^ 2 := by positivity
      exact congrFun (iteratedDeriv_rpow_neg_add hA ((j : ℕ) : ℝ) r) β'
    rw [e]
    refine (ContDiff.mul ?_ (contDiff_add_norm_sq_rpow ha _)).contDiffOn
    refine (ContDiff.neg ?_).pow r
    exact (contDiff_const.add (contDiff_norm_sq ℝ)).log fun ω => by
      have : 0 < P.a' ^ 2 + ‖ω‖ ^ 2 := by positivity
      exact this.ne'


section Main

variable (P : MaternParams 4) {L K₀ c : ℝ} {χ : Freq 4 → ℝ} {Dd : Set (Freq 4)}
  {Ω : ℕ → Type} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (Pr N)]
  {Ω' : Type} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **`cor:closedform` (a1) with `ν` unknown, Matérn range in `d = 4`.** The companion estimator with the
`β`-family `bJ1β` returns `(μ̂₀, μ̂₁, β̂)` (`gnStep`, pilot `β̃` with the companion's pilot rate). Then
`G_{e,c}` is positive definite, `(G_{e,c}⁻¹)₁₁ = 1` (the boundary coordinate decouples), and the plug-in
`α̃² = α_r² − μ̂₁/(β̂ μ̂₀)` satisfies `√D_{N,11}(α̃² − α₀²) ⇒ N(0, κ_χ/β²)`, with the norming `D_{N,11}` of the
known-`ν` design: the same limit as `closedform_a_d4_clt`. Remaining inputs: `AssD` for `bJ1β` (a hypothesis of the
companion's Theorem 5(b); `RegC2` is `regC2_bJ1β`) and the pilot. -/
theorem closedform_a1_d4_unknown
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    {ℓ : ℝ → Fin 2 → Freq 4 → ℝ} {lo hi : ℝ}
    (A : Microergodic.C5b.AssD P.bJ1β (fun _ => eJ1) ℓ lo hi P.pw γJ1 4)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N))
    (βt : (N : ℕ) → (Fin ((P.compDesign1 L K₀ c χ).n N) → ℝ) → ℝ) (hβm : ∀ N, Measurable (βt N))
    (hβr : IsLittleOP Pr atTop (fun N ω => βt N (ξ N ω).ofLp - P.pw)
      (Microergodic.C5b.pilotRateH (P.compDesign1 L K₀ c χ)))
    {Y : Ω' → EuclideanSpace ℝ (Fin 3)}
    (hY : HasLaw Y (multivariateGaussian 0 ((P.μJ1 0 ^ 2 * kappaChi χ L) •
      (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ℓ P.pw 0) P.pw γJ1 c)⁻¹)) P') :
    (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ℓ P.pw 0) P.pw γJ1 c).PosDef ∧
    (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ℓ P.pw 0) P.pw γJ1 c)⁻¹ 1 1 = 1 ∧
    ∃ W : Ω' → ℝ,
      TendstoInDistribution (fun N ω => Real.sqrt (gramDiag ((P.compDesign1 L K₀ c χ).K N)
          ((P.compDesign1 L K₀ c χ).a N) 1) *
          ((P.a' ^ 2 - Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp 1 /
            (Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp 2 *
             Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp 0))
            - P.α0 ^ 2)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (kappaChi χ L / P.pw ^ 2).toNNReal) P' := by
  classical
  have M := P.gridModel_matern_J1 (by norm_num) (by norm_num) hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
  obtain ⟨hpd, hββ, hclt, -⟩ := P.thm5b'_bJ1β (P.compDesign1 L K₀ c χ) (eβ := fun _ => eJ1) (ℓ := ℓ) (f := P.fC) (μ := P.μJ1)
    (β := P.pw) (γ := γJ1) (γR := 4) (lo := lo) (hi := hi) (P.regC2_bJ1β lo hi) M A
  have hclt' := hclt Ω mΩ Pr ξ hξ βt hβm hβr Ω' mΩ' P' Y hY
  -- `(G_{e,c}⁻¹)₁₁ = 1`
  have hb : Microergodic.C5b.bdry (d := 4) γJ1 1 := by
    show γJ1 (1 : Fin 2) = ((4 : ℕ) : ℝ) / 2
    simp [γJ1]; norm_num
  have hinv : (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ℓ P.pw 0) P.pw γJ1 c)⁻¹ 1 1 = 1 := by
    refine GaussianLean.DecoupledInverse.inv_apply_self_of_posDef_col hpd 1 ?_ ?_
    · simp [Microergodic.C5b.gridGec, hb]
    · intro b hb'
      simp [Microergodic.C5b.gridGec, hb, hb']
  refine ⟨hpd, hinv, ?_⟩
  -- the rates
  set d3 : ℕ → Fin 3 → ℝ := fun N j => gramDiag ((P.compDesign1 L K₀ c χ).K N) (Microergodic.C5b.aE (P.compDesign1 L K₀ c χ) P.bJ1β N P.μJ1 P.pw) j
    with hd3
  have e0 : ∀ N, d3 N 0 = gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) 0 := fun N =>
    gramDiag_aE_castSucc (P.compDesign1 L K₀ c χ) P.bJ1β N P.μJ1 P.pw 0
  have e1 : ∀ N, d3 N 1 = gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) 1 := fun N =>
    gramDiag_aE_castSucc (P.compDesign1 L K₀ c χ) P.bJ1β N P.μJ1 P.pw 1
  have hγ0 : γJ1 (0 : Fin 2) < ((4 : ℕ) : ℝ) / 2 := by simp [γJ1]
  have hγ1 : γJ1 (1 : Fin 2) = ((4 : ℕ) : ℝ) / 2 := by simp [γJ1]; norm_num
  have hd1 : Tendsto (fun N => d3 N 1) atTop atTop := by
    simp only [e1]; exact M.gramDiag_boundary_tendsto 1 hγ1
  have hd0 : Tendsto (fun N => d3 N 0) atTop atTop := by
    simp only [e0]
    obtain ⟨c0, hc0', hlow⟩ := M.diag_rate_interior 0 hγ0
    refine tendsto_atTop_mono' atTop hlow ?_
    have hh0' : Tendsto P.h atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall fun N => P.hh N⟩
    have hinv : Tendsto (fun N => P.h N ^ (-(4 : ℝ))) atTop atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).comp hh0'
    have e4 : (2 * γJ1 (0 : Fin 2) - ((4 : ℕ) : ℝ)) = -4 := by simp [γJ1]
    refine (hinv.const_mul_atTop hc0').congr fun N => ?_
    rw [e4]; rfl
  have h10 : Tendsto (fun N => d3 N 1 / d3 N 0) atTop (𝓝 0) := by
    simp only [e0, e1]; exact P.gramDiag_ratio_tendsto_zero M
  -- lower bound for `D_{N,ββ}`
  set I := ∫ u in Metric.closedBall (0 : Freq 4) (c * π),
    (2 * Real.log (‖u‖ / (c * π)) - Microergodic.C5b.Lc (eJ1 (d := 4) 0) (ℓ P.pw 0) P.pw u) ^ 2 with hI
  have hμ0 : 0 < P.μJ1 0 := by simp only [μJ1, Matrix.cons_val_zero]; exact exp_pos _
  have hββ' : Tendsto (fun N => d3 N 2 / (P.μJ1 0 ^ 2 * (1 / 2) * (L / (2 * π * P.h N)) ^ 4 * I)) atTop (𝓝 1) :=
    hββ
  have hI0 : 0 ≤ I := setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun u _ => sq_nonneg _
  have hIpos : 0 < I := by
    rcases hI0.lt_or_eq with h | h
    · exact h
    exfalso
    have hz : (fun N => d3 N 2 / (P.μJ1 0 ^ 2 * (1 / 2) * (L / (2 * π * P.h N)) ^ 4 * I)) = fun _ => 0 := by
      funext N; rw [← h]; simp
    rw [hz] at hββ'
    have := tendsto_nhds_unique hββ' tendsto_const_nhds
    norm_num at this
  set cb := P.μJ1 0 ^ 2 * (1 / 2) * (L / (2 * π)) ^ 4 * I / 2 with hcb
  have hcbpos : 0 < cb := by rw [hcb]; positivity
  have hlow : ∀ᶠ N in atTop, cb ≤ d3 N 2 * P.h N ^ 4 := by
    filter_upwards [hββ'.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with N hN
    have hh := P.hh N
    have hden : 0 < P.μJ1 0 ^ 2 * (1 / 2) * (L / (2 * π * P.h N)) ^ 4 * I := by positivity
    rw [lt_div_iff₀ hden] at hN
    have e : P.μJ1 0 ^ 2 * (1 / 2) * (L / (2 * π * P.h N)) ^ 4 * I * P.h N ^ 4 = 2 * cb := by
      rw [hcb]; field_simp
    nlinarith [pow_pos hh 4]
  obtain ⟨Cu, hCu, hup⟩ := M.diag_rate_boundary_upper 1 hγ1
  have hup' : ∀ᶠ N in atTop, 0 ≤ d3 N 1 ∧ d3 N 1 ≤ Cu * Real.log (1 / P.h N) := by
    filter_upwards [hup] with N hN
    rw [e1]; exact ⟨Finset.sum_nonneg fun k _ => sq_nonneg _, hN⟩
  -- `L_N = log(cπ/h)`
  set LN : ℕ → ℝ := fun N => Real.log (Microergodic.C5b.Nh (P.compDesign1 L K₀ c χ) N) with hLN
  have hLb : ∀ᶠ N in atTop, LN N ^ 2 ≤ 4 * Real.log (1 / P.h N) ^ 2 := by
    have hℓ : Tendsto (fun N => Real.log (1 / P.h N)) atTop atTop := by
      have h0' : Tendsto P.h atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall fun N => P.hh N⟩
      have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h0')
      exact this.congr fun N => by simp [one_div]
    filter_upwards [hℓ.eventually_ge_atTop |Real.log (c * π)|] with N hN
    have hh := P.hh N
    have e : LN N = Real.log (c * π) + Real.log (1 / P.h N) := by
      rw [hLN]
      show Real.log (c * π / P.h N) = _
      rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
    rw [e]
    have h1 := abs_le.1 (le_refl |Real.log (c * π)|)
    have h2 := neg_abs_le (Real.log (c * π))
    have h3 := le_abs_self (Real.log (c * π))
    nlinarith
  obtain ⟨hd2, h12, hL1, hL2⟩ := rates_of_bounds (fun N => P.hh N) hh0 hcbpos hlow hup' hLb
  have hd : ∀ j, Tendsto (fun N => d3 N j) atTop atTop := by
    intro j; fin_cases j
    · exact hd0
    · exact hd1
    · exact hd2
  -- the delta method
  have hS : ((P.μJ1 0 ^ 2 * kappaChi χ L) •
      (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ℓ P.pw 0) P.pw γJ1 c)⁻¹).PosSemidef :=
    hpd.inv.posSemidef.smul (mul_nonneg (sq_nonneg _) (kappaChi_nonneg χ hL.le))
  have hB := P.measurable_Bh_bJ1β (P.compDesign1 L K₀ c χ)
  have hof : ∀ N, Measurable fun x : EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)) => x.ofLp := fun N =>
    (PiLp.continuous_ofLp 2 _).measurable
  have hθm : ∀ N, AEMeasurable (fun ω => (WithLp.toLp 2 (Microergodic.C5b.thetaHatC (P.compDesign1 L K₀ c χ) P.bJ1β N P.pw
      (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) : EuclideanSpace ℝ (Fin 3))) (Pr N) := fun N =>
    ((PiLp.continuous_toLp 2 _).measurable.comp ((Microergodic.C5b.thetaHatC_measurable (P.compDesign1 L K₀ c χ) P.bJ1β N P.pw
      (hB N)).comp (((hβm N).comp (hof N)).prodMk (hof N)))).comp_aemeasurable (hξ N).aemeasurable
  have hxm : ∀ N, AEMeasurable (fun ω => (WithLp.toLp 2 (Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
      (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) : EuclideanSpace ℝ (Fin 3))) (Pr N) := fun N =>
    ((PiLp.continuous_toLp 2 _).measurable.comp ((Microergodic.C5b.gnStep_measurable (P.compDesign1 L K₀ c χ) P.bJ1β N
      (hB N)).comp (((hβm N).comp (hof N)).prodMk (hof N)))).comp_aemeasurable (hξ N).aemeasurable
  have hp := P.pw_pos
  have hθ0 : (WithLp.toLp 2 (Microergodic.C5b.snoc P.μJ1 P.pw) : EuclideanSpace ℝ (Fin 3)) 0 = P.μJ1 0 := rfl
  have hθ1 : (WithLp.toLp 2 (Microergodic.C5b.snoc P.μJ1 P.pw) : EuclideanSpace ℝ (Fin 3)) 1 = P.μJ1 1 := rfl
  have hθ2 : (WithLp.toLp 2 (Microergodic.C5b.snoc P.μJ1 P.pw) : EuclideanSpace ℝ (Fin 3)) 2 = P.pw := rfl
  obtain ⟨W, hW, hWlaw⟩ := AsymptoticStats.Delta3.delta3_recentred (P.a' ^ 2)
    (θ := WithLp.toLp 2 (Microergodic.C5b.snoc P.μJ1 P.pw))
    (θc := fun N ω => WithLp.toLp 2 (Microergodic.C5b.thetaHatC (P.compDesign1 L K₀ c χ) P.bJ1β N P.pw
      (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
    (x := fun N ω => Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp)
    (d := d3) (L := LN) (by rw [hθ0]; exact hμ0.ne') (by rw [hθ2]; exact hp.ne') hd h10 h12 hL1 hL2 hS hY
    hclt' hθm hxm
    (fun N ω => by
      simp only [Microergodic.C5b.thetaHatC, Function.update_self, hθ2]; rfl)
    (fun N ω => by
      simp only [Microergodic.C5b.thetaHatC]
      rw [Function.update_of_ne (by decide)])
    (fun N ω => by
      simp only [Microergodic.C5b.thetaHatC]
      rw [Function.update_of_ne (by decide)])
  refine ⟨W, ?_, ?_⟩
  · convert hW using 1
    funext N ω
    rw [e1]
    simp only [AsymptoticStats.Delta3.ratio3, hθ0, hθ1, hθ2]
    rw [P.range_eq_mu hp]
    rfl
  · have hs0 : Microergodic.C5b.snoc P.μJ1 P.pw 0 = P.μJ1 0 := rfl
    have hs2 : Microergodic.C5b.snoc P.μJ1 P.pw 2 = P.pw := rfl
    convert hWlaw using 3
    simp only [hθ0, hθ2, Matrix.smul_apply, hinv, smul_eq_mul, mul_one, hs0, hs2]
    field_simp

/-- **(a1) with `ν` unknown, with the companion's gridded ratio pilot** (`η = 3/8`): the same conclusion as
`closedform_a1_d4_unknown` with `β̃ = ratioPilot`, whose rate is conclusion 4 of the companion's Theorem 5(b). -/
theorem closedform_a1_d4_unknown_ratio
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    {ℓ : ℝ → Fin 2 → Freq 4 → ℝ} {lo hi : ℝ}
    (A : Microergodic.C5b.AssD P.bJ1β (fun _ => eJ1) ℓ lo hi P.pw γJ1 4)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N))
    {Y : Ω' → EuclideanSpace ℝ (Fin 3)}
    (hY : HasLaw Y (multivariateGaussian 0 ((P.μJ1 0 ^ 2 * kappaChi χ L) •
      (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ℓ P.pw 0) P.pw γJ1 c)⁻¹)) P') :
    (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ℓ P.pw 0) P.pw γJ1 c).PosDef ∧
    (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ℓ P.pw 0) P.pw γJ1 c)⁻¹ 1 1 = 1 ∧
    ∃ W : Ω' → ℝ,
      TendstoInDistribution (fun N ω => Real.sqrt (gramDiag ((P.compDesign1 L K₀ c χ).K N)
          ((P.compDesign1 L K₀ c χ).a N) 1) *
          ((P.a' ^ 2 - Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) (3 / 8) N (ξ N ω).ofLp) (ξ N ω).ofLp 1 /
            (Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) (3 / 8) N (ξ N ω).ofLp) (ξ N ω).ofLp 2 *
             Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) (3 / 8) N (ξ N ω).ofLp) (ξ N ω).ofLp 0))
            - P.α0 ^ 2)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (kappaChi χ L / P.pw ^ 2).toNNReal) P' := by
  have M := P.gridModel_matern_J1 (by norm_num) (by norm_num) hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
  obtain ⟨-, -, -, hpil⟩ := P.thm5b'_bJ1β (P.compDesign1 L K₀ c χ) (eβ := fun _ => eJ1) (ℓ := ℓ) (f := P.fC)
    (μ := P.μJ1) (β := P.pw) (γ := γJ1) (γR := 4) (lo := lo) (hi := hi) (P.regC2_bJ1β lo hi) M A
  have hp : (2 : ℝ) < P.pw := by unfold pw; have := P.ν_pos; norm_num; linarith
  have hη1 : ((4 : ℕ) : ℝ) / (8 * P.pw) < 3 / 8 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; push_cast; nlinarith
  have hη2 : (3 / 8 : ℝ) < min (1 / 2) (1 - ((4 : ℕ) : ℝ) / (4 * min (Microergodic.C5b.gam1 γJ1 4) 2)) := by
    simp [Microergodic.C5b.gam1, γJ1]; norm_num
  exact P.closedform_a1_d4_unknown hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid A ξ hξ _
    (fun N => measurable_ratioPilot _ _ N) (hpil (3 / 8) hη1 hη2 Ω mΩ Pr ξ hξ) hY

end Main

section Bound

variable (P : MaternParams 4) {L K₀ c : ℝ} {χ : Freq 4 → ℝ} {Dd : Set (Freq 4)}

/-- **The bound side of (a1) with `ν` unknown, Matérn `d = 4`.** `J_h = Jh 4 |D| α₀² β` is the Whittle information
of `(τ, α², β)` (`thm:gammaS`, smoothness unknown). Then
1. `(J_h⁻¹)_{αα} · J_{h,αα} → 1`: the ML bound for `α²` with `ν` unknown equals, to first order, the bound
   `1/J_{h,αα}` with `ν` known (`α²` decouples from `τ` and `β`, `thm:gammaS`(b), `(Γ⁻¹)_{αα} = 1`);
2. `(J_h⁻¹)_{αα} / var_N → eff_tap`, `var_N = (κ_χ/β²)/D_{N,11}` the asymptotic variance of the spectral moment
   estimator (`closedform_a1_d4_unknown`, and also with `ν` known, `closedform_a_d4_clt`). -/
theorem closedform_a1_d4_unknown_bound
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0) (hDf : volume Dd ≠ ⊤)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k) :
    Tendsto (fun n => (MLEJets.Partials19b.Jh 4 (volume.real Dd) (P.α0 ^ 2) P.pw (P.h n))⁻¹ 1 1 *
      MLEJets.Partials19b.Jh 4 (volume.real Dd) (P.α0 ^ 2) P.pw (P.h n) 1 1) atTop (𝓝 1) ∧
    Tendsto (fun n => (MLEJets.Partials19b.Jh 4 (volume.real Dd) (P.α0 ^ 2) P.pw (P.h n))⁻¹ 1 1 /
      (kappaChi χ L / P.pw ^ 2 / gramDiag ((P.compDesign1 L K₀ c χ).K n) ((P.compDesign1 L K₀ c χ).a n) 1))
      atTop (𝓝 (TaperEff.effTap volume χ Dd)) := by
  obtain ⟨-, -, -, hp2, hp4, hV⟩ := taper_facts hχs hχc hχD hχ0 hDf
  have heff : 0 < TaperEff.effTap volume χ Dd := by unfold TaperEff.effTap; positivity
  have hκ := TaperEff.kappaChi_eq_effTap χ L Dd hV hp2 hp4
  have M := P.gridModel_matern_J1 (by norm_num) (by norm_num) hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
  have hp := P.pw_pos
  have hβ : (4 : ℝ) < 2 * P.pw := by unfold pw; have := P.ν_pos; norm_num; linarith
  have hα : 0 < P.α0 ^ 2 := pow_pos (P.a'_pos.trans P.a'_lt_α0) 2
  have hh' : Tendsto P.h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall fun N => P.hh N⟩
  obtain ⟨hnorm, hpd, hρ, hJ11⟩ := MLEJets.Partials19b.gammaS_b_d4_final hV hβ hα (fun n => P.hh n) hh'
  set J := fun n => MLEJets.Partials19b.Jh 4 (volume.real Dd) (P.α0 ^ 2) P.pw (P.h n) with hJ
  -- eventually positive diagonal: `normd J i i → 1` forces `J_ii > 0`
  have hdiag : ∀ᶠ n in atTop, ∀ i, 0 < J n i i := by
    refine eventually_all.2 fun i => ?_
    have h1 : GaussianLean.gamma4 (MLEJets.Partials19b.rho0 4 P.pw) i i = 1 := by
      fin_cases i <;> simp [GaussianLean.gamma4]
    have := hnorm i i
    rw [h1] at this
    filter_upwards [this.eventually (isOpen_ne.mem_nhds one_ne_zero)] with n hn
    by_contra hneg
    push Not at hneg
    apply hn
    simp [MLEJets.Partials19b.normd, Real.sqrt_eq_zero'.2 hneg]
    exact Or.inr (Real.sqrt_eq_zero'.2 hneg)
  have hnormM : Tendsto (fun n => GaussianLean.DecoupledInverse.normalize (J n)) atTop
      (𝓝 (GaussianLean.gamma4 (MLEJets.Partials19b.rho0 4 P.pw))) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => (hnorm i k).congr fun n => ?_
    rw [GaussianLean.DecoupledInverse.normalize_apply]
    simp [MLEJets.Partials19b.normd, one_div]
    rfl
  have t1 := GaussianLean.DecoupledInverse.tendsto_inv_apply_mul hdiag hnormM hpd.det_pos.ne' 1
  rw [(GaussianLean.gamma4_inv hρ).2] at t1
  refine ⟨t1, ?_⟩
  -- the rates
  set V := volume.real Dd
  set κ := kappaChi χ L
  set e := TaperEff.effTap volume χ Dd
  have hℓ : Tendsto (fun n => Real.log (1 / P.h n)) atTop atTop := by
    have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hh')
    exact this.congr fun N => by simp [one_div]
  have t3 := P.gramDiag_J1_div_log_d4 M
  have t2 := hJ11.inv₀ one_ne_zero
  rw [inv_one] at t2
  have hpi := Real.pi_pos
  have hκpos : 0 < κ := by rw [hκ]; positivity
  have hlim := ((t1.mul t2).mul (t3.mul_const (16 * π ^ 2 / (κ * V))))
  have hval : 1 * 1 * (L ^ 4 / (16 * π ^ 2) * (16 * π ^ 2 / (κ * V))) = e := by
    rw [hκ]; field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  have hD11 : ∀ᶠ n in atTop, 0 < gramDiag ((P.compDesign1 L K₀ c χ).K n) ((P.compDesign1 L K₀ c χ).a n) 1 :=
    (M.gramDiag_boundary_tendsto 1 (by simp [MaternParams.γJ1]; norm_num)).eventually_gt_atTop 0
  filter_upwards [hdiag, hℓ.eventually_gt_atTop 0, hD11] with n hn hl hd
  have hJ1 := hn 1
  simp only [hJ] at hJ1 ⊢
  field_simp

end Bound

section Bundle

variable (P : MaternParams 4) {L K₀ c : ℝ} {χ : Freq 4 → ℝ} {Dd : Set (Freq 4)}
  {Ω : ℕ → Type} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (Pr N)]
  {Ω' : Type} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **`cor:closedform` (a1), Matérn range `d = 4`, smoothness unknown, bundled**: with the ratio pilot, the
spectral moment estimator `α̃² = α_r² − μ̂₁/(β̂μ̂₀)` satisfies `√D_{N,11}(α̃² − α₀²) ⇒ N(0, κ_χ/β²)`; the ML bound
with `ν` unknown, `(J_h⁻¹)_{αα}`, is `1/J_{h,αα}` to first order; and bound/variance `→ eff_tap`, `0 < eff_tap ≤ 1`,
`< 1` unless the taper is flat. Remaining input: `AssD` (companion Assumption 4) for the family `bJ1β`. -/
theorem closedform_a1_d4_unknown_bundle
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0) (hD : MeasurableSet Dd) (hDf : volume Dd ≠ ⊤)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    {ℓ : ℝ → Fin 2 → Freq 4 → ℝ} {lo hi : ℝ}
    (A : Microergodic.C5b.AssD P.bJ1β (fun _ => eJ1) ℓ lo hi P.pw γJ1 4)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N))
    {Y : Ω' → EuclideanSpace ℝ (Fin 3)}
    (hY : HasLaw Y (multivariateGaussian 0 ((P.μJ1 0 ^ 2 * kappaChi χ L) •
      (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ℓ P.pw 0) P.pw γJ1 c)⁻¹)) P') :
    (∃ W : Ω' → ℝ,
      TendstoInDistribution (fun N ω => Real.sqrt (gramDiag ((P.compDesign1 L K₀ c χ).K N)
          ((P.compDesign1 L K₀ c χ).a N) 1) *
          ((P.a' ^ 2 - Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) (3 / 8) N (ξ N ω).ofLp) (ξ N ω).ofLp 1 /
            (Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) (3 / 8) N (ξ N ω).ofLp) (ξ N ω).ofLp 2 *
             Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) (3 / 8) N (ξ N ω).ofLp) (ξ N ω).ofLp 0))
            - P.α0 ^ 2)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (kappaChi χ L / P.pw ^ 2).toNNReal) P') ∧
    Tendsto (fun n => (MLEJets.Partials19b.Jh 4 (volume.real Dd) (P.α0 ^ 2) P.pw (P.h n))⁻¹ 1 1 *
      MLEJets.Partials19b.Jh 4 (volume.real Dd) (P.α0 ^ 2) P.pw (P.h n) 1 1) atTop (𝓝 1) ∧
    Tendsto (fun n => (MLEJets.Partials19b.Jh 4 (volume.real Dd) (P.α0 ^ 2) P.pw (P.h n))⁻¹ 1 1 /
      (kappaChi χ L / P.pw ^ 2 / gramDiag ((P.compDesign1 L K₀ c χ).K n) ((P.compDesign1 L K₀ c χ).a n) 1))
      atTop (𝓝 (TaperEff.effTap volume χ Dd)) ∧
    0 < TaperEff.effTap volume χ Dd ∧ TaperEff.effTap volume χ Dd ≤ 1 ∧
    ((¬ ∀ᵐ x ∂(volume.restrict Dd), χ x ^ 2 = (∫ y, χ y ^ 2) / volume.real Dd) →
      TaperEff.effTap volume χ Dd < 1) := by
  obtain ⟨-, -, H⟩ := P.closedform_a1_d4_unknown_ratio hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid A ξ hξ hY
  obtain ⟨B1, B2⟩ := P.closedform_a1_d4_unknown_bound (K₀ := K₀) (c := c) hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD
    hχ0 hDf hgrid
  obtain ⟨i2, i4, hoff, hp2, hp4, hV⟩ := taper_facts hχs hχc hχD hχ0 hDf
  have heff : 0 < TaperEff.effTap volume χ Dd := by unfold TaperEff.effTap; positivity
  exact ⟨H, B1, B2, heff, TaperEff.effTap_le_one hD hDf hV i2 i4 hoff,
    fun hflat => MLEJets.ClosedformSmall.effTap_lt_one hD hDf hV i2 i4 hoff hflat⟩

end Bundle

end MaternParams

end MLEJets.Bridge.MaternGrid

import MLEJets.GridTaper.Companion5bThm5bHB
import MLEJets.Bridge.GridCompanion5bMaternHB
/-!
# Companion Theorem 5(b) with the fallback estimator, without the measurability hypothesis HB

The companion paper's Assumption 4 (`ass:D`, `AssD`) constrains the basis `b_j(·; β')` only for `β'` in the open
interval `𝓑 = (lo, hi)`, while the one-step estimator evaluates the basis at the random pilot `β̃`, which may leave `𝓑`.
`thm5b'_of_HB` therefore asks the measurability of `β' ↦ B^h_j(k; β')` on all of `ℝ` (HB).

Here:
* **`measurable_uncurry_assD`**: Assumption 4 alone (`assC.meas` and `smooth_beta`) gives the joint measurability
  of `(β', ω) ↦ b_j(ω; β')` on `𝓑 × ℝ^d` (Carathéodory: measurable in `ω`, continuous in `β'`);
  **`measurable_Bh_on`**: hence `β' ↦ B^h_j(k; β')` is measurable on `𝓑`.
* `clampB lo hi b₀ x`: `x` if `x ∈ 𝓑`, the fixed value `b₀ ∈ 𝓑` otherwise; `clampFam`: the basis family read through
  `clampB`. `clampFam` agrees with `bβ` on `𝓑`, so it satisfies `AssD`, `RegC2`, `GridModelPaper` iff `bβ` does, and is
  jointly measurable on all of `ℝ × ℝ^d`: HB holds for it (`HB_clampFam`).
* `isLittleOP_clampB`: a pilot with `β̃ - β = o_P(r_N)`, `r_N` eventually bounded, keeps its rate after the
  fallback (`P(β̃ ∉ 𝓑) → 0`).
* **`Thm5bFallback`**: companion Theorem 5(b) (with the paper's regularity `RegC2`, as in `Thm5b'`) for the
  **fallback estimator**: the one-step estimator from `β̃` when `β̃ ∈ 𝓑`, from the fixed `b₀ ∈ 𝓑` otherwise.
  Conclusions (1), (2), (4) are those of `Thm5b`, (3) is the CLT for the fallback estimator, for every measurable
  pilot with the pilot rate.
* **`thm5bFallback`**: `Thm5bFallback` holds, with no HB hypothesis (proof: `thm5b'_of_HB` for `clampFam`).

All class 1 (no `sorry`, no `axiom`).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

/-! ### Joint measurability from Assumption 4 -/

/-- **Assumption 4 gives joint measurability on `𝓑 × ℝ^d`**: `(β', ω) ↦ b_j(ω; β')`, `β' ∈ (lo, hi)`, is measurable
(measurable in `ω` by `assC.meas`, continuous in `β'` by `smooth_beta`). -/
theorem measurable_uncurry_assD {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {lo hi β : ℝ} {γ : Fin (J + 1) → ℝ}
    {γR : ℝ} (hD : AssD bβ eβ ℓ lo hi β γ γR) (j : Fin (J + 1)) :
    Measurable (Function.uncurry fun (s : Ioo lo hi) (ω : Freq d) => bβ s j ω) := by
  refine measurable_uncurry_of_continuous_of_measurable (fun ω => ?_) (fun s => (hD.assC s s.2).meas j)
  exact continuousOn_iff_continuous_domRestrict.1 ((hD.smooth_beta j ω).continuousOn)

/-! ### The fallback value -/

/-- `x` if `x ∈ (lo, hi)`, the fixed value `b₀` otherwise. -/
def clampB (lo hi b₀ x : ℝ) : ℝ := if x ∈ Ioo lo hi then x else b₀

/-- The basis family read through `clampB`. -/
def clampFam (lo hi b₀ : ℝ) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) : ℝ → Fin (J + 1) → Freq d → ℝ :=
  fun x => bβ (clampB lo hi b₀ x)

lemma clampB_of_mem {lo hi b₀ x : ℝ} (hx : x ∈ Ioo lo hi) : clampB lo hi b₀ x = x := ite_eq_left hx

lemma clampB_mem {lo hi b₀ : ℝ} (hb₀ : b₀ ∈ Ioo lo hi) (x : ℝ) : clampB lo hi b₀ x ∈ Ioo lo hi := by
  unfold clampB; split_ifs with h
  · exact h
  · exact hb₀

lemma measurable_clampB (lo hi b₀ : ℝ) : Measurable (clampB lo hi b₀) :=
  Measurable.ite measurableSet_Ioo measurable_id measurable_const

lemma clampFam_of_mem {lo hi b₀ x : ℝ} {bβ : ℝ → Fin (J + 1) → Freq d → ℝ} (hx : x ∈ Ioo lo hi) :
    clampFam lo hi b₀ bβ x = bβ x := by
  simp [clampFam, clampB_of_mem hx]

/-- **HB for the clamped family**, from Assumption 4 alone. -/
theorem HB_clampFam (D : GridDesign d J) {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {lo hi β : ℝ}
    {γ : Fin (J + 1) → ℝ} {γR b₀ : ℝ} (hD : AssD bβ eβ ℓ lo hi β γ γR) (hb₀ : b₀ ∈ Ioo lo hi) :
    ∀ N j m, Measurable fun β' => Bh D (clampFam lo hi b₀ bβ) N β' j m := by
  refine measurable_Bh_of_joint D fun j => ?_
  have hcl : Measurable fun p : ℝ × Freq d => ((⟨clampB lo hi b₀ p.1, clampB_mem hb₀ p.1⟩ : Ioo lo hi), p.2) :=
    (((measurable_clampB lo hi b₀).comp measurable_fst).subtype_mk).prodMk measurable_snd
  exact (measurable_uncurry_assD hD j).comp hcl

/-- **`β' ↦ B^h_j(k; β')` is measurable on `𝓑`** (Assumption 4 alone). -/
theorem measurable_Bh_on (D : GridDesign d J) {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {lo hi β : ℝ}
    {γ : Fin (J + 1) → ℝ} {γR : ℝ} (hD : AssD bβ eβ ℓ lo hi β γ γR) (N : ℕ) (j : Fin (J + 1))
    (m : Fin d → ℤ) : Measurable fun s : Ioo lo hi => Bh D bβ N s j m := by
  have hb₀ : β ∈ Ioo lo hi := hD.mem
  have H := (HB_clampFam (b₀ := β) D hD hb₀ N j m).comp (measurable_subtypeVal (p := (· ∈ Ioo lo hi)))
  have e : (fun s : Ioo lo hi => Bh D bβ N s j m) =
      (fun β' => Bh D (clampFam lo hi β bβ) N β' j m) ∘ Subtype.val := by
    funext s
    simp only [Function.comp, Bh, clampFam, clampB_of_mem s.2]
  rw [e]; exact H

/-! ### Families agreeing on `𝓑` -/

section agree

variable {lo hi : ℝ} {bβ bβ' : ℝ → Fin (J + 1) → Freq d → ℝ}

lemma eventuallyEq_of_agree (hE : ∀ x ∈ Ioo lo hi, bβ' x = bβ x) {x : ℝ} (hx : x ∈ Ioo lo hi)
    (j : Fin (J + 1)) (ω : Freq d) :
    (fun y => bβ' y j ω) =ᶠ[𝓝 x] fun y => bβ y j ω := by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [hE y hy]

lemma iteratedDeriv_agree (hE : ∀ x ∈ Ioo lo hi, bβ' x = bβ x) {x : ℝ} (hx : x ∈ Ioo lo hi) (r : ℕ)
    (j : Fin (J + 1)) :
    (fun ω => iteratedDeriv r (fun y => bβ' y j ω) x) = fun ω => iteratedDeriv r (fun y => bβ y j ω) x := by
  funext ω
  exact (eventuallyEq_of_agree hE hx j ω).iteratedDeriv_eq r

lemma deriv_agree (hE : ∀ x ∈ Ioo lo hi, bβ' x = bβ x) {x : ℝ} (hx : x ∈ Ioo lo hi) (j : Fin (J + 1)) :
    (fun ω => deriv (fun y => bβ' y j ω) x) = fun ω => deriv (fun y => bβ y j ω) x := by
  funext ω
  exact (eventuallyEq_of_agree hE hx j ω).deriv_eq

/-- `AssD` only sees the family on `𝓑`. -/
theorem AssD.of_agree {eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (hD : AssD bβ eβ ℓ lo hi β γ γR) (hE : ∀ x ∈ Ioo lo hi, bβ' x = bβ x) : AssD bβ' eβ ℓ lo hi β γ γR where
  mem := hD.mem
  assC := fun x hx => by rw [hE x hx]; exact hD.assC x hx
  assC_unif := fun K hK hKc => by
    obtain ⟨M, c₁, c₂, C, hc, H⟩ := hD.assC_unif K hK hKc
    exact ⟨M, c₁, c₂, C, hc, fun x hx => by rw [hE x (hK hx)]; exact H x hx⟩
  ell_C2 := hD.ell_C2
  ell_even := hD.ell_even
  ell_unif := hD.ell_unif
  smooth_beta := fun j ω => (hD.smooth_beta j ω).congr fun x hx => by rw [hE x hx]
  deriv_bdd := fun K hK hKc => by
    obtain ⟨C, H⟩ := hD.deriv_bdd K hK hKc
    refine ⟨C, fun x hx r hr j ω => ?_⟩
    have := congrFun (iteratedDeriv_agree hE (hK hx) r j) ω
    rw [this]; exact H x hx r hr j ω
  deriv_symbol := fun K hK hKc => by
    obtain ⟨C, H⟩ := hD.deriv_symbol K hK hKc
    refine ⟨C, fun x hx r hr a ha j ω hω => ?_⟩
    rw [iteratedDeriv_agree hE (hK hx) r j]; exact H x hx r hr a ha j ω hω
  log_expansion := fun K hK hKc => by
    obtain ⟨C, H⟩ := hD.log_expansion K hK hKc
    refine ⟨C, fun x hx a ha j ω hω => ?_⟩
    have e : (fun ω => deriv (fun y => bβ' y j ω) x - (-2 * Real.log ‖ω‖ + dirExt (ℓ x j) ω) * bβ' x j ω) =
        fun ω => deriv (fun y => bβ y j ω) x - (-2 * Real.log ‖ω‖ + dirExt (ℓ x j) ω) * bβ x j ω := by
      funext ω
      rw [congrFun (deriv_agree hE (hK hx) j) ω, hE x (hK hx)]
    rw [e]; exact H x hx a ha j ω hω

/-- `RegC2` only sees the family on `𝓑`. -/
theorem RegC2.of_agree {eβ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ} (hR : RegC2 bβ eβ f lo hi)
    (hE : ∀ x ∈ Ioo lo hi, bβ' x = bβ x) : RegC2 bβ' eβ f lo hi where
  e_C2 := hR.e_C2
  b_C2 := fun x hx j => by rw [hE x hx]; exact hR.b_C2 x hx j
  f_C2 := hR.f_C2
  dbeta_C2 := fun x hx r hr j => by rw [iteratedDeriv_agree hE hx r j]; exact hR.dbeta_C2 x hx r hr j

variable (D : GridDesign d J)

lemma Bh_agree (hE : ∀ x ∈ Ioo lo hi, bβ' x = bβ x) {x : ℝ} (hx : x ∈ Ioo lo hi) (N : ℕ) :
    Bh D bβ' N x = Bh D bβ N x := by
  funext j m; unfold Bh; rw [hE x hx]

lemma dBh_agree (hE : ∀ x ∈ Ioo lo hi, bβ' x = bβ x) {x : ℝ} (hx : x ∈ Ioo lo hi) (N : ℕ) :
    dBh D bβ' N x = dBh D bβ N x := by
  funext j m
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [Bh_agree D hE hy]

lemma aE_agree (hE : ∀ x ∈ Ioo lo hi, bβ' x = bβ x) {β : ℝ} (hβ : β ∈ Ioo lo hi) (N : ℕ)
    (μ : Fin (J + 1) → ℝ) : aE D bβ' N μ β = aE D bβ N μ β := by
  funext m
  simp only [aE, lamh, hE β hβ, Bh_agree D hE hβ, dBh_agree D hE hβ]

lemma gradm_agree (hE : ∀ x ∈ Ioo lo hi, bβ' x = bβ x) {x : ℝ} (hx : x ∈ Ioo lo hi) (N : ℕ)
    (μt : Fin (J + 1) → ℝ) : gradm D bβ' N μt x = gradm D bβ N μt x := by
  funext m
  simp only [gradm, Bh_agree D hE hx, dBh_agree D hE hx]

lemma mk_agree (hE : ∀ x ∈ Ioo lo hi, bβ' x = bβ x) {x : ℝ} (hx : x ∈ Ioo lo hi) (N : ℕ)
    (μt : Fin (J + 1) → ℝ) : mk D bβ' N x μt x = mk D bβ N x μt x := by
  funext m
  simp only [mk, Bh_agree D hE hx]

lemma Zk_agree (hE : ∀ x ∈ Ioo lo hi, bβ' x = bβ x) {x : ℝ} (hx : x ∈ Ioo lo hi) (N : ℕ)
    (y : Fin (D.n N) → ℝ) : Zk D bβ' N x y = Zk D bβ N x y := by
  funext m
  simp only [Zk, Bh_agree D hE hx]

lemma gnStep_agree (hE : ∀ x ∈ Ioo lo hi, bβ' x = bβ x) {x : ℝ} (hx : x ∈ Ioo lo hi) (N : ℕ)
    (y : Fin (D.n N) → ℝ) : gnStep D bβ' N x y = gnStep D bβ N x y := by
  have e0 : ∀ b b' : Fin (J + 1) → Freq d → ℝ, b = b' →
      (withBasis D b).est N y = (withBasis D b').est N y := by rintro b b' rfl; rfl
  have e : muTilde D bβ' N x y = muTilde D bβ N x y := e0 _ _ (hE x hx)
  simp only [gnStep, e, gradm_agree D hE hx, mk_agree D hE hx, Zk_agree D hE hx]

lemma thetaHatC_agree (hE : ∀ x ∈ Ioo lo hi, bβ' x = bβ x) {x : ℝ} (hx : x ∈ Ioo lo hi) (N : ℕ) (β : ℝ)
    (y : Fin (D.n N) → ℝ) : thetaHatC D bβ' N β x y = thetaHatC D bβ N β x y := by
  simp only [thetaHatC, gnStep_agree D hE hx]

end agree

/-! ### The pilot rate survives the fallback -/

/-- If `X_i - β = o_P(r_i)` with `r_i` eventually bounded by `1` and `β ∈ (lo, hi)`, then the fallback
`clampB X_i - β = o_P(r_i)` (it differs from `X_i - β` only on `{X_i ∉ (lo, hi)}`). -/
theorem isLittleOP_clampB {ι : Type*} {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} {l : Filter ι} {X : ∀ i, Ω i → ℝ} {r : ι → ℝ} {lo hi b₀ β : ℝ}
    (hX : IsLittleOP P l (fun i ω => X i ω - β) r) (hr : ∀ᶠ i in l, ‖r i‖ ≤ 1) (hβ : β ∈ Ioo lo hi) :
    IsLittleOP P l (fun i ω => clampB lo hi b₀ (X i ω) - β) r := by
  set δ := min (β - lo) (hi - β)
  have hδ : 0 < δ := lt_min (by linarith [hβ.1]) (by linarith [hβ.2])
  intro ε hε
  have hA := hX ε hε
  have hB := hX (δ / 2) (by linarith)
  refine tendsto_zero_of_eventually_le (by simpa using hA.add hB) (hr.mono fun i hi1 => ?_)
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hω
  simp only [mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_cases hB' : δ / 2 * ‖r i‖ < ‖X i ω - β‖
  · exact Or.inr hB'
  · left
    push Not at hB'
    have hle : |X i ω - β| < δ := by
      rw [← Real.norm_eq_abs]
      calc ‖X i ω - β‖ ≤ δ / 2 * ‖r i‖ := hB'
        _ ≤ δ / 2 * 1 := mul_le_mul_of_nonneg_left hi1 (by linarith)
        _ < δ := by linarith
    have hmem : X i ω ∈ Ioo lo hi := by
      rw [abs_lt] at hle
      constructor
      · linarith [min_le_left (β - lo) (hi - β)]
      · linarith [min_le_right (β - lo) (hi - β)]
    rwa [clampB_of_mem hmem] at hω

/-- The pilot rate `h^{d/4}{log(1/h)}^{-3/2}` is eventually at most `1` (`0 < h → 0`). -/
lemma pilotRateH_le_one (D : GridDesign d J) (hpos : ∀ N, 0 < D.h N) (ht : Tendsto D.h atTop (𝓝 0)) :
    ∀ᶠ N in atTop, ‖pilotRateH D N‖ ≤ 1 := by
  have hev : ∀ᶠ N in atTop, D.h N < Real.exp (-1) := ht.eventually (gt_mem_nhds (Real.exp_pos _))
  filter_upwards [hev] with N hN
  have h0 := hpos N
  have h1 : D.h N ≤ 1 := hN.le.trans (by
    have : Real.exp (-1) ≤ Real.exp 0 := Real.exp_le_exp.2 (by norm_num)
    simpa using this)
  have hL : 1 ≤ Real.log (1 / D.h N) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ h0]
    have := Real.exp_pos 1
    calc Real.exp 1 * D.h N ≤ Real.exp 1 * Real.exp (-1) := mul_le_mul_of_nonneg_left hN.le this.le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have a1 : D.h N ^ ((d : ℝ) / 4) ≤ 1 := Real.rpow_le_one h0.le h1 (by positivity)
  have a2 : Real.log (1 / D.h N) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have b1 : 0 ≤ D.h N ^ ((d : ℝ) / 4) := Real.rpow_nonneg h0.le _
  have b2 : 0 ≤ Real.log (1 / D.h N) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  rw [pilotRateH, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg b1 b2)]
  calc _ ≤ 1 * 1 := mul_le_mul a1 a2 b2 zero_le_one
    _ = 1 := one_mul 1

/-! ### The statement and its proof -/

/-- **Companion Theorem 5(b) for the fallback estimator** (with the paper's regularity `RegC2`). For every fixed
fallback value `b₀ ∈ 𝓑`, under the assumptions of Theorem 4 on the grid: (1) `G_{e,c}` is positive definite;
(2) the `ββ` information asymptotics; (3) for every pilot (a statistic) with `β̃ - β = o_P(h^{d/4}{log(1/h)}^{-3/2})`,
the one-step estimator started at `β̃` if `β̃ ∈ 𝓑` and at `b₀` otherwise satisfies
`D^{e 1/2}_N(μ̂^c_0 - μ_0, μ̂_1 - μ_1, …, μ̂_J - μ_J, β̂ - β) ⇒ N(0, μ_0²κ_χ G_{e,c}⁻¹)`;
(4) the gridded ratio pilot satisfies the pilot condition in the paper's tuning range. -/
def Thm5bFallback (D : GridDesign d J) (bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (f : Freq d → ℝ)
    (μ : Fin (J + 1) → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR lo hi : ℝ) : Prop :=
  ∀ b₀ ∈ Ioo lo hi, RegC2 bβ eβ f lo hi →
  GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR → AssD bβ eβ ℓ lo hi β γ γR →
    (gridGec (eβ β) (ℓ β 0) β γ D.c).PosDef ∧
    Tendsto (fun N => gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) /
        (μ 0 ^ 2 * (1 / 2) * (D.L / (2 * π * D.h N)) ^ d *
          ∫ u in closedBall (0 : Freq d) (D.c * π),
            (2 * Real.log (‖u‖ / (D.c * π)) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2)) atTop (𝓝 1) ∧
    (∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
      [∀ N, IsProbabilityMeasure (P N)]
      (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
      (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
      ∀ βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ, (∀ N, Measurable (βt N)) →
      AsymptoticStats.IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D) →
      ∀ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P' : Measure Ω') [IsProbabilityMeasure P']
        (Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))),
        HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGec (eβ β) (ℓ β 0) β γ D.c)⁻¹)) P' →
        TendstoInDistribution
          (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (aE D bβ N μ β))
            (WithLp.toLp 2 (thetaHatC D bβ N β (clampB lo hi b₀ (βt N (ξ N ω).ofLp)) (ξ N ω).ofLp) -
              WithLp.toLp 2 (snoc μ β)))
          atTop Y P P') ∧
    (∀ η : ℝ, (d : ℝ) / (8 * β) < η → η < min (1 / 2) (1 - d / (4 * min (gam1 γ γR) 2)) →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        AsymptoticStats.IsLittleOP P atTop (fun N ω => ratioPilot D η N (ξ N ω).ofLp - β) (pilotRateH D))

/-- **Companion Theorem 5(b) for the fallback estimator holds**, with no measurability hypothesis on the basis
outside `𝓑` (HB is discharged for the clamped family from Assumption 4, `HB_clampFam`). -/
theorem thm5bFallback (D : GridDesign d J) (bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (f : Freq d → ℝ)
    (μ : Fin (J + 1) → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR lo hi : ℝ) :
    Thm5bFallback D bβ eβ ℓ f μ β γ γR lo hi := by
  intro b₀ hb₀ hR Mo hD
  have hE : ∀ x ∈ Ioo lo hi, clampFam lo hi b₀ bβ x = bβ x := fun x hx => clampFam_of_mem hx
  have hβ : β ∈ Ioo lo hi := hD.mem
  have T := thm5b'_of_HB (D := D) (eβ := eβ) (ℓ := ℓ) (f := f) (μ := μ) (β := β) (γ := γ) (γR := γR) (lo := lo) (hi := hi)
    (HB_clampFam D hD hb₀)
  have Mo' : GridModelPaper (withBasis D (clampFam lo hi b₀ bβ β)) f μ (eβ β) β γ γR := by
    rw [hE β hβ]; exact Mo
  obtain ⟨c1, c2, c3, c4⟩ := T (hR.of_agree hE) Mo' (hD.of_agree hE)
  have hA : ∀ N, aE D (clampFam lo hi b₀ bβ) N μ β = aE D bβ N μ β := fun N => aE_agree D hE hβ N μ
  refine ⟨c1, ?_, ?_, c4⟩
  · simpa only [hA] using c2
  · intro Ω mΩ P _ ξ hξ βt hβm hrate Ω' mΩ' P' _ Y hY
    have hr' := isLittleOP_clampB (b₀ := b₀) hrate
      (pilotRateH_le_one D Mo.design.h_pos Mo.design.h_tendsto) hβ
    have H := c3 Ω mΩ P ξ hξ (fun N y => clampB lo hi b₀ (βt N y))
      (fun N => (measurable_clampB lo hi b₀).comp (hβm N)) hr' Ω' mΩ' P' Y hY
    convert H using 3 with N ω
    rw [hA, thetaHatC_agree D hE (clampB_mem hb₀ _)]

end Microergodic.C5b

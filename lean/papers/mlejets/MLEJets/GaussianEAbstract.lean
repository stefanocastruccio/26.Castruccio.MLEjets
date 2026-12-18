import MLEJets.GaussianD1
import MLEJets.Skeleton.Part2
import MLEJets.Skeleton.Part3
import AsymptoticStats.Profile

/-!
# Part (e) of the likelihood theorem: the abstract argument and the Part 2 / Part 3 fields

Split from `MLEJets.GaussianE` (which imports this file), so that the Part 2 / Part 3 compositions
(`MLEJets.Bridge.ComposeP3`) can use `P2_lkMain_e`, `P3_lkMain_e` without importing the Part 1 bridge.

* `expand_of_contrast`: abstract (any spaces): (d1) for `LA + D` under `P`, plus `Γᴬ - Γ → 0`, `Zᴬ - Z = o_P(1)`,
  gives `û = Γ⁻¹Z + o_P(1)`;
* `expand_euclid`: the same on a fixed sample space in Euclidean coordinates (the form of the Part 2/3 skeletons);
* `P2_lkMain_e`, `P3_lkMain_e`: the fields `P2LkMain.e`, `P3LkMain.e` from named residual hypotheses on the REML
  criterion `M.Lreml` (uniform expansion with a REML score/information, rate, `Γᴬ - Γ → 0`, `Zᴬ - Z = o_P(1)`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.MeanE

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open AsymptoticStats (quadCrit UnifQuadApproxOn matCLM)

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*}

/-! ### The abstract argument -/

section Abstract

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- `EigBdd` gives eventual coercivity `c xᵀx ≤ xᵀΓx`. -/
lemma coer_of_eigBdd {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (h : EigBdd Γ) :
    ∃ c > 0, ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x := by
  obtain ⟨c, C, hc, hev⟩ := h
  exact ⟨c, hc, hev.mono fun n hn x => (hn x).1⟩

/-- **`EigBdd` is stable under vanishing perturbations**: `EigBdd Γ` and `Γ' - Γ → 0` entrywise give `EigBdd Γ'`. -/
lemma eigBdd_of_tendsto_sub {Γ Γ' : ℕ → Matrix (Fin q) (Fin q) ℝ} (hEig : EigBdd Γ)
    (hΓ : ∀ i j, Tendsto (fun n => Γ' n i j - Γ n i j) atTop (𝓝 0)) : EigBdd Γ' := by
  obtain ⟨c, C, hc, hev⟩ := hEig
  set s : ℕ → ℝ := fun n => ∑ i, ∑ j, |(Γ' n - Γ n) i j|
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have : Tendsto s atTop (𝓝 (∑ i : Fin q, ∑ j : Fin q, |(0 : ℝ)|)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hΓ i j).abs
    simpa using this
  refine ⟨c / 2, C + c, half_pos hc, ?_⟩
  filter_upwards [hev, hs0.eventually (gt_mem_nhds (half_pos hc))] with n hn hsn x
  have h1 := AsymptoticStats.abs_dotProduct_mulVec_le_sum (Γ' n - Γ n) x
  have hxx : 0 ≤ x ⬝ᵥ x := by
    simpa using (sq_nonneg ‖x‖).trans (AsymptoticStats.sq_norm_le_dotProduct_self x)
  rw [sub_mulVec, dotProduct_sub] at h1
  have h3 : s n * (x ⬝ᵥ x) ≤ c / 2 * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hsn.le hxx
  have h2 := abs_le.1 (h1.trans h3)
  have := hn x
  simp only [quad] at this ⊢
  constructor <;> nlinarith [this.1, this.2, h2.1, h2.2]

/-- **Expansion of REML-type maximizers** (abstract form of the proof of (e)). Let `P` be laws on `Ω n`, `S` a selection
of maximizers of `LAₙ + Dₙ` over `Uₙ × H₁` (`MaxSel`), `D` admissible, `H₁ ⊆ H`, balls eventually in `Uₙ`. Assume the
(d1) inputs for the criterion `LA` with its own score `Zᴬ` and information `Γᴬ` (uniform expansion (d3) on `H₁`,
`Zᴬ = O_P(1)`, `ûₙ = O_P(1)`, `Γᴬ` eventually symmetric), and the finite-rank comparison with the known-mean
experiment: `Γᴬₙ - Γₙ → 0` entrywise, `Zᴬₙ - Zₙ = o_P(1)`, with `EigBdd Γ`. Then `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` under `P`. -/
theorem expand_of_contrast (η₀ : N) {P : ∀ n, Measure (Ω n)} {U : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}
    (hH₁ : H₁ ⊆ H) (hU : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ U n)
    {LA : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ} {D : ℕ → (Fin q → ℝ) → N → ℝ} (hD : DAdm D U H)
    {S : ∀ n, Ω n → (Fin q → ℝ) × N} (hS : MaxSel (fun n u η ω => LA n u η ω + D n u η) P U H₁ S)
    {ZA Z : ∀ n, Ω n → (Fin q → ℝ)} {ΓA Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    (hd3 : UnifQuadApproxOn P (fun n u η ω => LA n u η ω - LA n 0 η ω) ZA ΓA H₁)
    (hZA : AsymptoticStats.BddP P (fun n ω => ‖ZA n ω‖))
    (hrate : AsymptoticStats.BddP P (fun n ω => ‖(S n ω).1‖))
    (hsymmA : ∀ᶠ n in atTop, (ΓA n).IsSymm) (hEig : EigBdd Γ)
    (hΓ : ∀ i j, Tendsto (fun n => ΓA n i j - Γ n i j) atTop (𝓝 0))
    (hZ : AsymptoticStats.ConvP P (fun n ω => ‖ZA n ω - Z n ω‖)) :
    ConvP P (fun n ω => ‖(S n ω).1 - (Γ n)⁻¹ *ᵥ Z n ω‖) := by
  obtain ⟨c, hc, hcoer⟩ := coer_of_eigBdd hEig
  have hEigA := eigBdd_of_tendsto_sub hEig hΓ
  obtain ⟨c', hc', hcoerA⟩ := coer_of_eigBdd hEigA
  -- the REML experiment under `P`
  let X : Exper Ω q N :=
    { P := fun n _ _ => P n, η₀ := η₀, L := LA, Z := fun n _ => ZA n, Γ := fun n _ => ΓA n,
      sc := fun n _ _ => ZA n, I := fun n _ _ => ΓA n }
  have h1 : ConvP P (fun n ω => ‖(S n ω).1 - (ΓA n)⁻¹ *ᵥ ZA n ω‖) :=
    d1_of_unifQuadApproxOn (X := X) hH₁ hU hD hS hd3 hZA hrate hEigA hsymmA
  have hZb : AsymptoticStats.BddP P (fun n ω => ‖Z n ω‖) := by
    refine (hZA.add hZ.bddP).of_abs_le fun n ω => ?_
    rw [abs_norm, abs_of_nonneg (by positivity)]
    calc ‖Z n ω‖ = ‖ZA n ω - (ZA n ω - Z n ω)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  have hm := min_le_left c c'
  have hm' := min_le_right c c'
  have hmin : 0 < min c c' := lt_min hc hc'
  have weaken : ∀ {G : ℕ → Matrix (Fin q) (Fin q) ℝ} {d : ℝ}, d ≥ min c c' →
      (∀ᶠ n in atTop, ∀ x, d * (x ⬝ᵥ x) ≤ x ⬝ᵥ G n *ᵥ x) →
      ∀ᶠ n in atTop, ∀ x, min c c' * (x ⬝ᵥ x) ≤ x ⬝ᵥ G n *ᵥ x := fun hd h =>
    h.mono fun n hn x => by
      have hxx : 0 ≤ x ⬝ᵥ x := by
        simpa using (sq_nonneg ‖x‖).trans (AsymptoticStats.sq_norm_le_dotProduct_self x)
      nlinarith [hn x]
  have h2 := AsymptoticStats.convP_inv_mulVec_sub hmin (weaken hm hcoer) (weaken hm' hcoerA) hΓ hZ hZb
  refine (AsymptoticStats.ConvP.add (show AsymptoticStats.ConvP P _ from h1) h2).of_abs_le fun n ω => ?_
  rw [abs_norm, abs_of_nonneg (by positivity)]
  calc _ = ‖((S n ω).1 - (ΓA n)⁻¹ *ᵥ ZA n ω) + ((ΓA n)⁻¹ *ᵥ ZA n ω - (Γ n)⁻¹ *ᵥ Z n ω)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _

end Abstract

section Zero

/-- The zero perturbation is admissible. -/
lemma dAdm_zero (U : ℕ → Set (Fin q → ℝ)) (H : Set N) : DAdm (fun _ _ _ => (0 : ℝ)) U H :=
  ⟨⟨0, fun _ _ _ _ _ => by simp⟩, fun T ε hε => Eventually.of_forall fun n u v _ _ η _ => by
    simp only [sub_self, abs_zero]; positivity⟩

end Zero

/-! ### The Part 2 / Part 3 skeletons (fixed sample space, Euclidean coordinates) -/

section Euclid

/-- `‖x‖₂ ≤ q ‖x‖_∞` on `ℝ^q`. -/
lemma norm_le_card_mul_norm_ofLp (x : EuclideanSpace ℝ (Fin q)) : ‖x‖ ≤ q * ‖x.ofLp‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos q with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ q := by exact_mod_cast h
      nlinarith
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin q, ‖x.ofLp‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x.ofLp i) 2
    _ = q * ‖x.ofLp‖ ^ 2 := by simp
    _ ≤ (q * ‖x.ofLp‖) ^ 2 := by rw [mul_pow]; gcongr

/-- `x ⬝ᵥ x = ‖toLp x‖²`. -/
lemma dotProduct_self_eq_norm_sq (x : Fin q → ℝ) : x ⬝ᵥ x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin q))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

lemma ofLp_toEuclideanCLM (A : Matrix (Fin q) (Fin q) ℝ) (z : EuclideanSpace ℝ (Fin q)) :
    (toEuclideanCLM (𝕜 := ℝ) A z).ofLp = A *ᵥ z.ofLp := by
  conv_lhs => rw [← WithLp.toLp_ofLp (p := 2) z]
  rw [toEuclideanCLM_toLp]

variable {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}

/-- **Expansion of REML maximizers on a fixed sample space, Euclidean coordinates** (the form of the Part 2/3
skeletons): asymptotic maximizers `(ûₙ, η̂ₙ)` of `Likₙ` over `Uₙ × H₁` under `μ`, with (d3) for `Lik` (score `Zᴬ`,
information `Γᴬ`), `Zᴬ = O_P(1)`, `ûₙ = O_P(1)`, `Γᴬ` symmetric, `Γᴬ - Γ → 0`, `Zᴬ - Z = o_P(1)` and `EigBdd Γ`, satisfy
`ûₙ - Γₙ⁻¹Zₙ → 0` in `μ`-measure. -/
theorem expand_euclid (μ : Measure Ω) (η₀ : EuclideanSpace ℝ (Fin r)) {U : ℕ → Set (EuclideanSpace ℝ (Fin q))}
    {H₁ : Set (EuclideanSpace ℝ (Fin r))} (hU : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ U n)
    {Lik : ℕ → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin r) → Ω → ℝ}
    {uh : ℕ → Ω → EuclideanSpace ℝ (Fin q)} {eh : ℕ → Ω → EuclideanSpace ℝ (Fin r)}
    (hmax : Tendsto (fun n => μ {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H₁ ∧
      ∀ u ∈ U n, ∀ η ∈ H₁, Lik n u η ω ≤ Lik n (uh n ω) (eh n ω) ω)}) atTop (𝓝 0))
    {ZA Z : ℕ → Ω → EuclideanSpace ℝ (Fin q)} {ΓA Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    (hd3 : UnifQuadApproxOn (Ω := fun _ => Ω) (fun _ => μ)
      (fun n u η ω => Lik n (WithLp.toLp 2 u) η ω - Lik n 0 η ω) (fun n ω => (ZA n ω).ofLp) ΓA H₁)
    (hZA : AsymptoticStats.BddP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => ‖(ZA n ω).ofLp‖))
    (hrate : AsymptoticStats.BddP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => ‖(uh n ω).ofLp‖))
    (hsymmA : ∀ᶠ n in atTop, (ΓA n).IsSymm) (hEig : EigBdd Γ)
    (hΓ : ∀ i j, Tendsto (fun n => ΓA n i j - Γ n i j) atTop (𝓝 0))
    (hZ : AsymptoticStats.ConvP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => ‖(ZA n ω - Z n ω).ofLp‖)) :
    TendstoInMeasure μ (fun n ω => uh n ω - toEuclideanCLM (𝕜 := ℝ) (Γ n)⁻¹ (Z n ω)) atTop 0 := by
  set U' : ℕ → Set (Fin q → ℝ) := fun n => {u | WithLp.toLp 2 u ∈ U n}
  have hU' : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ U' n := by
    intro T
    filter_upwards [hU (q * T)] with n hn u hu
    refine hn (mem_closedBall_zero_iff.2 ((norm_le_card_mul_norm_ofLp _).trans ?_))
    simpa using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hu) (Nat.cast_nonneg q)
  have hS : MaxSel (Ω := fun _ => Ω) (fun n u η ω => Lik n (WithLp.toLp 2 u) η ω + (fun _ _ _ => (0 : ℝ)) n u η)
      (fun _ => μ) U' H₁ (fun n ω => ((uh n ω).ofLp, eh n ω)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax (fun _ => zero_le)
      fun n => measure_mono fun ω hω h => hω ⟨?_, h.2.1, fun u hu η hη => ?_⟩
    · show WithLp.toLp 2 (uh n ω).ofLp ∈ U n
      simpa using h.1
    · have := h.2.2 (WithLp.toLp 2 u) hu η hη
      simpa using this
  have hd3' : UnifQuadApproxOn (Ω := fun _ => Ω) (fun _ => μ)
      (fun n u η ω => Lik n (WithLp.toLp 2 u) η ω - Lik n (WithLp.toLp 2 0) η ω)
      (fun n ω => (ZA n ω).ofLp) ΓA H₁ := by simpa using hd3
  have hZ' : AsymptoticStats.ConvP (Ω := fun _ => Ω) (fun _ => μ)
      (fun n ω => ‖(ZA n ω).ofLp - (Z n ω).ofLp‖) := by simpa using hZ
  have h1 := expand_of_contrast (Ω := fun _ => Ω) η₀ (H := H₁) subset_rfl hU' (dAdm_zero U' H₁) hS hd3' hZA hrate
    hsymmA hEig hΓ hZ'
  have h2 : AsymptoticStats.ConvP (Ω := fun _ => Ω) (fun _ => μ)
      (fun n ω => ‖uh n ω - toEuclideanCLM (𝕜 := ℝ) (Γ n)⁻¹ (Z n ω)‖) := by
    refine (AsymptoticStats.ConvP.const_mul (show AsymptoticStats.ConvP (Ω := fun _ => Ω) _ _ from h1)
      (q : ℝ)).of_abs_le fun n ω => ?_
    rw [abs_norm, abs_of_nonneg (by positivity)]
    refine (norm_le_card_mul_norm_ofLp _).trans (le_of_eq ?_)
    simp
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simpa using h2 ε hε

/-- `P2EigIn`-type bounds (Euclidean norms) give `EigBdd`. -/
lemma eigBdd_of_euclid {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n in atTop, ∀ u : EuclideanSpace ℝ (Fin q),
      c * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ Γ n *ᵥ u.ofLp ∧ u.ofLp ⬝ᵥ Γ n *ᵥ u.ofLp ≤ C * ‖u‖ ^ 2) : EigBdd Γ :=
  ⟨c, C, hc, h.mono fun n hn x => by
    have := hn (WithLp.toLp 2 x)
    rw [← dotProduct_self_eq_norm_sq] at this
    simpa [quad] using this⟩

end Euclid

section Parts

open GaussianLean.Skeleton

variable {r : ℕ}

/-- **The field `P2LkMain.e`** (REML maximizers, Part 2 skeleton) from named residual hypotheses on the REML criterion
`M.Lreml`, each under `M.AllHyp`: a REML score `ZA` and information `ΓA` with (d3) on `H₁` (`hd3`), `ZA = O_P(1)`
(`hZA`), the rate of every asymptotic maximizer (`hrate`), `ΓA` symmetric, `ΓA - Γₙ → 0` and `ZA - Zₙ = o_P(1)`
(`lem:remlfin`). `H₁ ⊆ H`, the balls in `Uₙ` and the eigenvalue bounds of `Γₙ` come from `AllHyp`. -/
theorem P2_lkMain_e (M : P2Model q r) (nobs : ℕ → ℝ) (ZA : ℕ → M.Ω → P2Vec q) (ΓA : ℕ → Matrix (Fin q) (Fin q) ℝ)
    (hd3 : ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
      UnifQuadApproxOn (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
        (fun n u η ω => M.Lreml n (WithLp.toLp 2 u) η ω - M.Lreml n 0 η ω) (fun n ω => (ZA n ω).ofLp) ΓA H1)
    (hZA : ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
      AsymptoticStats.BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖(ZA n ω).ofLp‖))
    (hrate : ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r), M.IsAsMax M.Lreml U H1 uh eh →
      AsymptoticStats.BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖(uh n ω).ofLp‖))
    (hsymm : ∀ᶠ n in atTop, (ΓA n).IsSymm)
    (hinfo : ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ i j, Tendsto (fun n => ΓA n i j - M.Γn n M.η0 i j) atTop (𝓝 0))
    (hscore : ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
      AsymptoticStats.ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
        (fun n ω => ‖(ZA n ω - M.Z n M.η0 ω).ofLp‖)) :
    ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r), M.IsAsMax M.Lreml U H1 uh eh →
        M.Expand uh M.η0 := by
  intro calU U H H1 hAll uh eh hmax
  obtain ⟨c, C, hc, hev, -⟩ := hAll.2.2.2.2.1
  exact expand_euclid (M.QM M.η0) M.η0 hAll.1.U_ball hmax (hd3 calU U H H1 hAll) (hZA calU U H H1 hAll)
    (hrate calU U H H1 hAll uh eh hmax) hsymm (eigBdd_of_euclid hc hev) (hinfo calU U H H1 hAll)
    (hscore calU U H H1 hAll)

/-- **The field `P3LkMain.e`** (REML maximizers, Part 3 skeleton), as `P2_lkMain_e`. -/
theorem P3_lkMain_e (M : P3Model q r) (nobs : ℕ → ℝ) (ZA : ℕ → M.Ω → P3Vec q) (ΓA : ℕ → Matrix (Fin q) (Fin q) ℝ)
    (hd3 : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      UnifQuadApproxOn (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
        (fun n u η ω => M.Lreml n (WithLp.toLp 2 u) η ω - M.Lreml n 0 η ω) (fun n ω => (ZA n ω).ofLp) ΓA H1)
    (hZA : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      AsymptoticStats.BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖(ZA n ω).ofLp‖))
    (hrate : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r), M.IsAsMax M.Lreml U H1 uh eh →
      AsymptoticStats.BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖(uh n ω).ofLp‖))
    (hsymm : ∀ᶠ n in atTop, (ΓA n).IsSymm)
    (hinfo : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ i j, Tendsto (fun n => ΓA n i j - M.Γn n M.η0 i j) atTop (𝓝 0))
    (hscore : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      AsymptoticStats.ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
        (fun n ω => ‖(ZA n ω - M.Z n M.η0 ω).ofLp‖)) :
    ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r), M.IsAsMax M.Lreml U H1 uh eh →
        M.Expand uh M.η0 := by
  intro calU U H H1 hAll uh eh hmax
  obtain ⟨c, C, hc, hev, -⟩ := hAll.2.2.2.2.1
  exact expand_euclid (M.QM M.η0) M.η0 hAll.1.U_ball hmax (hd3 calU U H H1 hAll) (hZA calU U H H1 hAll)
    (hrate calU U H H1 hAll uh eh hmax) hsymm (eigBdd_of_euclid hc hev) (hinfo calU U H H1 hAll)
    (hscore calU U H H1 hAll)

end Parts

end MLEJets.MeanE

import Mathlib
import MLEJets.Bridge.DesignIRandom_53e

/-!
# Information asymptotics for design sequences not indexed by the sample size

The library's `cor:verify`(a) (`cor_verify_a_multi`, through `Iθ_sub_dir_unif`) is stated for design sequences
`x : ∀ n, Fin n → ℝ^d` indexed by the number of points, with `ass:design` (`Part1Lower.AssDesign`) in the same
index. The stratified designs of design (II) are indexed by the cell size `h` (along `h → 0`), with `n(h)` points.
Here the information conclusion is transported to any such family by a subsequence argument:

* `designInfo_53i`: the Fisher information `Iₙ` of the family on one design `y : Fin k → ℝ^d` (distinct points);
  `Iθ_eq_designInfo_53i`: the library's `P.Iθ (fun n => n) x hx n` is `designInfo_53i P (x n)`, so the
  information depends on the `n`-th design only;
* `merge_53i`: a full design sequence that equals given designs `Y k` at the sizes `w k` (`w` strictly increasing)
  and a reference sequence `z` elsewhere; `assDesign_merge_53i`: it satisfies `ass:design` when `z` does and the
  `Y k` have fill distance `≤ (w k)^{-1/d + o(1)}`;
* `exists_good_design_53i`: a reference sequence exists (i.i.d. uniform points on `D°`, `DesignIRandom_53e`);
* **`tendsto_info_reindex_53i`**: for designs `y i` of `n i → ∞` distinct points of `D` along a countably generated
  filter with fill distance `≤ (n i)^{-1/d + o(1)}` on every compact `K ⊂ D°` (`AssDesignAlong_53i`),
  `Δ_{n_i} I(y_i) Δ_{n_i} → Γ` (the conclusion of `cor:verify`(a), `thm:gdlan`(a));
* **`exists_full_design_53i`**: such designs embed, along any subsequence with strictly increasing sizes, into a
  full design sequence satisfying all design hypotheses of the library's `cor:verify`(a) / `thm:main1`(b).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Set Matrix
open scoped Topology

namespace MLEJets.StratInfoR53i

open GaussianLean MLEJets.Bridge MLEJets.QuadCoupR53e

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### The information of one design -/

section Info

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- The Fisher information of the family `P` at the truth on one design `y` of `k` distinct points. -/
noncomputable def designInfo_53i (P : P1ScoreFamily q N d) {k : ℕ} (y : Fin k → E)
    (hy : Function.Injective y) : Matrix (Fin q) (Fin q) ℝ :=
  P.Iθ (fun _ => k) (fun _ => y) (fun _ => hy) 0

lemma Iθ_eq_designInfo_53i (P : P1ScoreFamily q N d) {K : ℕ → ℕ} (x : ∀ n, Fin (K n) → E)
    (hx : ∀ n, Function.Injective (x n)) (n : ℕ) :
    P.Iθ K x hx n = designInfo_53i P (x n) (hx n) := by
  simp only [designInfo_53i, P1ScoreFamily.Iθ, P1CovData.toCovData, CovData.info, P1CovData.Sig,
    P1CovData.dSigE, P1ScoreFamily.cov, P1ScoreFamily.DrE]
  rfl

lemma designInfo_congr_53i (P : P1ScoreFamily q N d) {k : ℕ} {y y' : Fin k → E} (h : y = y')
    (hy : Function.Injective y) (hy' : Function.Injective y') :
    designInfo_53i P y hy = designInfo_53i P y' hy' := by
  subst h; rfl

end Info

/-! ### Merging design sequences -/

section Merge

/-- The full design sequence equal to `Y k` at the size `w k` and to `z n` at the other sizes. -/
noncomputable def merge_53i (w : ℕ → ℕ) (Y : ∀ k, Fin (w k) → E) (z : ∀ n, Fin n → E) : ∀ n, Fin n → E :=
  fun j => by
    classical
    exact if h : ∃ k, w k = j then fun i => Y h.choose (Fin.cast h.choose_spec.symm i) else z j


lemma merge_apply_53i {w : ℕ → ℕ} {Y : ∀ k, Fin (w k) → EuclideanSpace ℝ (Fin d)} {z : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)} (hw : Function.Injective w) (k : ℕ) : merge_53i w Y z (w k) = Y k := by
  have h : ∃ k', w k' = w k := ⟨k, rfl⟩
  have key : ∀ k' (e : w k' = w k), (fun i : Fin (w k) => Y k' (Fin.cast e.symm i)) = Y k := by
    intro k' e; obtain rfl := hw e; rfl
  simp only [merge_53i, dite_eq_left h]
  exact key _ h.choose_spec

lemma merge_of_not_53i {w : ℕ → ℕ} {Y : ∀ k, Fin (w k) → EuclideanSpace ℝ (Fin d)} {z : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)} {j : ℕ} (h : ¬ ∃ k, w k = j) : merge_53i w Y z j = z j := by
  simp only [merge_53i, dite_eq_right h]

lemma merge_injective_53i {w : ℕ → ℕ} {Y : ∀ k, Fin (w k) → EuclideanSpace ℝ (Fin d)} {z : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)} (hw : Function.Injective w) (hY : ∀ k, Function.Injective (Y k))
    (hz : ∀ n, Function.Injective (z n)) (j : ℕ) : Function.Injective (merge_53i w Y z j) := by
  by_cases h : ∃ k, w k = j
  · obtain ⟨k, rfl⟩ := h
    rw [merge_apply_53i hw]; exact hY k
  · rw [merge_of_not_53i h]; exact hz j

lemma merge_mem_53i {w : ℕ → ℕ} {Y : ∀ k, Fin (w k) → EuclideanSpace ℝ (Fin d)} {z : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)} (hw : Function.Injective w) {D : Set E} (hY : ∀ k i, Y k i ∈ D) (hz : ∀ n i, z n i ∈ D)
    (j : ℕ) (i : Fin j) : merge_53i w Y z j i ∈ D := by
  by_cases h : ∃ k, w k = j
  · obtain ⟨k, rfl⟩ := h
    rw [merge_apply_53i hw]; exact hY k i
  · rw [merge_of_not_53i h]; exact hz j i

/-- Eventual properties of a merged sequence (`w` strictly increasing). -/
lemma eventually_merge_53i {w : ℕ → ℕ} (hw : StrictMono w) {Q : ℕ → Prop} (hQw : ∀ᶠ k in atTop, Q (w k))
    (hQ : ∀ᶠ j in atTop, (¬ ∃ k, w k = j) → Q j) : ∀ᶠ j in atTop, Q j := by
  obtain ⟨k1, hk1⟩ := eventually_atTop.1 hQw
  obtain ⟨J1, hJ1⟩ := eventually_atTop.1 hQ
  refine eventually_atTop.2 ⟨max J1 (w k1), fun j hj => ?_⟩
  by_cases h : ∃ k, w k = j
  · obtain ⟨k, rfl⟩ := h
    exact hk1 k (hw.le_iff_le.1 (le_of_max_le_right hj))
  · exact hJ1 j (le_of_max_le_left hj) h

/-- The merge of two sequences tending to the same limit tends to it. -/
lemma tendsto_merge_53i {w : ℕ → ℕ} (hw : StrictMono w) {a b : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L))
    (hb : Tendsto b atTop (𝓝 L)) :
    Tendsto (fun j => by classical exact if h : ∃ k, w k = j then a h.choose else b j) atTop (𝓝 L) := by
  classical
  refine (atTop_basis.tendsto_iff (𝓝 L).basis_sets).2 fun s hs => ?_
  have := eventually_merge_53i hw (Q := fun j => (if h : ∃ k, w k = j then a h.choose else b j) ∈ s)
    (by
      filter_upwards [ha hs] with k hk
      have h : ∃ k', w k' = w k := ⟨k, rfl⟩
      rw [dite_eq_left h, hw.injective h.choose_spec]; exact hk)
    (by filter_upwards [hb hs] with j hj h; rw [dite_eq_right h]; exact hj)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 this
  exact ⟨J, trivial, fun j hj => hJ j hj⟩

/-- **`ass:design` for a merged sequence.** -/
lemma assDesign_merge_53i {w : ℕ → ℕ} {Y : ∀ k, Fin (w k) → EuclideanSpace ℝ (Fin d)} {z : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)} (hw : StrictMono w) {D : Set E} (hz : Part1Lower.AssDesign D z)
    (hY : ∀ K : Set E, IsCompact K → K ⊆ interior D → ∃ oh : ℕ → ℝ, Tendsto oh atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, Part1Lower.fillDist K (Y k) ≤ (w k : ℝ) ^ (-(1 / (d : ℝ)) + oh k)) :
    Part1Lower.AssDesign D (merge_53i w Y z) := by
  classical
  intro K hK hKD
  obtain ⟨oz, hoz, hz'⟩ := hz K hK hKD
  obtain ⟨oy, hoy, hy'⟩ := hY K hK hKD
  refine ⟨fun j => if h : ∃ k, w k = j then oy h.choose else oz j, tendsto_merge_53i hw hoy hoz, ?_⟩
  refine eventually_merge_53i hw ?_ ?_
  · filter_upwards [hy'] with k hk
    have h : ∃ k', w k' = w k := ⟨k, rfl⟩
    rw [dite_eq_left h, hw.injective h.choose_spec, merge_apply_53i hw.injective]
    exact hk
  · filter_upwards [hz'] with j hj h
    rw [dite_eq_right h, merge_of_not_53i h]
    exact hj

end Merge

/-! ### A reference design sequence -/

/-- **A reference sequence**: if `D` is bounded with `|∂D| = 0` and `|D̄| > 0`, there is a sequence of designs of
`n` distinct points of `D` satisfying `ass:design` (almost every i.i.d. uniform sequence on `D°`). -/
theorem exists_good_design_53i (hd : 0 < d) {D : Set E} (hDb : Bornology.IsBounded D)
    (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal) :
    ∃ z : ∀ n, Fin n → E, (∀ n, Function.Injective (z n)) ∧ (∀ n i, z n i ∈ D) ∧
      Part1Lower.AssDesign D z := by
  set U := interior D
  have hUo : MeasurableSet U := isOpen_interior.measurableSet
  have hcl : closure D ⊆ U ∪ frontier D := by
    intro x hx
    by_cases hxi : x ∈ interior D
    · exact Or.inl hxi
    · exact Or.inr ⟨hx, hxi⟩
  have hUfin : volume U ≠ ⊤ :=
    ((hDb.subset interior_subset).measure_lt_top).ne
  have hUpos : volume U ≠ 0 := by
    intro h0
    have : volume (closure D) = 0 :=
      measure_mono_null hcl (measure_union_null h0 hfr)
    rw [this] at hvol; simp at hvol
  set ρ : Measure E := (volume U)⁻¹ • volume.restrict U with hρ
  have hρU : ρ univ = 1 := by
    rw [hρ, smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel hUpos hUfin]
  have : IsProbabilityMeasure ρ := ⟨hρU⟩
  have hρac : ρ ≪ volume := by
    rw [hρ]; exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
  have hρD : ρ Uᶜ = 0 := by
    rw [hρ, smul_apply, Measure.restrict_apply hUo.compl, compl_inter_self, measure_empty, smul_zero]
  have hinv : (volume U)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hUfin
  set c : ℝ := ((volume U)⁻¹).toReal
  have hc : 0 < c := ENNReal.toReal_pos hinv (ENNReal.inv_ne_top.2 hUpos)
  have hlow : ENNReal.ofReal c • volume.restrict U ≤ ρ := by
    rw [hρ, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hUpos)]
  have hgood := (ae_injective_firstN_53e hd hρac).and ((ae_mem_firstN_53e hρD).and
    (ae_assDesign_53e hd (hDb.subset interior_subset) hc hlow))
  obtain ⟨Θ, hΘ⟩ := hgood.exists
  refine ⟨fun n => firstN_53e n Θ, hΘ.1, fun n i => interior_subset (hΘ.2.1 n i), ?_⟩
  intro K hK hKD
  exact hΘ.2.2 K hK (by rwa [interior_interior])

/-! ### The information along any index -/

/-- Fill distance `≤ (n_i)^{-1/d + o(1)}` on every compact of `D°`, along a filter. -/
def AssDesignAlong_53i {ι : Type*} (l : Filter ι) (D : Set E) (n : ι → ℕ) (y : ∀ i, Fin (n i) → E) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ interior D → ∃ oh : ι → ℝ, Tendsto oh l (𝓝 0) ∧
    ∀ᶠ i in l, Part1Lower.fillDist K (y i) ≤ (n i : ℝ) ^ (-(1 / (d : ℝ)) + oh i)

/-- **Full design sequences through given designs**: for designs `y i` (distinct points of `D`, `ass:design` along
`l`) and a sequence `u k` with `n (u k)` strictly increasing and `u → l`, there is a full sequence
`x : ∀ n, Fin n → ℝ^d` of distinct points of `D` with `ass:design` and `x (n (u k)) = y (u k)`. -/
theorem exists_full_design_53i (hd : 0 < d) {D : Set E} (hDb : Bornology.IsBounded D)
    (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {y : ∀ i, Fin (n i) → E} (hy : ∀ i, Function.Injective (y i))
    (hyD : ∀ i j, y i j ∈ D) (hfill : AssDesignAlong_53i l D n y) {u : ℕ → ι} (hu : Tendsto u atTop l)
    (hmono : StrictMono (n ∘ u)) :
    ∃ x : ∀ n, Fin n → E, (∀ n, Function.Injective (x n)) ∧ (∀ n i, x n i ∈ D) ∧
      Part1Lower.AssDesign D x ∧ ∀ k, x (n (u k)) = y (u k) := by
  obtain ⟨z, hz, hzD, hzdes⟩ := exists_good_design_53i hd hDb hfr hvol
  set w : ℕ → ℕ := n ∘ u
  set Y : ∀ k, Fin (w k) → E := fun k => y (u k)
  refine ⟨merge_53i w Y z, merge_injective_53i hmono.injective (fun k => hy (u k)) hz,
    merge_mem_53i hmono.injective (fun k => hyD (u k)) hzD, ?_, fun k => merge_apply_53i hmono.injective k⟩
  refine assDesign_merge_53i hmono hzdes fun K hK hKD => ?_
  obtain ⟨oh, hoh, hev⟩ := hfill K hK hKD
  exact ⟨oh ∘ u, hoh.comp hu, hu.eventually hev⟩

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

set_option maxHeartbeats 2000000 in
/-- **`thm:gdlan`(a) / `cor:verify`(a) for design families along any countably generated filter**: designs
`y i` of `n i → ∞` distinct points of `D` with fill distance `≤ (n i)^{-1/d+o(1)}` on every compact of `D°`;
then `Δ_{n_i} I(y_i) Δ_{n_i} → Γ` entrywise, with the paper's `Δₙ = gdlanDelta c_D 𝒜 n`. -/
theorem tendsto_info_reindex_53i (P : P1ScoreFamily (q + 1) N d) (hd : 0 < d)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    (hu : ∀ ω, P.sc 0 ω = 1) (hγ0 : P.γ 0 = 0) (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin q, Differentiable ℝ (P.sc j.succ)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin q) ω, ‖fderiv ℝ (P.sc j.succ) ω‖ ≤ Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin q) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.sc j.succ ω - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (hslow : ∀ R > 0, ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ω ζ : E, ρ₀ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      Real.exp (P.ℓ P.θ0 P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 (ω + ζ)) ≤ 1 + ε)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n : ι → ℕ} (hn : Tendsto n l atTop)
    {y : ∀ i, Fin (n i) → E} (hy : ∀ i, Function.Injective (y i)) (hyD : ∀ i j, y i j ∈ D)
    (hfill : AssDesignAlong_53i l D n y) :
    let cD := 2 * ((volume (closure D)).toReal / (2 * d * (2 * π) ^ d))
    ∀ a b : Fin (q + 1), Tendsto (fun i => gdlanDelta cD (Part1Lower.gramDir σ) (n i) (finSuccEquiv q a) *
        designInfo_53i P (y i) (hy i) a b * gdlanDelta cD (Part1Lower.gramDir σ) (n i) (finSuccEquiv q b)) l
      (𝓝 (gdlanGamma (Part1Lower.gramDir σ) (finSuccEquiv q a) (finSuccEquiv q b))) := by
  intro cD a b
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, hφ, hmono⟩ := strictMono_subseq_of_tendsto_atTop (hn.comp hns)
  have hu' : Tendsto (ns ∘ φ) atTop l := hns.comp hφ.tendsto_atTop
  obtain ⟨x, hx, hxD, hdes, hxy⟩ := exists_full_design_53i hd hDb hfr hvol hy hyD hfill hu' hmono
  let O0 : GaussianLean.Skeleton.LK.Opq (fun n => EuclideanSpace ℝ (Fin n)) (q + 1) N :=
    ⟨True, fun _ => True, fun _ _ => True⟩
  obtain ⟨-, hconv, -⟩ := P.cor_verify_a_multi hd hx hDb hfr hvol hxD hdes hu hγ0 hγ hdiff hgrad hσm hσb hlim
    hA hslow univ D O0 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
  refine ⟨φ, ((hconv a b).comp hmono.tendsto_atTop).congr fun k => ?_⟩
  simp only [Function.comp_apply, Iθ_eq_designInfo_53i]
  have e := hxy k
  simp only [Function.comp_apply] at e
  rw [designInfo_congr_53i P e (hx _) (hy (ns (φ k)))]

end MLEJets.StratInfoR53i

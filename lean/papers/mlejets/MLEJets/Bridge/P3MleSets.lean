import MLEJets.Bridge.P3PcKBox
import MLEJets.Bridge.P3AllMatchesL2N
import GaussianLean.Elementary.CompactMargin

/-!
# Part 3: the sets of `thm:mle` on the `L²` route, (P) for `𝒰ₙ = Δₙ⁻¹(U'-θ₀)` and the box preimage `Uₙ`

For the folded model `M` (`P3FoldModelAB`), `U' = {θ : (θ,η₀) ∈ Θ'}` (open) and the box `Θ = ∏_b[lo_b,hi_b]`:

* `calUΘ n = {u : (ϑ₀+Δₙu, η₀) ∈ Θ'}`, `boxU lo hi n = {u : ϑ₀+Δₙu ∈ Θ}`;
* `norm_le_sqrt_mul_of_abs_le`: `|y_b| ≤ ε` for all `b` gives `|y| ≤ √q ε`;
* `isCompact_box`: the box is compact;
* `hypP_box`: **(P)** for `(calUΘ, boxU lo hi, {η₀}, {η₀})` when `Θ'` is convex, `lo < ϑ₀ < hi` (`θ₀` interior to `Θ`),
  `Θ × {η₀} ⊆ Θ'` and `Δₙ → 0`; the cube condition `Uₙ⁺ ⊆ 𝒰ₙ` is the margin `Θ + Δₙ[-1,1]^q ⊆ U'` for large `n`,
  from `GaussianLean.eventually_add_mem_of_compact` (compact `Θ` inside the open `U'`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

/-- `|y_b| ≤ ε` for every coordinate gives `|y| ≤ √q ε`. -/
lemma norm_le_sqrt_mul_of_abs_le {y : P3Vec q} {ε : ℝ} (hε : 0 ≤ ε) (hy : ∀ b, |y.ofLp b| ≤ ε) :
    ‖y‖ ≤ √(q : ℝ) * ε := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hε, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ b, ‖y b‖ ^ 2 ≤ ∑ _b : Fin q, ε ^ 2 := Finset.sum_le_sum fun b _ => by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hy b) 2
    _ = q * ε ^ 2 := by simp

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

/-- The box `∏_b[lo_b,hi_b]` is compact. -/
lemma isCompact_box (lo hi : Fin q → ℝ) : IsCompact {ϑ : P3Vec q | InBox lo hi ϑ} := by
  have : {ϑ : P3Vec q | InBox lo hi ϑ} = WithLp.toLp 2 '' Set.Icc lo hi := by
    ext ϑ
    refine ⟨fun h => ⟨ϑ.ofLp, ⟨fun b => (h b).1, fun b => (h b).2⟩, rfl⟩, ?_⟩
    rintro ⟨x, ⟨h1, h2⟩, rfl⟩ b
    exact ⟨h1 b, h2 b⟩
  rw [this]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)


/-- `𝒰ₙ = Δₙ⁻¹(U' - θ₀) = {u : (ϑ₀+Δₙu, η₀) ∈ Θ'}`. -/
def calUΘ (M : P3FoldModelAB q r d) (n : ℕ) : Set (P3Vec q) := {u | M.pt n u M.η0 ∈ M.Θ'}

/-- `Uₙ = Δₙ⁻¹(Θ - θ₀)` for the box `Θ = ∏_b[lo_b,hi_b]`. -/
def boxU (M : P3FoldModelAB q r d) (lo hi : Fin q → ℝ) (n : ℕ) : Set (P3Vec q) :=
  {u | InBox lo hi (M.pt n u M.η0).1}

/-- `U' = {θ : (θ,η₀) ∈ Θ'}`. -/
def Uθ (M : P3FoldModelAB q r d) : Set (P3Vec q) := {θ | (θ, M.η0) ∈ M.Θ'}

lemma isOpen_Uθ : IsOpen M.Uθ :=
  M.isOpen.preimage (continuous_id.prodMk continuous_const)

lemma pt_fst (n : ℕ) (u : P3Vec q) (η : P3Vec r) :
    (M.pt n u η).1 = M.ϑ0 + WithLp.toLp 2 (fun b => M.Δ n b * u.ofLp b) := rfl

lemma pt_snd (n : ℕ) (u : P3Vec q) (η : P3Vec r) : (M.pt n u η).2 = η := rfl

/-- Small coordinates of `Δₙw` for `|w_b| ≤ c`, eventually. -/
lemma eventually_norm_Δ_le (hΔ : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, M.Δ n a ≤ ε) {c : ℝ} (hc : 0 ≤ c)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : Fin q → ℝ, (∀ b, |w b| ≤ c) →
      ‖(WithLp.toLp 2 (fun b => M.Δ n b * w b) : P3Vec q)‖ ≤ ε := by
  set δ := ε / ((√(q : ℝ) + 1) * (c + 1))
  have hδ : 0 < δ := by positivity
  have hall : ∀ᶠ n in atTop, ∀ a, M.Δ n a ≤ δ := eventually_all.2 fun a => hΔ a δ hδ
  filter_upwards [hall] with n hn w hw
  have hcoord : ∀ b, |(WithLp.toLp 2 (fun b => M.Δ n b * w b) : P3Vec q).ofLp b| ≤ δ * c := fun b => by
    show |M.Δ n b * w b| ≤ δ * c
    rw [abs_mul, abs_of_pos (M.Δ_pos n b)]
    exact mul_le_mul (hn b) (hw b) (abs_nonneg _) hδ.le
  refine (norm_le_sqrt_mul_of_abs_le (by positivity) hcoord).trans ?_
  have hq := Real.sqrt_nonneg (q : ℝ)
  calc √(q : ℝ) * (δ * c) ≤ (√(q : ℝ) + 1) * (δ * (c + 1)) := by
        apply mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
    _ = ε := by simp only [δ]; field_simp

/-- **(P)** for `𝒰ₙ = Δₙ⁻¹(U'-θ₀)`, `Uₙ = Δₙ⁻¹(Θ-θ₀)`, `H = H₁ = {η₀}`: `Θ'` convex, `θ₀` interior to the box,
`Θ × {η₀} ⊆ Θ'`, `Δₙ → 0`. -/
theorem hypP_box (P : P3Model q r) (hη : P.η0 = M.η0) (hconv : Convex ℝ M.Θ')
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → (ϑ, M.η0) ∈ M.Θ')
    (hΔ : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, M.Δ n a ≤ ε) :
    P.HypP M.calUΘ (M.boxU lo hi) {P.η0} {P.η0} := by
  -- the small-perturbation sets
  have hS : ∀ c : ℝ, 0 ≤ c → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ y ∈ {y : P3Vec q | ∃ w : Fin q → ℝ, (∀ b, |w b| ≤ c) ∧
        y = WithLp.toLp 2 (fun b => M.Δ n b * w b)}, ‖y‖ ≤ ε := fun c hc ε hε => by
    filter_upwards [M.eventually_norm_Δ_le hΔ hc ε hε] with n hn y hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact hn w hw
  have hcoordT : ∀ (T : ℝ) (u : P3Vec q), ‖u‖ ≤ T → ∀ b, |u.ofLp b| ≤ max T 0 := fun T u hu b =>
    ((norm_le_pi_norm (u.ofLp) b).trans (((pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i => PiLp.norm_apply_le u i).trans hu)).trans (le_max_left _ _)
  -- the open interior of the box
  set Bo : Set (P3Vec q) := {ϑ | ∀ b, lo b < ϑ.ofLp b ∧ ϑ.ofLp b < hi b}
  have hBo : IsOpen Bo := by
    have : Bo = ⋂ b, ({ϑ : P3Vec q | lo b < ϑ.ofLp b} ∩ {ϑ | ϑ.ofLp b < hi b}) := by
      ext ϑ; simp [Bo]
    rw [this]
    refine isOpen_iInter_of_finite fun b => IsOpen.inter ?_ ?_
    · exact isOpen_lt continuous_const ((continuous_apply b).comp (PiLp.continuous_ofLp 2 _))
    · exact isOpen_lt ((continuous_apply b).comp (PiLp.continuous_ofLp 2 _)) continuous_const
  have hball : ∀ (V : Set (P3Vec q)), IsOpen V → M.ϑ0 ∈ V → ∀ T : ℝ, ∀ᶠ n in atTop,
      ∀ u ∈ Metric.closedBall (0 : P3Vec q) T, (M.pt n u M.η0).1 ∈ V := fun V hV h0 T => by
    filter_upwards [eventually_add_mem_of_compact (isCompact_singleton (x := M.ϑ0)) hV
      (Set.singleton_subset_iff.2 h0) (hS (max T 0) (le_max_right _ _))] with n hn u hu
    exact hn _ rfl _ ⟨u.ofLp, hcoordT T u (mem_closedBall_zero_iff.1 hu), rfl⟩
  rw [hη]
  refine ⟨fun n => ?_, fun T => ?_, fun T => ?_, ?_, isCompact_singleton, convex_singleton _, hη,
    subset_rfl, isClosed_singleton, singleton_nonempty _⟩
  · -- convexity of the affine preimage
    intro u hu v hv a b ha hb hab
    have := hconv hu hv ha hb hab
    show M.pt n (a • u + b • v) M.η0 ∈ M.Θ'
    convert this using 1
    refine Prod.ext ?_ ?_
    · ext i
      simp [pt_fst]
      have : a * M.ϑ0.ofLp i + b * M.ϑ0.ofLp i = M.ϑ0.ofLp i := by rw [← add_mul, hab, one_mul]
      linear_combination -this
    · simp only [pt_snd, Prod.snd_add, Prod.smul_snd, ← add_smul, hab, one_smul]
  · filter_upwards [hball M.Uθ M.isOpen_Uθ M.mem0 T] with n hn u hu
    exact hn u hu
  · filter_upwards [hball Bo hBo (fun b => ⟨hlo b, hhi b⟩) T] with n hn u hu b
    exact ⟨(hn u hu b).1.le, (hn u hu b).2.le⟩
  · filter_upwards [eventually_add_mem_of_compact (isCompact_box lo hi) M.isOpen_Uθ (fun ϑ h => hΘ ϑ h)
      (hS 1 zero_le_one)] with n hn x hx
    obtain ⟨k, ⟨y, hy, hky⟩, hkx⟩ := hx
    have hsplit : (M.pt n x M.η0).1 = (M.pt n y M.η0).1 +
        WithLp.toLp 2 (fun b => M.Δ n b * (x.ofLp b - y.ofLp b)) := by
      ext i; simp [pt_fst]; ring
    show M.pt n x M.η0 ∈ M.Θ'
    have hmem := hn _ hy _ ⟨fun b => x.ofLp b - y.ofLp b, fun b => by
      have h1 := hkx b; have h2 := hky b
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2], rfl⟩
    rw [← hsplit] at hmem
    exact hmem

end P3FoldModelAB

end MLEJets.Bridge

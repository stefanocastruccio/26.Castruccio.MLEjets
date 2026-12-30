import MLEJets.Bridge.GridTest_58b
import MLEJets.Bridge.GridUnif_58b
import GaussianLean.Lattice.CellSumsLower

/-!
# `lem:tv-gridsum` (supp/tool_test.tex), every clause, with the lemma's cells, `K` and `N`

* `Λ = (2π/L)ℤ^d`, `ν = (2π/L)^d`, `r_L = √d 2π/L`; `K(h,δ,ρ) = {k ∈ Λ ∩ C_h^δ : |k| ≥ ρ}` = `boxIdx d (2π/L) ρ ((1-δ)π/h)`
  (`mem_KG_58b`), points `lcPt d (2π/L) n = (2π/L)n`; cells `latticeCell` (half-open cubes centred at the lattice points);
* `N` = `NG_58b`: the union of the cells meeting `∂(C_h^δ∖B(0,ρ))`; `cover_58b`: the cells of `K` cover `C_h^δ∖B(0,ρ)` up to `N`;
* `σ_k = ⟨Su_k,u_k⟩` in `L²(C_h)`, `u_k = Φa^k/‖Φa^k‖ ∈ V` (`uG_58b`), `tr(SΠSΠ) = trSq_57b (SG_58b h F m s)`, `G_h = {hm_i}`;
* **`lem_tv_gridsum_paper_58b`**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.TV57b

open MeasureTheory Set Metric GaussianLean GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson
open MLEJets.TraceR56g (L2Ch_56g mulOp_56g GridSymb_56g SigG_56g)
open scoped InnerProductSpace ComplexConjugate ENNReal Real Classical

variable {d n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `K(h,δ,ρ)`, as indices in `ℤ^d`. -/
def KG_58b (d : ℕ) (L h δ ρ : ℝ) : Finset (Fin d → ℤ) := boxIdx d (2 * π / L) ρ ((1 - δ) * π / h)

lemma mem_KG_58b {L : ℝ} (hL : 0 < L) (h δ ρ : ℝ) (p : Fin d → ℤ) :
    p ∈ KG_58b d L h δ ρ ↔ lcPt d (2 * π / L) p ∈ Chd h δ ∧ ρ ≤ ‖lcPt d (2 * π / L) p‖ :=
  mem_boxIdx (by positivity) p

/-- `N`: the union of the lattice cells meeting `∂(C_h^δ∖B(0,ρ))`. -/
def NG_58b (d : ℕ) (L h δ ρ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ p : {p : Fin d → ℤ // (latticeCell d (2 * π / L) p ∩ frontier (Chd h δ \ ball 0 ρ)).Nonempty}, latticeCell d (2 * π / L) p

lemma NG_meas_58b (L h δ ρ : ℝ) : MeasurableSet (NG_58b d L h δ ρ) :=
  MeasurableSet.iUnion fun _ => latticeCell_measurableSet _ _

/-- A preconnected set meeting `S` and `Sᶜ` meets `∂S`. -/
lemma meets_frontier_58b {X : Type*} [TopologicalSpace X] {t S : Set X} (ht : IsPreconnected t) (h1 : (t ∩ S).Nonempty)
    (h2 : (t ∩ Sᶜ).Nonempty) : (t ∩ frontier S).Nonempty := by
  by_contra h0
  have h0' : ∀ x ∈ t, x ∉ frontier S := fun x hx hxf => h0 ⟨x, hx, hxf⟩
  have hin : ∀ x ∈ t, x ∈ S → x ∈ interior S := fun x hx hxS => by
    by_contra h
    exact h0' x hx ⟨subset_closure hxS, h⟩
  have hout : ∀ x ∈ t, x ∉ S → x ∈ interior Sᶜ := fun x hx hxS => by
    rw [interior_compl]
    exact fun h => h0' x hx ⟨h, fun hi => hxS (interior_subset hi)⟩
  obtain ⟨x, hx, hxS⟩ := h1
  obtain ⟨y, hy, hyS⟩ := h2
  obtain ⟨z, -, hz1, hz2⟩ := ht _ _ isOpen_interior isOpen_interior
    (fun z hz => by by_cases hzS : z ∈ S; exacts [Or.inl (hin z hz hzS), Or.inr (hout z hz hzS)])
    ⟨x, hx, hin x hx hxS⟩ ⟨y, hy, hout y hy hyS⟩
  exact interior_subset hz2 (interior_subset hz1)

/-- **The cells of `K` cover `C_h^δ∖B(0,ρ)` up to `N`.** -/
theorem cover_58b {L : ℝ} (hL : 0 < L) (h δ ρ : ℝ) : (Chd h δ \ ball (0 : E) ρ) ⊆
    (⋃ p ∈ KG_58b d L h δ ρ, latticeCell d (2 * π / L) p) ∪ NG_58b d L h δ ρ := by
  have ha : 0 < 2 * π / L := by positivity
  intro ω hω
  obtain ⟨p, hp⟩ := latticeCell_cover (d := d) ha ω
  by_cases hk : p ∈ KG_58b d L h δ ρ
  · exact Or.inl (mem_iUnion₂.2 ⟨p, hk, hp⟩)
  · refine Or.inr (mem_iUnion.2 ⟨⟨p, ?_⟩, hp⟩)
    refine meets_frontier_58b (latticeCell_convex _ p).isPreconnected ⟨ω, hp, hω⟩
      ⟨lcPt d (2 * π / L) p, lcPt_mem_latticeCell ha p, fun h1 => hk ((mem_KG_58b hL h δ ρ p).2 ⟨h1.1, ?_⟩)⟩
    have := h1.2
    rwa [mem_ball, dist_zero_right, not_lt] at this

lemma isClosed_sbox_58b (T : ℝ) : IsClosed (sbox d T) := by
  have : sbox d T = ⋂ i, {ω : E | |ω i| ≤ T} := by ext ω; simp [sbox]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

lemma isCompact_sbox_58b (T : ℝ) : IsCompact (sbox d T) := by
  refine isCompact_of_isClosed_isBounded (isClosed_sbox_58b T) ?_
  refine (isBounded_closedBall (x := (0 : E)) (r := √(∑ _i : Fin d, T ^ 2))).subset fun ω hω => ?_
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hω i) 2

lemma NG_sub_58b (L h δ ρ : ℝ) : NG_58b d L h δ ρ ⊆ sbox d ((1 - δ) * π / h + 2 * π / L) := by
  intro ω hω
  obtain ⟨⟨p, y, hy, hyf⟩, hp⟩ := mem_iUnion.1 hω
  have hy' : y ∈ sbox d ((1 - δ) * π / h) := by
    have h1 : closure (Chd h δ \ ball (0 : E) ρ) ⊆ sbox d ((1 - δ) * π / h) :=
      closure_minimal (fun x hx => hx.1) (isClosed_sbox_58b _)
    exact h1 (frontier_subset_closure hyf)
  intro i
  have h1 := abs_sub_lcPt_le hp i
  have h2 := abs_sub_lcPt_le hy i
  have h3 := hy' i
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma integrableOn_sq_58b {u : E → ℝ} (hu : Measurable u) {S : Set E} (hS : IsCompact S) {M : ℝ}
    (hM : ∀ ω ∈ S, |u ω| ≤ M) : IntegrableOn (fun ω => u ω ^ 2) S := by
  refine IntegrableOn.of_bound hS.measure_lt_top (hu.pow_const 2).aestronglyMeasurable (M ^ 2) ?_
  refine (ae_restrict_iff' hS.measurableSet).2 (Filter.Eventually.of_forall fun ω hω => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM ω hω) 2

/-- A function comparable within `r_L` is bounded on compacts. -/
lemma bdd_of_comp_58b {L : ℝ} (hL : 0 < L) {ob : E → ℝ} {Cs : ℝ}
    (hob : ∀ ω k : E, ‖ω - k‖ ≤ √d * (2 * π / L) → ob ω ≤ Cs * ob k) {S : Set E} (hS : IsCompact S) :
    ∃ M, ∀ ω ∈ S, ob ω ≤ M := by
  obtain ⟨t, -, hcov⟩ := hS.elim_nhds_subcover (fun k => {ω | ‖ω - k‖ ≤ √d * (2 * π / L)}) fun k _ => by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      refine Filter.univ_mem' fun ω => ?_
      show ‖ω - k‖ ≤ _
      rw [Subsingleton.elim ω k, sub_self, norm_zero]; positivity
    · have hr : 0 < √d * (2 * π / L) := by positivity
      refine Filter.mem_of_superset (ball_mem_nhds k hr) fun ω hω => ?_
      rw [mem_ball, dist_eq_norm] at hω; exact hω.le
  refine ⟨∑ k ∈ t, |Cs * ob k|, fun ω hω => ?_⟩
  obtain ⟨k, hk, hωk⟩ := mem_iUnion₂.1 (hcov hω)
  calc ob ω ≤ Cs * ob k := hob ω k hωk
    _ ≤ |Cs * ob k| := le_abs_self _
    _ ≤ _ := Finset.single_le_sum (f := fun k => |Cs * ob k|) (fun _ _ => abs_nonneg _) hk

/-- `ν#K ≤ |C_h| = (2π/h)^d` when the cells of `K` lie in `C_h`. -/
lemma card_KG_58b {L h δ ρ : ℝ} (hL : 0 < L) (hh : 0 < h) (hhδ : h ≤ δ * L) :
    (∀ p ∈ KG_58b d L h δ ρ, latticeCell d (2 * π / L) p ⊆ Ch h) ∧
      (2 * π / L) ^ d * (KG_58b d L h δ ρ).card ≤ (2 * π) ^ d / h ^ d := by
  have ha : 0 < 2 * π / L := by positivity
  have hsub : ∀ p ∈ KG_58b d L h δ ρ, latticeCell d (2 * π / L) p ⊆ Ch h := fun p hp => by
    refine (cell_subset_sbox ha hp).trans (sbox_mono ?_)
    have h1 : 2 * π / L / 2 ≤ δ * π / h := by
      rw [div_div, div_le_div_iff₀ (by positivity) hh]; nlinarith [Real.pi_pos]
    have h2 : (1 - δ) * π / h = π / h - δ * π / h := by ring
    linarith
  refine ⟨hsub, ?_⟩
  have h1 : volume.real (⋃ p ∈ KG_58b d L h δ ρ, latticeCell d (2 * π / L) p) = (KG_58b d L h δ ρ).card * (2 * π / L) ^ d := by
    rw [measureReal_biUnion_finset ((latticeCell_disjoint ha).set_pairwise _) (fun p _ => latticeCell_measurableSet _ _)
      (fun p _ => (latticeCell_volume_lt_top ha p).ne)]
    simp [latticeCell_real_volume ha]
  have h2 : volume.real (⋃ p ∈ KG_58b d L h δ ρ, latticeCell d (2 * π / L) p) ≤ volume.real (sbox d (π / h)) :=
    measureReal_mono (iUnion₂_subset hsub) (volume_sbox_lt_top _).ne
  rw [h1, volume_sbox (by positivity)] at h2
  rw [mul_comm, ← div_pow]
  refine h2.trans (le_of_eq ?_)
  congr 1; ring

/-- **`lem:tv-gridsum`** (supp/tool_test.tex). `F_h` satisfies (i)-(iv) of `sec:taper` for `h ∈ (0,1]` with the constants
`β, C_f, c₀, C_I, C_g` (`GridCls_58b`; evenness and periodicity are not needed); `|D| > 0`, `χ ∈ C_c^∞(D°)` real, `χ ≢ 0`, supported in a
cube of side `L`; `δ ∈ (0,½]`; `A ≥ 0`, `C_* ≥ 1`. ALL constants and thresholds are chosen before `F`: they are uniform over the class, in
particular in `θ` for `F = f_{θ,h}`. In all parts `G_h = hℤ^d ∩ D = {hm_i : i < n}`, `u_k = Φa^k/‖Φa^k‖ ∈ V` (unit vectors, first
conjunct), `σ_k = ⟨Su_k,u_k⟩_{L²(C_h)}`.
(a), (b): `C` before `M`; for `h ≤ h₀(M)` and all `s, m̄, ō, C_R, ρ, R` as in the lemma (`‖s‖_∞ ≤ Sinf`, `τ'_{R,A}` = `tauT χ (A+2β) R`,
`osc_R(s)(k) = sup_{|ξ|≤R}|s(k+ξ)-s(k)|`; the periodicity of `s, m̄, ō` is not needed).
(c): `1+o(1)`: for every `ε > 0` there are `ρ₀, h₀` and a number `θ`, `|θ-1| ≤ ε`, valid for `h ≤ h₀`, `ρ ≥ ρ₀`, all `F`, `s`, `η`.
Last conjunct: for `F_h = f_h` (folded) and `g_h = sF_h`, `tr(SΠSΠ) = tr(Σ[f]⁻¹Σ[g]Σ[f]⁻¹Σ[g])`, `dim V = n`. -/
theorem lem_tv_gridsum_paper_58b {β Cf c0 CI Cg : ℝ} (hβ : 0 ≤ β) (hCf : 0 < Cf) (hc0 : 0 < c0) (hCI : 0 ≤ CI)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD0 : 0 < volume.real D)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hχD : tsupport χ ⊆ interior D)
    (x₀ : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube x₀ L) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {A Cs : ℝ} (hA : 0 ≤ A) (hCs : 1 ≤ Cs) :
    (∃ h0 > 0, ∀ F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, (∀ h, 0 < h → h ≤ 1 → GridCls_58b β Cf c0 CI Cg h (F h)) →
      ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ {n : ℕ} (m : Fin n → Fin d → ℤ), Function.Injective m →
      Set.range m = {p | h • zE p ∈ D} → ∀ k ∈ Chd h δ, ‖uG_58b h (F h) χ m k‖ = 1) ∧
    -- (a), (b)
    (∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 0 ≤ M → ∃ CM : ℝ, 0 ≤ CM ∧ ∃ h0 > 0,
      ∀ F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, (∀ h, 0 < h → h ≤ 1 → GridCls_58b β Cf c0 CI Cg h (F h)) →
      ∀ h : ℝ, 0 < h → h ≤ h0 →
      ∀ {n : ℕ} (m : Fin n → Fin d → ℤ), Function.Injective m → Set.range m = {p | h • zE p ∈ D} →
      ∀ (s mb ob : EuclideanSpace ℝ (Fin d) → ℝ) (Sinf : ℝ) (CR : ℝ → ℝ), Measurable s → Measurable mb → Measurable ob →
      (∀ ω, |s ω| ≤ Sinf) → (∀ ω, 0 ≤ ob ω) → (∀ ω, |s ω| ≤ mb ω) → (∀ ω ξ, mb (ω + ξ) ≤ Cs * (1 + ‖ξ‖) ^ A * mb ω) →
      (∀ ω k, ‖ω - k‖ ≤ √d * (2 * π / L) → Cs⁻¹ * ob k ≤ ob ω ∧ ob ω ≤ Cs * ob k) → (∀ R, 0 ≤ CR R) →
      (∀ R, 0 ≤ R → ∀ k ∈ Chd h δ, 2 * R ≤ ‖k‖ → ∀ ξ, ‖ξ‖ ≤ R → |s (k + ξ) - s k| ≤ CR R * ob k) →
      ∀ R ρ : ℝ, 0 ≤ R → 2 * R ≤ ρ → 2 * (√d * (2 * π / L)) ≤ ρ →
      let kp : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun p => lcPt d (2 * π / L) p
      let σ : (Fin d → ℤ) → ℝ := fun p =>
        (⟪(uG_58b h (F h) χ m (kp p) : L2Ch_56g d h), SG_58b h (F h) m s (uG_58b h (F h) χ m (kp p))⟫_ℂ).re
      -- (a)
      (2 * π / L) ^ d * ∑ p ∈ KG_58b d L h δ ρ, (σ p - s (kp p)) ^ 2 ≤
        C * (CR R ^ 2 * (∫ ω in Ch h, ob ω ^ 2) + tauT χ (A + 2 * β) R ^ 2 * (∫ ω in Ch h, mb ω ^ 2) +
          CM * h ^ (2 * M - d) * Sinf ^ 2) ∧
      -- (b)
      (∫ ω in Chd h δ \ ball 0 ρ, s ω ^ 2) -
          C * CR (√d * (2 * π / L)) * √(∫ ω in Ch h, ob ω ^ 2) * √(∫ ω in Ch h, mb ω ^ 2) -
          C * (∫ ω in NG_58b d L h δ ρ, mb ω ^ 2) ≤
        (2 * π / L) ^ d * ∑ p ∈ KG_58b d L h δ ρ, s (kp p) ^ 2) ∧
    -- (c)
    (∀ ε > 0, ∃ ρ0 : ℝ, ∃ h0 > 0, ∃ θ : ℝ, |θ - 1| ≤ ε ∧
      ∀ F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, (∀ h, 0 < h → h ≤ 1 → GridCls_58b β Cf c0 CI Cg h (F h)) →
      ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ ρ : ℝ, ρ0 ≤ ρ →
      ∀ {n : ℕ} (m : Fin n → Fin d → ℤ), Function.Injective m → Set.range m = {p | h • zE p ∈ D} →
      ∀ (s : EuclideanSpace ℝ (Fin d) → ℝ) (Sinf : ℝ), Measurable s → (∀ ω, |s ω| ≤ Sinf) → ∀ η : ℝ, 0 < η → η ≤ 1 →
      let kp : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun p => lcPt d (2 * π / L) p
      let σ : (Fin d → ℤ) → ℝ := fun p =>
        (⟪(uG_58b h (F h) χ m (kp p) : L2Ch_56g d h), SG_58b h (F h) m s (uG_58b h (F h) χ m (kp p))⟫_ℂ).re
      volume.real D * eff (∫ x, χ x ^ 2) (∫ x, χ x ^ 4) (volume.real D) / (2 * π) ^ d * θ *
          ((1 - η) * ((2 * π / L) ^ d * ∑ p ∈ KG_58b d L h δ ρ, s (kp p) ^ 2) -
            η⁻¹ * ((2 * π / L) ^ d * ∑ p ∈ KG_58b d L h δ ρ, (σ p - s (kp p)) ^ 2)) ≤
        trSq_57b (SG_58b h (F h) m s)) ∧
    -- the covariance trace
    ∀ F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, (∀ h, 0 < h → h ≤ 1 → GridCls_58b β Cf c0 CI Cg h (F h)) →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f g : (Fin d → ℝ) → ℝ, GridSymb_56g h f → (∀ ω, 0 < f ω) → GridSymb_56g h g →
      F h = foldE h f → ∀ {n : ℕ} (m : Fin n → Fin d → ℤ), Function.Injective m →
      ∀ (s : EuclideanSpace ℝ (Fin d) → ℝ) (Sinf : ℝ), Measurable s → (∀ ω, |s ω| ≤ Sinf) →
      (∀ ω, foldE h g ω = s ω * foldE h f ω) →
      Module.finrank ℂ (VG_58b h (F h) m) = n ∧ trSq_57b (SG_58b h (F h) m s) =
        ((SigG_56g h m f)⁻¹ * SigG_56g h m g * ((SigG_56g h m f)⁻¹ * SigG_56g h m g)).trace := by
  have hδ' : δ ≤ 1 := by linarith
  have ha : 0 < 2 * π / L := by positivity
  set r := √d * (2 * π / L) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr2 : 2 * π / L * √d / 2 ≤ r := by rw [hr]; nlinarith [mul_nonneg (Real.sqrt_nonneg (d : ℝ)) ha.le]
  -- `χ = 0` on `hℤ^d ∖ G_h`
  have hχ0 : ∀ {h : ℝ} {n : ℕ} {m : Fin n → Fin d → ℤ}, Set.range m = {p | h • zE p ∈ D} →
      ∀ p, p ∉ Set.range m → χ (h • zE p) = 0 := fun {h n m} hm p hp => by
    by_contra h0
    have h3 : h • zE p ∈ D := interior_subset (hχD (subset_tsupport χ h0))
    exact hp (hm ▸ h3)
  have hyp : ∀ {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}, (∀ h, 0 < h → h ≤ 1 → GridCls_58b β Cf c0 CI Cg h (F h)) →
      GridHyp F β Cf c0 CI := fun hF =>
    ⟨hβ, fun h h1 h2 => (hF h h1 h2).ratio, hc0, fun h h1 h2 => (hF h h1 h2).lower, fun h h1 h2 => (hF h h1 h2).intC⟩
  obtain ⟨c1, hc1, h1, hh1, hlow⟩ := taper_lower_unif hβ hCf hc0 hCI hχ hne hδ hδ'
  have hNpos : ∀ F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, (∀ h, 0 < h → h ≤ 1 → GridCls_58b β Cf c0 CI Cg h (F h)) →
      ∀ h, 0 < h → h ≤ min 1 h1 → ∀ k ∈ Chd h δ, 0 < Nk (F h) h χ k := fun F hF h hh hh' k hk =>
    lt_of_lt_of_le (mul_pos hc1 ((hF h hh (hh'.trans (min_le_left _ _))).ratio.pos k))
      (hlow F (hyp hF) h hh (hh'.trans (min_le_right _ _)) k hk)
  refine ⟨⟨min 1 h1, lt_min one_pos hh1, fun F hF h hh hh' n m hm hmD k hk =>
    norm_uG_58b (hF h hh (hh'.trans (min_le_left _ _))).ratio hm (hχ0 hmD) (hNpos F hF h hh hh' k hk)⟩, ?_, ?_, ?_⟩
  · -- (a), (b)
    set Cs' := Cs * (1 + r) ^ A with hCs'def
    have hrA : 1 ≤ (1 + r) ^ A := Real.one_le_rpow (by linarith) hA
    have hCsle : Cs ≤ Cs' := le_mul_of_one_le_right (by linarith) hrA
    have hCs' : 1 ≤ Cs' := hCs.trans hCsle
    obtain ⟨C, hC, ha'⟩ := gridsum_a_unif_58b hβ hCf hc0 hCI hχ hne hδ hδ' hA hCs'
    set C2 := 3 * Cs' ^ 2 * (1 + C ^ 2) + (1 + Cs') * Cs' ^ 2 + 3 with hC2
    have hC2a : 3 * Cs' ^ 2 ≤ C2 := by have : 0 ≤ 3 * Cs' ^ 2 * C ^ 2 := by positivity
                                       have : 0 ≤ (1 + Cs') * Cs' ^ 2 := by positivity
                                       rw [hC2]; nlinarith
    have hC2b : 3 * Cs' ^ 2 * C ^ 2 ≤ C2 := by have : 0 ≤ 3 * Cs' ^ 2 := by positivity
                                               have : 0 ≤ (1 + Cs') * Cs' ^ 2 := by positivity
                                               rw [hC2]; nlinarith
    have hC2c : 3 ≤ C2 := by have : 0 ≤ 3 * Cs' ^ 2 * (1 + C ^ 2) := by positivity
                             have : 0 ≤ (1 + Cs') * Cs' ^ 2 := by positivity
                             rw [hC2]; linarith
    have hC2d : (1 + Cs') * Cs' ^ 2 ≤ C2 := by have : 0 ≤ 3 * Cs' ^ 2 * (1 + C ^ 2) := by positivity
                                               rw [hC2]; linarith
    refine ⟨C2, by linarith, fun M hM => ?_⟩
    obtain ⟨CM, hCM, h2, hh2, ha'⟩ := ha' M hM
    refine ⟨(2 * π) ^ d * CM ^ 2, by positivity, min (min 1 h1) (min h2 (δ * L)), by positivity, ?_⟩
    intro F hF h hh hhle n m hm hmD s mb ob Sinf CR hsm hmbm hobm hsinf hob0 hsmb hgrow hobc hCR hosc R ρ hR hRρ hrρ kp σ
    have hle1 : h ≤ 1 := hhle.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hle2 : h ≤ h2 := hhle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hle3 : h ≤ δ * L := hhle.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hFh := (hF h hh hle1).ratio
    obtain ⟨hsub, hcard⟩ := card_KG_58b (d := d) (ρ := ρ) hL hh hle3
    have hσ : ∀ p, σ p = sQ (F h) s h χ (kp p) / Nk (F h) h χ (kp p) := fun p =>
      sigma_uG_58b hFh hm (hχ0 hmD) hsm hsinf (kp p)
    have hmem : ∀ p ∈ KG_58b d L h δ ρ, kp p ∈ Chd h δ ∧ ρ ≤ ‖kp p‖ := fun p hp => (mem_KG_58b hL h δ ρ p).1 hp
    have hcell : ∀ p, ∀ ω ∈ latticeCell d (2 * π / L) p, ‖ω - kp p‖ ≤ r := fun p ω hω => (norm_sub_lcPt_le ha hω).trans hr2
    have hmb0 : ∀ ω, 0 ≤ mb ω := fun ω => (abs_nonneg _).trans (hsmb ω)
    have hmbcomp : ∀ ω k : EuclideanSpace ℝ (Fin d), ‖ω - k‖ ≤ r → mb ω ≤ Cs' * mb k := fun ω k h3 => by
      have h4 := hgrow k (ω - k)
      rw [add_sub_cancel] at h4
      refine h4.trans (mul_le_mul_of_nonneg_right ?_ (hmb0 k))
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hA) (by linarith)
    have hobcomp : ∀ ω k : EuclideanSpace ℝ (Fin d), ‖ω - k‖ ≤ r → ob ω ≤ Cs' * ob k := fun ω k h3 =>
      (hobc ω k h3).2.trans (mul_le_mul_of_nonneg_right hCsle (hob0 k))
    have hcomm : ∀ ω k : EuclideanSpace ℝ (Fin d), ‖ω - k‖ ≤ r → ‖k - ω‖ ≤ r := fun ω k h3 => by rwa [norm_sub_rev]
    -- integrability
    have hint : ∀ {S : Set (EuclideanSpace ℝ (Fin d))}, IsCompact S →
        IntegrableOn (fun ω => mb ω ^ 2) S ∧ IntegrableOn (fun ω => ob ω ^ 2) S := fun {S} hS => by
      obtain ⟨M1, hM1⟩ := bdd_of_comp_58b hL hmbcomp hS
      obtain ⟨M2, hM2⟩ := bdd_of_comp_58b hL hobcomp hS
      exact ⟨integrableOn_sq_58b hmbm hS fun ω hω => by rw [abs_of_nonneg (hmb0 ω)]; exact hM1 ω hω,
        integrableOn_sq_58b hobm hS fun ω hω => by rw [abs_of_nonneg (hob0 ω)]; exact hM2 ω hω⟩
    obtain ⟨hmbi, hobi⟩ := hint (isCompact_Ch (d := d) h)
    have hmbN := (hint (isCompact_sbox_58b (d := d) ((1 - δ) * π / h + 2 * π / L))).1.mono_set (NG_sub_58b L h δ ρ)
    set Io := ∫ ω in Ch h, ob ω ^ 2
    set Im := ∫ ω in Ch h, mb ω ^ 2
    have hIo : 0 ≤ Io := integral_nonneg fun ω => sq_nonneg _
    have hIm : 0 ≤ Im := integral_nonneg fun ω => sq_nonneg _
    constructor
    · -- (a)
      have h3 := ha' F (hyp hF) h hh hle2 (KG_58b d L h δ ρ) (latticeCell d (2 * π / L)) kp ((2 * π / L) ^ d)
        (fun p _ => latticeCell_measurableSet _ p) ((latticeCell_disjoint ha).set_pairwise _) hsub (by positivity)
        (fun p _ => latticeCell_real_volume ha p) (fun p _ => latticeCell_volume_lt_top ha p) (fun p hp => (hmem p hp).1)
        s mb ob Sinf R (CR R) hsm hsmb (fun ω ξ => (hgrow ω ξ).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCsle (by positivity)) (hmb0 ω))) hsinf hR (hCR R) hob0 hobi hmbi
        (fun p hp => hosc R hR _ (hmem p hp).1 (hRρ.trans (hmem p hp).2))
        (fun p _ ω hω => hobcomp _ _ (hcomm _ _ (hcell p ω hω))) (fun p _ ω hω => hmbcomp _ _ (hcomm _ _ (hcell p ω hω)))
      simp only [hσ]
      refine h3.trans ?_
      have k3 : (2 * π / L) ^ d * (KG_58b d L h δ ρ).card * (CM * Sinf * h ^ M) ^ 2 ≤
          (2 * π) ^ d * CM ^ 2 * h ^ (2 * M - d) * Sinf ^ 2 := by
        have e : h ^ (2 * M - d) = (h ^ M) ^ 2 / h ^ d := by
          rw [Real.rpow_sub hh, Real.rpow_natCast, ← Real.rpow_natCast (h ^ M), ← Real.rpow_mul hh.le]
          congr 2; push_cast; ring
        calc _ ≤ (2 * π) ^ d / h ^ d * (CM * Sinf * h ^ M) ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
          _ = _ := by rw [e]; ring
      have k1 : 3 * (CR R ^ 2 * Cs' ^ 2 * Io) ≤ C2 * (CR R ^ 2 * Io) := by
        have := mul_le_mul_of_nonneg_right hC2a (mul_nonneg (sq_nonneg (CR R)) hIo)
        linarith
      have k2 : 3 * ((C * tauT χ (A + 2 * β) R) ^ 2 * Cs' ^ 2 * Im) ≤ C2 * (tauT χ (A + 2 * β) R ^ 2 * Im) := by
        have := mul_le_mul_of_nonneg_right hC2b (mul_nonneg (sq_nonneg (tauT χ (A + 2 * β) R)) hIm)
        linarith
      have k4 : 0 ≤ (2 * π) ^ d * CM ^ 2 * h ^ (2 * M - d) * Sinf ^ 2 := by positivity
      have k5 := mul_le_mul_of_nonneg_right hC2c k4
      linarith
    · -- (b)
      have h3 := cell_sum_ge volume (KG_58b d L h δ ρ) (latticeCell d (2 * π / L)) (fun p _ => latticeCell_measurableSet _ p)
        ((latticeCell_disjoint ha).set_pairwise _) (measurableSet_Ch h) (NG_meas_58b L h δ ρ) hsub (cover_58b hL h δ ρ)
        (ν := (2 * π / L) ^ d) (by positivity) (fun p _ => latticeCell_real_volume ha p)
        (fun p _ => latticeCell_volume_lt_top ha p) kp s ob mb hsm hob0 hsmb hobi hmbi hmbN (Cr := (1 + Cs') * CR r) (Cs := Cs')
        (mul_nonneg (by linarith) (hCR r)) (by linarith)
        (fun p hp ω hω => by
          have h4 := hosc r hr0 _ (hmem p hp).1 (hrρ.trans (hmem p hp).2) (ω - kp p) (hcell p ω hω)
          rw [add_sub_cancel] at h4
          refine (osc_sq_le h4 (hsmb ω) (hsmb (kp p)) (hmbcomp _ _ (hcell p ω hω))).trans (le_of_eq ?_)
          ring)
        (fun p _ ω hω => hobcomp _ _ (hcomm _ _ (hcell p ω hω))) (fun p _ ω hω => hmbcomp _ _ (hcomm _ _ (hcell p ω hω)))
      have hIN : 0 ≤ ∫ ω in NG_58b d L h δ ρ, mb ω ^ 2 := integral_nonneg fun ω => sq_nonneg _
      have k1 : (1 + Cs') * CR r * Cs' ^ 2 * √Io * √Im ≤ C2 * CR r * √Io * √Im := by
        have h5 : 0 ≤ CR r * √Io * √Im := mul_nonneg (mul_nonneg (hCR r) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        have := mul_le_mul_of_nonneg_right hC2d h5
        linarith
      have k2 : ∫ ω in NG_58b d L h δ ρ, mb ω ^ 2 ≤ C2 * ∫ ω in NG_58b d L h δ ρ, mb ω ^ 2 :=
        le_mul_of_one_le_left hIN (by linarith)
      linarith
  · -- (c)
    intro ε hε
    set I2 := ∫ x, χ x ^ 2
    set I4 := ∫ x, χ x ^ 4
    have hI2 : 0 < I2 := MLEJets.PcLower.integral_taper_pow_pos hχ hne two_ne_zero even_two
    have hI4 : 0 < I4 := MLEJets.PcLower.integral_taper_pow_pos hχ hne four_ne_zero (by decide)
    set g0 := L ^ d * I4 / I2 ^ 2
    have hg0 : 0 < g0 := by positivity
    obtain ⟨ρ0, h2, hh2, hthree⟩ := taper_three_unif_58b (Cf := Cf) (CI := CI) (Cg := Cg) hβ hc0 hχ hne hδ hδ' x₀ hL hsupp (g0 * ε) (by positivity)
    refine ⟨ρ0, min (min 1 h1) h2, by positivity, (1 + ε)⁻¹, ?_, ?_⟩
    · have h3 : (1 + ε)⁻¹ - 1 = -(ε / (1 + ε)) := by field_simp; ring
      rw [h3, abs_neg, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
      nlinarith
    intro F hF h hh hhle ρ hρ n m hm hmD s Sinf hsm hsinf η hη hη1 kp σ
    have hle1 : h ≤ 1 := hhle.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hFh := (hF h hh hle1).ratio
    have hmem : ∀ p ∈ KG_58b d L h δ ρ, kp p ∈ Chd h δ ∧ ρ ≤ ‖kp p‖ := fun p hp => (mem_KG_58b hL h δ ρ p).1 hp
    set K := KG_58b d L h δ ρ
    have hS := SG_symm_58b (F h) m (h := h) hsm hsinf
    have hrow : ∀ k : K, ∑ l : K, ‖⟪(uG_58b h (F h) χ m (kp k) : L2Ch_56g d h), (uG_58b h (F h) χ m (kp l) : L2Ch_56g d h)⟫_ℂ‖ ^ 2 ≤
        g0 + g0 * ε := fun k => by
      have h3 := hthree F hF h hh (hhle.trans (min_le_right _ _)) k (hmem k k.2).1 (hρ.trans (hmem k k.2).2) K fun p hp => (hmem p hp).1
      rw [← Finset.sum_coe_sort K] at h3
      simp only [inner_uG_58b hFh hm (hχ0 hmD)]
      exact h3
    have hl := lower_57b hS (fun k : K => uG_58b h (F h) χ m (kp k))
      (fun k => norm_uG_58b hFh hm (hχ0 hmD) (hNpos F hF h hh (hhle.trans (min_le_left _ _)) _ (hmem k k.2).1)) (Or.inr hrow)
    refine le_trans ?_ hl
    rw [← gridsum_constant (d := d) hL hI2 hI4 hD0]
    have hν : 0 < (2 * π / L) ^ d := by positivity
    have e1 : ((2 * π / L) ^ d)⁻¹ * (L ^ d * I4 / I2 ^ 2)⁻¹ * (1 + ε)⁻¹ *
        ((1 - η) * ((2 * π / L) ^ d * ∑ p ∈ K, s (kp p) ^ 2) - η⁻¹ * ((2 * π / L) ^ d * ∑ p ∈ K, (σ p - s (kp p)) ^ 2)) =
        (g0 + g0 * ε)⁻¹ * ∑ k : K, ((1 - η) * s (kp k) ^ 2 - η⁻¹ * (σ k - s (kp k)) ^ 2) := by
      rw [Finset.sum_coe_sort K fun p => (1 - η) * s (kp p) ^ 2 - η⁻¹ * (σ p - s (kp p)) ^ 2, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, show g0 + g0 * ε = g0 * (1 + ε) by ring, mul_inv]
      have : ((2 * π / L) ^ d)⁻¹ * (2 * π / L) ^ d = 1 := inv_mul_cancel₀ hν.ne'
      show ((2 * π / L) ^ d)⁻¹ * g0⁻¹ * (1 + ε)⁻¹ * _ = _
      linear_combination (g0⁻¹ * (1 + ε)⁻¹ * ((1 - η) * ∑ p ∈ K, s (kp p) ^ 2 - η⁻¹ * ∑ p ∈ K, (σ p - s (kp p)) ^ 2)) * this
    rw [e1]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
    have hsq := GaussianLean.sq_add_ge (s (kp k)) (σ k - s (kp k)) η hη
    rw [add_sub_cancel, div_eq_inv_mul] at hsq
    exact hsq
  · intro F hF h hh hle1 f g hf hpos hg hFf n m hm s Sinf hsm hsinf hgs
    have hFh := (hF h hh hle1).ratio
    rw [hFf] at hFh ⊢
    exact trace_grid_58b hh hf hpos hg hFh hm hsm hsinf hgs

end MLEJets.TV57b

#print axioms MLEJets.TV57b.lem_tv_gridsum_paper_58b

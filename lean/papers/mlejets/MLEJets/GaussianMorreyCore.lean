import MLEJets.GaussianD1Core
import AsymptoticStats.Morrey

/-!
# Matrix conditions of (d) in first-derivative form (Morrey route), matrix level

First-derivative replacements of the matrix conditions `LkSupMatCond` (Step 3 of the proof of (d)) and
`LkTailMatCond` (Step 2) of `MLEJets.GaussianD1Core`, as in the paper's `lem:lk-sup` (`source/tool_lik.tex`, Morrey's
inequality, Gilbarg–Trudinger §7.8): instead of all mixed partials `∂_S`, only the field and its first partials
`∂ᵢ` in `w = (u,v)` are required, with `s`-th moments for one `s > max 1 (q + r)`
(`AsymptoticStats.unifQuadApproxOn_of_jointCube_gaussian_morrey`, `AsymptoticStats.measure_exists_box_whitenedQuad_le`).

## Main results

* `LkSupMatCondD1`, `unifQuadApproxOn_of_lkSupMatCondD1`: the residual condition on the joint cube ⇒ the (d3)
  conclusion `UnifQuadApproxOn` on `H₁` (same conclusion as `unifQuadApproxOn_of_lkSupMatCond`).
* `cubeMomD1`, `LkTailMatCondD1`, `far_chaos_le_D1`: the unit-cube condition ⇒ the far-region chaos bound (same
  conclusion as `far_chaos_le`; the chaos moment bound is the proved `chaosConst`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open AsymptoticStats (HasFirstPartials chaosMom box whMomConst UnifQuadApproxOn)
open scoped ENNReal

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}

/-- **The residual matrix condition of (d3), first-derivative form** (`lem:lk-sup` via Morrey's inequality). For a
parametrization `φ : ℝ^κ → N` covering `H₁` by `[-T₀,T₀]^κ`: the whitened residual matrix
`Np n (u,v) = resMat(u, φ v)` and the deterministic part `cp n (u,v) = resConst(u, φ v)` have continuous first partials
`Np' n i`, `cp' n i` in `w = (u,v)` (entrywise; `HasFirstPartials`), the matrices are symmetric, and for one
`s > max 1 (q + |κ|)` and every `T`:
`∫_{[-T,T]^{q+|κ|}} ((2 tr Np²)^{s/2} + |cp|^s) → 0` and `∫_{[-T,T]^{q+|κ|}} ∑ᵢ ((2 tr Np'ᵢ²)^{s/2} + |cp'ᵢ|^s) → 0`. -/
structure LkSupMatCondD1 (C : CovData m q N) (H₁ : Set N) {κ : Type*} [Fintype κ] (φ : (κ → ℝ) → N)
    (T₀ s : ℝ) (Np : ∀ n, (Fin q ⊕ κ → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (Np' : ∀ n, Fin q ⊕ κ → (Fin q ⊕ κ → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (cp : ℕ → (Fin q ⊕ κ → ℝ) → ℝ) (cp' : ℕ → Fin q ⊕ κ → (Fin q ⊕ κ → ℝ) → ℝ) : Prop where
  /-- `H₁ ⊆ φ([-T₀,T₀]^κ)`. -/
  cover : H₁ ⊆ φ '' Set.univ.pi fun _ => Icc (-T₀) T₀
  /-- `Np' n i = ∂ᵢ Np n`, entrywise. -/
  partials_mat : ∀ n a b, HasFirstPartials (fun w => Np n w a b) (fun i w => Np' n i w a b)
  /-- `cp' n i = ∂ᵢ cp n`. -/
  partials_const : ∀ n, HasFirstPartials (cp n) (cp' n)
  /-- `Np n w` is symmetric. -/
  symm : ∀ n w, (Np n w)ᵀ = Np n w
  /-- `Np' n i w` is symmetric. -/
  symm' : ∀ n i w, (Np' n i w)ᵀ = Np' n i w
  /-- `Np n (u,v) = resMat(u, φ v)`. -/
  mat_eq : ∀ n u v, Np n (Sum.elim u v) = C.resMat n u (φ v)
  /-- `cp n (u,v) = resConst(u, φ v)`. -/
  const_eq : ∀ n u v, cp n (Sum.elim u v) = C.resConst n u (φ v)
  /-- `s > 1`. -/
  one_lt : 1 < s
  /-- `s > q + |κ|` (Morrey). -/
  dim_lt : (Fintype.card (Fin q ⊕ κ) : ℝ) < s
  /-- moments of the field on cubes tend to `0`. -/
  lim0 : ∀ T : ℝ, Tendsto (fun n => ∫⁻ w in Set.univ.pi fun _ : Fin q ⊕ κ => Icc (-T) T,
    chaosMom s (Np n w) (cp n w)) atTop (𝓝 0)
  /-- moments of the first partials on cubes tend to `0`. -/
  lim1 : ∀ T : ℝ, Tendsto (fun n => ∫⁻ w in Set.univ.pi fun _ : Fin q ⊕ κ => Icc (-T) T,
    ∑ i, chaosMom s (Np' n i w) (cp' n i w)) atTop (𝓝 0)

variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}

/-- **(d3) on `H₁` from the first-derivative residual condition**: `LkSupMatCondD1` gives
`sup_{‖u‖≤T, η∈H₁}|Lₙ(u,η) - Lₙ(0,η) - (uᵀZₙ(η₀) - ½uᵀΓₙ(η₀)u)| = o_P(1)` under `P₀` (`UnifQuadApproxOn`), by
`AsymptoticStats.unifQuadApproxOn_of_jointCube_gaussian_morrey`. -/
theorem unifQuadApproxOn_of_lkSupMatCondD1 (hX : IsCovExper X C) {H₁ : Set N} {κ : Type*} [Fintype κ]
    {φ : (κ → ℝ) → N} {T₀ s : ℝ} {Np : ∀ n, (Fin q ⊕ κ → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {Np' : ∀ n, Fin q ⊕ κ → (Fin q ⊕ κ → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {cp : ℕ → (Fin q ⊕ κ → ℝ) → ℝ} {cp' : ℕ → Fin q ⊕ κ → (Fin q ⊕ κ → ℝ) → ℝ}
    (h : LkSupMatCondD1 C H₁ φ T₀ s Np Np' cp cp') :
    UnifQuadApproxOn (Pb X X.η₀) (fun n u η ω => X.L n u η ω - X.L n 0 η ω)
      (fun n => X.Z n X.η₀) (fun n => X.Γ n X.η₀) H₁ := by
  have hP : Pb X X.η₀ = fun n => multivariateGaussian 0 (C.Sig n 0 C.η₀) :=
    funext fun n => by simp only [Pb, hX.P_eq, hX.η₀_eq]
  rw [hP, hX.L_eq, hX.Z_eq, hX.Γ_eq, hX.η₀_eq]
  refine AsymptoticStats.unifQuadApproxOn_of_jointCube_gaussian_morrey
    (fun n => (C.Sig_pd n 0 C.η₀).posSemidef) (fun n => C.wh_whiten n C.η₀) h.cover h.partials_mat
    h.partials_const h.symm h.symm' (fun n y u v => ?_) h.one_lt h.dim_lt h.lim0 h.lim1
  rw [h.mat_eq, h.const_eq]
  exact C.residual_eq_whitened n u (φ v) y

/-- **First-derivative cube moment** of a matrix field on the unit cube `[-½,½]^ι`:
`∫_{[-½,½]^ι} ((2 tr M²)^{s/2} + ∑ᵢ (2 tr M'ᵢ²)^{s/2})`, the bound on `E sup_{cube}|chaos|^s` up to constants
(Morrey). -/
noncomputable def cubeMomD1 {ι : Type*} [Fintype ι] {k : ℕ} (s : ℝ) (M : (ι → ℝ) → Matrix (Fin k) (Fin k) ℝ)
    (M' : ι → (ι → ℝ) → Matrix (Fin k) (Fin k) ℝ) : ℝ≥0∞ :=
  ∫⁻ w in Set.univ.pi fun _ : ι => Icc (-(1 / 2) : ℝ) (1 / 2), (chaosMom s (M w) 0 + ∑ i, chaosMom s (M' i w) 0)

/-- **The matrix condition of Step 2, first-derivative form** (the input of `lem:lk-sup` on unit cubes via Morrey's
inequality): `Uₙ` is covered by the unit cubes `cⱼ + [-½,½]^q` (sup norm), `H₁ ⊆ φ([-½,½]^κ)`; on each cube the chaos
matrix `Np n j (u,v) = Nₙ(cⱼ + u, φ v)` has continuous first partials `Np' n j i` (entrywise), all symmetric; for one
`s > max 1 (q + |κ|)`, `∑_{j : ‖cⱼ‖ ≥ T} cubeMomD1 s / ‖cⱼ‖^{2s}` is small for large `T`, uniformly in large `n`. -/
structure LkTailMatCondD1 (C : CovData m q N) (U : ℕ → Set (Fin q → ℝ)) (H₁ : Set N) {κ : Type*} [Fintype κ]
    (φ : (κ → ℝ) → N) (s : ℝ) (ctr : ℕ → ℕ → Fin q → ℝ)
    (Np : ∀ n, ℕ → (Fin q ⊕ κ → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (Np' : ∀ n, ℕ → Fin q ⊕ κ → (Fin q ⊕ κ → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ) : Prop where
  /-- `H₁ ⊆ φ([-½,½]^κ)`. -/
  cover_H : H₁ ⊆ φ '' Set.univ.pi fun _ => Icc (-(1 / 2)) (1 / 2)
  /-- every `u ∈ Uₙ` lies in some cube `cⱼ + [-½,½]^q`. -/
  cover_U : ∀ n, ∀ u ∈ U n, ∃ j, ‖u - ctr n j‖ ≤ 1 / 2
  /-- `Np' n j i = ∂ᵢ (Np n j)`, entrywise. -/
  partials : ∀ n j a b, HasFirstPartials (fun w => Np n j w a b) (fun i w => Np' n j i w a b)
  /-- `Np n j w` is symmetric. -/
  symm : ∀ n j w, (Np n j w)ᵀ = Np n j w
  /-- `Np' n j i w` is symmetric. -/
  symm' : ∀ n j i w, (Np' n j i w)ᵀ = Np' n j i w
  /-- `Np n j (u,v) = Nₙ(cⱼ + u, φ v)`. -/
  mat_eq : ∀ n j u v, Np n j (Sum.elim u v) = C.chaosMat n (ctr n j + u) (φ v)
  /-- `s > 1`. -/
  one_lt : 1 < s
  /-- `s > q + |κ|` (Morrey). -/
  dim_lt : (Fintype.card (Fin q ⊕ κ) : ℝ) < s
  /-- the summed tail of the cube moments against `‖cⱼ‖^{2s}` is small, uniformly in large `n`. -/
  tail : ∀ ε > (0 : ℝ≥0∞), ∃ T : ℝ, ∀ᶠ n in atTop,
    ∑' j, (if T ≤ ‖ctr n j‖ then cubeMomD1 s (Np n j) (Np' n j) / ENNReal.ofReal (‖ctr n j‖ ^ 2) ^ s else 0) ≤ ε

/-- `[-½,½]^ι` is the box `[-½, -½ + 1]^ι`. -/
lemma unitCube_eq_box {ι : Type*} :
    (Set.univ.pi fun _ : ι => Icc (-(1 / 2) : ℝ) (1 / 2)) = box (fun _ => -(1 / 2)) 1 := by
  simp only [box]; norm_num

/-- **The chaos part is small against `c‖u‖²` on the far region, first-derivative form** (Step 2 via Morrey's
inequality on unit cubes): under `LkTailMatCondD1`, for every `c > 0`, `ε > 0` there is `T` with, eventually,
`P₀(∃ u ∈ Uₙ, ‖u‖ > T, ∃ η ∈ H₁, c‖u‖² ≤ |½((By)ᵀNₙ(u,η)(By) - tr Nₙ(u,η))|) ≤ ε` (the conclusion of
`far_chaos_le`). -/
theorem far_chaos_le_D1 {U : ℕ → Set (Fin q → ℝ)} {H₁ : Set N} {κ : Type*} [Fintype κ]
    {φ : (κ → ℝ) → N} {s : ℝ} {ctr : ℕ → ℕ → Fin q → ℝ}
    {Np : ∀ n, ℕ → (Fin q ⊕ κ → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {Np' : ∀ n, ℕ → Fin q ⊕ κ → (Fin q ⊕ κ → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (h : LkTailMatCondD1 C U H₁ φ s ctr Np Np') {c : ℝ} (hc : 0 < c) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ᶠ n in atTop, multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ U n, T < ‖u‖ ∧ ∃ η ∈ H₁,
      c * ‖u‖ ^ 2 ≤ |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
        (C.chaosMat n u η).trace)|} ≤ ε := by
  have hp0 : 0 < s := by linarith [h.one_lt]
  set cs : ℝ≥0∞ := ENNReal.ofReal (1 * (s / (s - Fintype.card (Fin q ⊕ κ)))) ^ s with hcs
  set kc : ℝ≥0∞ := (Fintype.card (Fin q ⊕ κ) : ℝ≥0∞) ^ (s - 1) with hkc
  set A : ℝ≥0∞ := 2 ^ (s - 1) * whMomConst s * (1 + cs * kc) with hA
  set a : ℝ≥0∞ := ENNReal.ofReal (c / 4) ^ s with ha
  have hcs_top : cs ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  have hkc_top : kc ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith [h.one_lt]) (ENNReal.natCast_ne_top _)
  have hA_top : A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith [h.one_lt]) (by simp)) (AsymptoticStats.whMomConst_ne_top
      h.one_lt.le)) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top hcs_top hkc_top⟩)
  have ha0 : a ≠ 0 := by
    simp [ha, ENNReal.rpow_eq_zero_iff, hc, hp0, not_lt.2 hp0.le]
  have ha_top : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  have hk_top : A / a ≠ ⊤ := ENNReal.div_ne_top hA_top ha0
  obtain ⟨T, hT⟩ := h.tail (ε / (A / a)) (ENNReal.div_pos hε.ne' hk_top)
  set T' := max T 1 with hT'
  refine ⟨T' + 1 / 2, ?_⟩
  filter_upwards [hT] with n hn
  set B := C.wh n C.η₀ with hB
  set P := multivariateGaussian 0 (C.Sig n 0 C.η₀) with hPdef
  set E : ℕ → Set (EuclideanSpace ℝ (Fin (m n))) := fun j =>
    {y | T' ≤ ‖ctr n j‖ ∧ ∃ w ∈ Set.univ.pi fun _ : Fin q ⊕ κ => Icc (-(1 / 2) : ℝ) (1 / 2),
      c / 4 * ‖ctr n j‖ ^ 2 ≤ |(1 / 2) * (quadForm (Bᵀ * Np n j w * B) y - (Np n j w).trace)|} with hE
  have hsub : {y | ∃ u ∈ U n, T' + 1 / 2 < ‖u‖ ∧ ∃ η ∈ H₁,
      c * ‖u‖ ^ 2 ≤ |(1 / 2) * (quadForm (Bᵀ * C.chaosMat n u η * B) y - (C.chaosMat n u η).trace)|} ⊆
      ⋃ j, E j := by
    rintro y ⟨u, hu, hTu, η, hη, hcu⟩
    obtain ⟨j, hj⟩ := h.cover_U n u hu
    obtain ⟨v, hv, rfl⟩ := h.cover_H hη
    have h1 : ‖u‖ - ‖ctr n j‖ ≤ 1 / 2 := (norm_sub_norm_le u (ctr n j)).trans hj
    have h2 : ‖ctr n j‖ - ‖u‖ ≤ 1 / 2 := by
      have := norm_sub_norm_le (ctr n j) u; rw [norm_sub_rev] at this; linarith
    have hT1 : 1 ≤ T' := le_max_right _ _
    refine mem_iUnion.2 ⟨j, by linarith, Sum.elim (u - ctr n j) v, ?_, ?_⟩
    · have := AsymptoticStats.sumElim_mem_cube hj hv
      rwa [max_self] at this
    · simp only [h.mat_eq, add_sub_cancel]
      refine le_trans ?_ hcu
      have hcn : 0 ≤ ‖ctr n j‖ := norm_nonneg _
      have : ‖ctr n j‖ ≤ 2 * ‖u‖ := by linarith
      calc c / 4 * ‖ctr n j‖ ^ 2 ≤ c / 4 * (2 * ‖u‖) ^ 2 := by gcongr
        _ = c * ‖u‖ ^ 2 := by ring
  have hEj : ∀ j, P (E j) ≤ (if T ≤ ‖ctr n j‖ then
      A / a * (cubeMomD1 s (Np n j) (Np' n j) / ENNReal.ofReal (‖ctr n j‖ ^ 2) ^ s) else 0) := by
    intro j
    by_cases hj : T' ≤ ‖ctr n j‖
    · have hTj : T ≤ ‖ctr n j‖ := (le_max_left _ _).trans hj
      simp only [hTj, ↓reduceIte]
      have hc1 : 1 ≤ ‖ctr n j‖ := (le_max_right _ _).trans hj
      have ht : 0 < c / 4 * ‖ctr n j‖ ^ 2 := by positivity
      set b : ℝ≥0∞ := ENNReal.ofReal (‖ctr n j‖ ^ 2) ^ s with hb
      have hMorrey := AsymptoticStats.measure_exists_box_whitenedQuad_le (C.Sig_pd n 0 C.η₀).posSemidef
        (C.wh_whiten n C.η₀) (h.partials n j) (AsymptoticStats.hasFirstPartials_const 0) (h.symm n j)
        (h.symm' n j) (fun _ => -(1 / 2)) one_pos h.one_lt h.dim_lt ht
      rw [AsymptoticStats.volume_box, ENNReal.ofReal_one, one_pow, inv_one, mul_one,
        ← unitCube_eq_box] at hMorrey
      have hJ : (∫⁻ w in Set.univ.pi fun _ : Fin q ⊕ κ => Icc (-(1 / 2) : ℝ) (1 / 2),
            chaosMom s (Np n j w) 0) +
          cs * kc * ∫⁻ w in Set.univ.pi fun _ : Fin q ⊕ κ => Icc (-(1 / 2) : ℝ) (1 / 2),
            ∑ i, chaosMom s (Np' n j i w) 0 ≤ (1 + cs * kc) * cubeMomD1 s (Np n j) (Np' n j) := by
        rw [add_mul, one_mul]
        gcongr
        · exact lintegral_mono fun w => le_self_add
        · exact lintegral_mono fun w => le_add_self
      calc P (E j) ≤ P {y | ∃ w ∈ Set.univ.pi fun _ : Fin q ⊕ κ => Icc (-(1 / 2) : ℝ) (1 / 2),
            c / 4 * ‖ctr n j‖ ^ 2 ≤ |(1 / 2) * (quadForm (Bᵀ * Np n j w * B) y - (Np n j w).trace) +
              (fun _ => (0 : ℝ)) w|} := measure_mono fun y hy => by simpa using hy.2
        _ ≤ _ := hMorrey
        _ ≤ 2 ^ (s - 1) * whMomConst s * ((1 + cs * kc) * cubeMomD1 s (Np n j) (Np' n j)) /
              ENNReal.ofReal (c / 4 * ‖ctr n j‖ ^ 2) ^ s := by
            gcongr
        _ = A * cubeMomD1 s (Np n j) (Np' n j) / (a * b) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hA]
            congr 1
            ring
        _ = A / a * (cubeMomD1 s (Np n j) (Np' n j) / b) := ENNReal.mul_div_mul_comm (Or.inl ha0) (Or.inl ha_top)
    · have : E j = ∅ := by
        ext y; simp only [hE, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h'; exact absurd h' hj
      rw [this, measure_empty]; exact zero_le
  calc P {y | ∃ u ∈ U n, T' + 1 / 2 < ‖u‖ ∧ ∃ η ∈ H₁,
        c * ‖u‖ ^ 2 ≤ |(1 / 2) * (quadForm (Bᵀ * C.chaosMat n u η * B) y - (C.chaosMat n u η).trace)|}
      ≤ ∑' j, P (E j) := (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' j, A / a * (if T ≤ ‖ctr n j‖ then
          cubeMomD1 s (Np n j) (Np' n j) / ENNReal.ofReal (‖ctr n j‖ ^ 2) ^ s else 0) := by
        refine CompleteLattice.summable.tsum_le_tsum (fun j => (hEj j).trans ?_) CompleteLattice.summable
        split_ifs <;> simp
    _ = A / a * ∑' j, (if T ≤ ‖ctr n j‖ then
          cubeMomD1 s (Np n j) (Np' n j) / ENNReal.ofReal (‖ctr n j‖ ^ 2) ^ s else 0) := ENNReal.tsum_mul_left
    _ ≤ A / a * (ε / (A / a)) := by gcongr
    _ ≤ ε := ENNReal.mul_div_le

end MLEJets.Bridge

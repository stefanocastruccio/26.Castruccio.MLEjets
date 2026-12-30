import MLEJets.Bridge.P3RegL2NJHgMeas50e

/-!
# Review gap 6 for a general compact convex nuisance set (no interior point needed)

`measurable_DfG_apply` needs `(interior H).Nonempty`, and `P3RegL2NJHgMeas50e` replaces it by measurability of the
density `g` of `ass:H`(i) on `U × H'`, which is not among the paper's assumptions when `H` has empty interior. Here:

* `measurable_DfG_dir`: at `p ∈ U × H`, `ξ ↦ D_pg(ξ)(v_ϑ, w)` is measurable for every `w` in the direction space
  `vectorSpan ℝ H` (one-sided difference quotients inside `U × H`, where `g = f`, which is measurable), for **any**
  convex `H`.
* `P3AssNJHg.projEta`: the density `g̃(ϑ,e) = g(ϑ, π e)`, `π e = η₀ + P(e - η₀)` with `P` the orthogonal projection on
  `vectorSpan ℝ H`, satisfies `P3AssNJHg` on `U × π⁻¹H'` with the same constants (it agrees with `g` on `U × H`,
  since `π = id` there), and `projEta_measD`: all its derivative fields at points of `U × H` are measurable
  (`D_pg̃(ξ)v = D_pg(ξ)(v_ϑ, P v_η)`, `P v_η ∈ vectorSpan ℝ H`).
* `_d` versions of the `L²` leaf results of `P3RegL2NJHgMeas50e`, with measurability of the derivative fields at
  points of `U × H` (`hDm`) in place of measurability of `g` on `U × H'`.

For `H = {η₀}`, `π` is the constant `η₀` and `g̃` is the frozen density of `P3AssNJHg.constEta`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Measurability of a directional derivative from measurable one-sided difference quotients. -/
lemma measurable_fderiv_dir_of_eventually {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → (Fin d → ℝ) → ℝ} {D : (Fin d → ℝ) → X →L[ℝ] ℝ} {S : Set X} {p v : X}
    (hS : ∀ p' ∈ S, Measurable (g p')) (hp : p ∈ S)
    (hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v ∈ S) (hD : ∀ ξ, HasFDerivAt (fun p' => g p' ξ) (D ξ) p) :
    Measurable fun ξ => D ξ v := by
  have ht : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun k => ?_⟩
    show (0 : ℝ) < 1 / ((k : ℝ) + 1)
    positivity
  obtain ⟨N, hN⟩ := (ht.eventually hev).exists_forall_of_atTop
  set t : ℕ → ℝ := fun k => 1 / (((k + N : ℕ) : ℝ) + 1)
  have htpos : ∀ k, 0 < t k := fun k => by positivity
  have ht' : Tendsto t atTop (𝓝[≠] 0) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_mono_right (fun x hx => ne_of_gt hx) ht
    exact h1.comp (tendsto_add_atTop_nat N)
  refine measurable_of_tendsto_metrizable (f := fun k ξ => (t k)⁻¹ * (g (p + t k • v) ξ - g p ξ)) (fun k => ?_)
    (tendsto_pi_nhds.2 fun ξ => ?_)
  · exact measurable_const.mul ((hS _ (hN (k + N) (Nat.le_add_left N k))).sub (hS _ hp))
  · have hd : HasDerivAt (fun τ : ℝ => g (p + τ • v) ξ) (D ξ v) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => p + τ • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
      have h2 := (hD ξ).comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
      exact h2
    have hs := (hasDerivAt_iff_tendsto_slope.1 hd).comp ht'
    refine hs.congr fun k => ?_
    simp [slope_def_field, Function.comp, div_eq_inv_mul]

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d} {U : Set (P3Vec q)} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ} {gd : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **Measurable derivative fields in the directions of `H`**: at `p ∈ U × H` (`H` convex, possibly with empty
interior), `ξ ↦ D_pg(ξ)(v_ϑ, w)` is measurable for every `w ∈ vectorSpan ℝ H`. -/
lemma measurable_DfG_dir (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) (hHv : Convex ℝ H)
    {p : P3Vec q × P3Vec r} (hp : p ∈ U ×ˢ H) (vθ : P3Vec q) {w : P3Vec r} (hw : w ∈ vectorSpan ℝ H) :
    Measurable fun ξ => DfG g p ξ (vθ, w) := by
  obtain ⟨θ, e⟩ := p
  have hgS : ∀ p' ∈ U ×ˢ H, Measurable (g p') := fun p' hp' => by
    obtain ⟨θ', e'⟩ := p'
    rw [hJ.agree_f θ' hp'.1 e' hp'.2]
    exact M.fθ_meas _ (hJ.AB _ hp'.1 e' hp'.2)
  have hD := fun ξ => hasFDerivAt_DfG hJ (p := (θ, e)) ⟨hp.1, hJ.H_sub hp.2⟩ ξ
  -- the directions `(vθ, h - e)`, `h ∈ H`
  have base : ∀ (v' : P3Vec q), ∀ h ∈ H, Measurable fun ξ => DfG g (θ, e) ξ (v', h - e) := by
    intro v' h hh
    refine measurable_fderiv_dir_of_eventually hgS hp ?_ hD
    have hU : ∀ᶠ t in 𝓝 (0 : ℝ), θ + t • v' ∈ U := by
      have hc : Continuous fun t : ℝ => θ + t • v' := continuous_const.add (continuous_id.smul continuous_const)
      exact hc.continuousAt.preimage_mem_nhds (by simpa using hJ.U_open.mem_nhds hp.1)
    have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
    filter_upwards [nhdsWithin_le_nhds hU, hI, self_mem_nhdsWithin] with t h1 h2 h3
    refine ⟨h1, ?_⟩
    have : e + t • (h - e) = (1 - t) • e + t • h := by
      rw [smul_sub, sub_smul, one_smul]; abel
    show e + t • (h - e) ∈ H
    rw [this]
    exact hHv hp.2 hh (by linarith) (le_of_lt h3) (by ring)
  -- the set of good `η`-directions is a submodule
  let S : Submodule ℝ (P3Vec r) :=
    { carrier := {w | Measurable fun ξ => DfG g (θ, e) ξ ((0 : P3Vec q), w)}
      add_mem' := fun {a b} ha hb => by
        have e1 : ((0 : P3Vec q), a + b) = ((0 : P3Vec q), a) + ((0 : P3Vec q), b) := by simp
        show Measurable fun ξ => DfG g (θ, e) ξ ((0 : P3Vec q), a + b)
        simp_rw [e1, map_add]
        exact ha.add hb
      zero_mem' := by
        show Measurable fun ξ => DfG g (θ, e) ξ ((0 : P3Vec q), (0 : P3Vec r))
        simp_rw [Prod.mk_zero_zero, map_zero]
        exact measurable_const
      smul_mem' := fun c a ha => by
        have e1 : ((0 : P3Vec q), c • a) = c • ((0 : P3Vec q), a) := by simp
        show Measurable fun ξ => DfG g (θ, e) ξ ((0 : P3Vec q), c • a)
        simp_rw [e1, map_smul, smul_eq_mul]
        exact measurable_const.mul ha }
  have hspan : vectorSpan ℝ H ≤ S := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hp.2, Submodule.span_le]
    rintro _ ⟨h, hh, rfl⟩
    show Measurable fun ξ => DfG g (θ, e) ξ ((0 : P3Vec q), h -ᵥ e)
    have e1 : ((0 : P3Vec q), h -ᵥ e) = ((0 : P3Vec q), h - e) - ((0 : P3Vec q), e - e) := by
      simp [vsub_eq_sub]
    simp_rw [e1, map_sub]
    exact (base 0 h hh).sub (base 0 e hp.2)
  have hθ : Measurable fun ξ => DfG g (θ, e) ξ (vθ, (0 : P3Vec r)) := by
    have := base vθ e hp.2
    simpa using this
  have e1 : (vθ, w) = (vθ, (0 : P3Vec r)) + ((0 : P3Vec q), w) := by simp
  simp_rw [e1, map_add]
  exact hθ.add (hspan hw)

end P3FoldModelAB

/-- The affine projection `π e = η₀ + P(e - η₀)` on the affine span of `H` (`P` the orthogonal projection on
`vectorSpan ℝ H`). -/
noncomputable def projE (H : Set (P3Vec r)) (η0 : P3Vec r) (e : P3Vec r) : P3Vec r :=
  η0 + (vectorSpan ℝ H).starProjection (e - η0)

lemma projE_of_mem {H : Set (P3Vec r)} {η0 e : P3Vec r} (h0 : η0 ∈ H) (he : e ∈ H) : projE H η0 e = e := by
  unfold projE
  have h := vsub_mem_vectorSpan ℝ he h0
  rw [vsub_eq_sub] at h
  rw [(Submodule.starProjection_eq_self_iff).2 h]
  abel

lemma hasFDerivAt_projE (H : Set (P3Vec r)) (η0 e : P3Vec r) :
    HasFDerivAt (projE H η0) (vectorSpan ℝ H).starProjection e := by
  have h1 : HasFDerivAt (fun e' => (vectorSpan ℝ H).starProjection (e' - η0)) (vectorSpan ℝ H).starProjection e := by
    have := ((vectorSpan ℝ H).starProjection.hasFDerivAt (x := e - η0)).comp e ((hasFDerivAt_id e).sub_const η0)
    rw [ContinuousLinearMap.comp_id] at this
    exact this
  exact h1.const_add η0

lemma contDiff_projE (H : Set (P3Vec r)) (η0 : P3Vec r) {n : WithTop ℕ∞} : ContDiff ℝ n (projE H η0) :=
  contDiff_const.add ((vectorSpan ℝ H).starProjection.contDiff.comp (contDiff_id.sub contDiff_const))

lemma projE_affine (H : Set (P3Vec r)) (η0 x y : P3Vec r) {a b : ℝ} (hab : a + b = 1) :
    projE H η0 (a • x + b • y) = a • projE H η0 x + b • projE H η0 y := by
  unfold projE
  have key : a • x + b • y - η0 = a • (x - η0) + b • (y - η0) := by
    calc a • x + b • y - η0 = a • x + b • y - (a + b) • η0 := by rw [hab, one_smul]
      _ = _ := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [key, map_add, map_smul, map_smul]
  set L := (vectorSpan ℝ H).starProjection
  calc η0 + (a • L (x - η0) + b • L (y - η0)) = (a + b) • η0 + (a • L (x - η0) + b • L (y - η0)) := by
        rw [hab, one_smul]
    _ = _ := by rw [add_smul, smul_add, smul_add]; abel

lemma norm_starProjection_vectorSpan_le (H : Set (P3Vec r)) : ‖(vectorSpan ℝ H).starProjection‖ ≤ 1 :=
  Submodule.starProjection_norm_le _

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d} {U : Set (P3Vec q)} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ} {gd : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **The density projected on the affine span of `H`**: `g̃(ϑ,e) = g(ϑ, π e)` satisfies `P3AssNJHg` on
`U × π⁻¹H'` with the same constants (`η`-derivatives composed with the projection, of norm `≤ 1`). -/
theorem _root_.MLEJets.Bridge.P3AssNJHg.projEta (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) :
    P3AssNJHg M U H (projE H M.η0 ⁻¹' H') γ' CN (fun p => g (p.1, projE H M.η0 p.2))
      (fun p => gd (p.1, projE H M.η0 p.2))
      (fun p ω => (dηfJ (p.1, projE H M.η0 p.2) ω).comp (vectorSpan ℝ H).starProjection)
      (fun p a ω => (dηdJ (p.1, projE H M.η0 p.2) a ω).comp (vectorSpan ℝ H).starProjection) where
  isOpen := hJ.isOpen.preimage (contDiff_projE H M.η0 (n := 0)).continuous
  convex := fun x hx y hy a b ha hb hab => by
    show projE H M.η0 (a • x + b • y) ∈ H'
    rw [projE_affine H M.η0 x y hab]
    exact hJ.convex hx hy ha hb hab
  γ'_gt := hJ.γ'_gt
  CN_nonneg := hJ.CN_nonneg
  U_open := hJ.U_open
  U_convex := hJ.U_convex
  ϑ0_mem := hJ.ϑ0_mem
  H_compact := hJ.H_compact
  H_sub := fun e he => by
    show projE H M.η0 e ∈ H'
    rw [projE_of_mem hJ.η0_memH he]; exact hJ.H_sub he
  η0_memH := hJ.η0_memH
  pos θ hθ e he ω := hJ.pos θ hθ _ he ω
  C2 ω := by
    have hmap : Set.MapsTo (fun p : P3Vec q × P3Vec r => (p.1, projE H M.η0 p.2)) (U ×ˢ (projE H M.η0 ⁻¹' H'))
        (U ×ˢ H') := fun p hp => ⟨hp.1, hp.2⟩
    exact (hJ.C2 ω).comp (contDiff_fst.prodMk ((contDiff_projE H M.η0).comp contDiff_snd)).contDiffOn hmap
  hasDeriv_a θ hθ e he a ω := by
    refine (hJ.hasDeriv_a θ hθ _ he a ω).congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    simp only [Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero]
  hasDeriv_fJ θ hθ e he ω := (hJ.hasDeriv_fJ θ hθ _ he ω).comp e (hasFDerivAt_projE H M.η0 e)
  hasDeriv_dJ θ hθ e he a ω := (hJ.hasDeriv_dJ θ hθ _ he a ω).comp e (hasFDerivAt_projE H M.η0 e)
  bd_fJ θ hθ e he ω := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_starProjection_vectorSpan_le H)).trans ?_
    exact hJ.bd_fJ θ hθ _ he ω
  bd_dJ θ hθ e he a ω := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_starProjection_vectorSpan_le H)).trans ?_
    exact hJ.bd_dJ θ hθ _ he a ω
  AB := hJ.AB
  agree_f θ hθ e he := by
    show g (θ, projE H M.η0 e) = _
    rw [projE_of_mem hJ.η0_memH he]; exact hJ.agree_f θ hθ e he
  agree_d θ hθ e he := by
    show gd (θ, projE H M.η0 e) = _
    rw [projE_of_mem hJ.η0_memH he]; exact hJ.agree_d θ hθ e he

/-- **The derivative fields of the projected density are measurable at every point of `U × H`** (any convex `H`;
no interior point, no measurability of `g` off `U × H`). -/
theorem _root_.MLEJets.Bridge.P3AssNJHg.projEta_measD (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ)
    (hHv : Convex ℝ H) :
    ∀ p ∈ U ×ˢ H, ∀ v, Measurable fun ξ => DfG (fun p => g (p.1, projE H M.η0 p.2)) p ξ v := by
  rintro ⟨θ, e⟩ hp v
  set L := (vectorSpan ℝ H).starProjection
  have hpe : projE H M.η0 e = e := projE_of_mem hJ.η0_memH hp.2
  have key : ∀ ξ, DfG (fun p => g (p.1, projE H M.η0 p.2)) (θ, e) ξ v = DfG g (θ, e) ξ (v.1, L v.2) := by
    intro ξ
    have h2 : HasFDerivAt (fun p : P3Vec q × P3Vec r => projE H M.η0 p.2)
        (L.comp (ContinuousLinearMap.snd ℝ (P3Vec q) (P3Vec r))) (θ, e) :=
      HasFDerivAt.comp (θ, e) (g := projE H M.η0) (f := fun p : P3Vec q × P3Vec r => p.2)
        (hasFDerivAt_projE H M.η0 e) (hasFDerivAt_snd (p := (θ, e)))
    have hin : HasFDerivAt (fun p : P3Vec q × P3Vec r => (p.1, projE H M.η0 p.2))
        ((ContinuousLinearMap.fst ℝ (P3Vec q) (P3Vec r)).prod (L.comp (ContinuousLinearMap.snd ℝ (P3Vec q) (P3Vec r))))
        (θ, e) := hasFDerivAt_fst.prodMk h2
    have hg := hasFDerivAt_DfG hJ (p := (θ, projE H M.η0 e)) ⟨hp.1, by rw [hpe]; exact hJ.H_sub hp.2⟩ ξ
    have hc := hg.comp (θ, e) hin
    show (fderiv ℝ ((fun p' => g p' ξ) ∘ fun p : P3Vec q × P3Vec r => (p.1, projE H M.η0 p.2)) (θ, e)) v = _
    rw [hc.fderiv]
    simp [hpe, DfG]
  simp_rw [key]
  exact measurable_DfG_dir hJ hHv hp v.1 ((vectorSpan ℝ H).starProjection_apply_mem v.2)

/-! ### The `L²` leaf results with measurable derivative fields on `U × H` (`hDm`) -/

section FieldsD

variable (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) (hHv : Convex ℝ H)
  (hDm : ∀ p ∈ U ×ˢ H, ∀ v, Measurable fun ξ => DfG g p ξ v)
include hJ

include hHv hDm in
/-- **Joint `C¹` of `r` on `𝒰ₙ × H₀`** for `l2RepN`, (H)(i) for `g`, region `NRegionH U H`. -/
theorem l2RepN_HC1on_JHg_d (Cs : ℝ) {𝒰 : ℕ → Set (Fin q → ℝ)} {H₀ : Set (P3Vec r)}
    (h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H₀, M.NRegionH U H n u η) :
    (M.l2RepN Cs).HC1on 𝒰 H₀ := by
  have hcS : 0 < M.cS := by unfold cS; have := M.hAB.c_pos; positivity
  have hC0 := M.C_nonneg
  have hK0 : 0 ≤ (q : ℝ) * M.A + CN :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg q) M.hAB.A_nonneg) hJ.CN_nonneg
  have hKt := Kthick_nonneg hJ
  have hbase := M.sup_bounds M.mem0
  filter_upwards [h𝒰] with n hn
  set S := M.chart n ⁻¹' ORegionG U H H'
  have hSo : IsOpen S := (isOpen_ORegionG hJ).preimage (continuous_chart n)
  have hsubH : ∀ w ∈ 𝒰 n ×ˢ H₀, M.chart n w ∈ U ×ˢ H := fun w hw => chart_memG (hn w.1 hw.1 w.2 hw.2)
  have hsub : 𝒰 n ×ˢ H₀ ⊆ S := fun w hw => mem_ORegionG hJ (hsubH w hw)
  set K := ((q : ℝ) * M.A + CN) * ‖M.chartL n‖
  have hK : 0 ≤ K := mul_nonneg hK0 (norm_nonneg _)
  set B := (exp CN + M.Kthick CN * ‖M.chartL n‖) * M.C
  have hGb : ∀ t ∈ S, ∀ ξ, ‖g (M.chart n t) ξ‖ ≤ B * (1 + ‖ξ‖) ^ (-M.s) := fun t ht ξ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (g_nonneg hJ (ORegionG_sub hJ ht) ξ)]
    have h1 := g_le_thick hJ (θ := (M.chart n t).1) (t := (M.chart n t).2) ht ξ
    have : 0 ≤ M.C * (1 + ‖ξ‖) ^ (-M.s) := by positivity
    have := mul_nonneg (mul_nonneg hKt (norm_nonneg (M.chartL n))) this
    calc g (M.chart n t) ξ ≤ exp CN * (M.C * (1 + ‖ξ‖) ^ (-M.s)) := h1
      _ ≤ _ := by nlinarith
  have hG'b : ∀ t ∈ S, ∀ ξ, ‖(DfG g (M.chart n t) ξ).comp (M.chartL n)‖ ≤ B * (1 + ‖ξ‖) ^ (-M.s) :=
    fun t ht ξ => by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 := mul_le_mul_of_nonneg_right (norm_DfG_le_thick hJ ht ξ) (norm_nonneg (M.chartL n))
      have : 0 ≤ M.C * (1 + ‖ξ‖) ^ (-M.s) := by positivity
      have := mul_nonneg (exp_pos CN).le this
      calc ‖DfG g (M.chart n t) ξ‖ * ‖M.chartL n‖
          ≤ M.Kthick CN * (M.C * (1 + ‖ξ‖) ^ (-M.s)) * ‖M.chartL n‖ := h1
        _ ≤ _ := by nlinarith
  refine ⟨M.DjNG g n, K * (foldOneConst M.C M.s d / M.cS), fun x w hw => ?_, fun x => ?_, fun w hw => ?_,
    fun x w hw => ?_⟩
  · set ω := WithLp.ofLp x.1
    have hd := hasFDerivAt_foldSumV_param hSo (G := fun t => g (M.chart n t))
      (G' := fun t ξ => (DfG g (M.chart n t) ξ).comp (M.chartL n)) M.hAB.s_gt (M.hh n)
      (fun t ht ξ => (hasFDerivAt_DfG hJ (ORegionG_sub hJ ht) ξ).comp t (hasFDerivAt_chart n t)) hGb hG'b
      (hsub hw) ω
    have core := (hd.mul_const (M.Zc n ω)⁻¹).sub_const 1
    have eD : M.DjNG g n w x = (M.Zc n ω)⁻¹ •
        foldSumV (M.h n) (fun ξ => (DfG g (M.chart n w) ξ).comp (M.chartL n)) ω := rfl
    rw [eD]
    refine core.hasFDerivWithinAt.congr (fun v hv => ?_) ?_
    · exact l2RepN_r_chartG hJ Cs (hn v.1 hv.1 v.2 hv.2) x
    · exact l2RepN_r_chartG hJ Cs (hn w.1 hw.1 w.2 hw.2) x
  · have eD : (fun w => M.DjNG g n w x) = fun w => (M.Zc n (WithLp.ofLp x.1))⁻¹ •
        foldSumV (M.h n) (fun ξ => (DfG g (M.chart n w) ξ).comp (M.chartL n)) (WithLp.ofLp x.1) := rfl
    rw [eD]
    have hc := continuousOn_foldSumV_param (S := S) (h := M.h n) M.hAB.s_gt (M.hh n)
      (G := fun t ξ => (DfG g (M.chart n t) ξ).comp (M.chartL n)) (fun ξ => ?_) hG'b (WithLp.ofLp x.1)
    · exact (ContinuousOn.const_smul hc ((M.Zc n (WithLp.ofLp x.1))⁻¹)).mono hsub
    have h1 : ContinuousOn (fun t => DfG g (M.chart n t) ξ) S :=
      (continuousOn_DfG hJ ξ).comp (continuous_chart n).continuousOn (fun t ht => ORegionG_sub hJ ht)
    exact ((ContinuousLinearMap.compL ℝ ((Fin q → ℝ) × P3Vec r) (P3Vec q × P3Vec r) ℝ).flip
      (M.chartL n)).continuous.comp_continuousOn h1
  · have hp := hsub hw
    refine aestronglyMeasurable_clm_of_apply fun v => ?_
    have e : (fun x : E × Fin 2 => M.DjNG g n w x v) = fun x => (M.Zc n (WithLp.ofLp x.1))⁻¹ *
        foldSum (M.h n) (fun ξ => DfG g (M.chart n w) ξ (M.chartL n v)) (WithLp.ofLp x.1) := by
      funext x
      rw [DjNG, smul_apply, foldSumV_apply (M.hh n) M.hAB.s_gt (hG'b w hp), smul_eq_mul]
      rfl
    rw [e]
    exact ((measurable_Zc n).inv.mul ((measurable_foldSum (hDm _ (hsubH w hw) _)
      _).comp ((WithLp.measurable_ofLp _ _).comp measurable_fst))).aestronglyMeasurable
  · have hpH := hsubH w hw
    have hpΘ : M.chart n w ∈ M.Θ' := hJ.AB _ hpH.1 _ hpH.2
    set ω := WithLp.ofLp x.1
    have hZ := Zc_pos (M := M) n ω
    have hpe := M.sup_bounds hpΘ
    have hgw : g (M.chart n w) = M.fθ (M.chart n w) := hJ.agree_f _ hpH.1 _ hpH.2
    have hG'k : ∀ ξ, ‖(DfG g (M.chart n w) ξ).comp (M.chartL n)‖ ≤ K * M.fθ (M.chart n w) ξ := fun ξ =>
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        have := mul_le_mul_of_nonneg_right (norm_DfG_le hJ hpH ξ) (norm_nonneg (M.chartL n))
        rw [hgw] at this
        calc _ ≤ _ := this
          _ = K * M.fθ (M.chart n w) ξ := by ring)
    have hv := norm_foldSumV_le (M.hh n) M.hAB.s_gt hG'k (fun ξ => by
      have := mul_le_mul_of_nonneg_left (hpe.2 ξ) hK
      calc _ ≤ _ := this
        _ = K * M.C * (1 + ‖ξ‖) ^ (-M.s) := by ring) ω
    rw [foldSum_const_mul] at hv
    have hr := (fold_ratio_bounds hcS hpe.1 hpe.2 hbase.1 hbase.2 M.hAB.s_gt (M.hh n) (M.hh1 n) ω).2.2
    rw [DjNG, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hZ]
    calc (M.Zc n ω)⁻¹ * ‖foldSumV (M.h n) (fun ξ => (DfG g (M.chart n w) ξ).comp (M.chartL n)) ω‖
        ≤ (M.Zc n ω)⁻¹ * (K * foldSum (M.h n) (M.fθ (M.chart n w)) ω) :=
          mul_le_mul_of_nonneg_left hv (inv_nonneg.2 hZ.le)
      _ = K * (foldSum (M.h n) (M.fθ (M.chart n w)) ω / M.Zc n ω) := by rw [div_eq_mul_inv]; ring
      _ ≤ K * (foldOneConst M.C M.s d / M.cS) := mul_le_mul_of_nonneg_left hr hK

include hHv hDm in
/-- **Measurable derivative fields** (`RegDer`) for `l2RepN` with `Lη = LηNG`, (H)(i) for `g`. -/
theorem l2RepN_RegDer_JHg_d (Cs : ℝ) {𝒰 : ℕ → Set (Fin q → ℝ)} {H₀ : Set (P3Vec r)}
    (h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H₀, M.NRegionH U H n u η) :
    (M.l2RepN Cs).RegDer 𝒰 H₀ (M.LηNG g) := by
  have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 := (WithLp.measurable_ofLp _ _).comp measurable_fst
  filter_upwards [h𝒰] with n hn u hu η hη
  have hpH := chart_memG (hn u hu η hη)
  have hp := mem_ORegionG hJ hpH
  refine ⟨aestronglyMeasurable_clm_of_apply fun v => ?_, aestronglyMeasurable_clm_of_apply fun v => ?_⟩
  · have e : (fun x => (M.l2RepN Cs).Dr n u η x v) = fun x : E × Fin 2 => ∑ a,
        M.Δ n a * foldSum (M.h n) (M.dθ (M.ptS n (WithLp.toLp 2 u) η) a) (WithLp.ofLp x.1) /
          M.Zc n (WithLp.ofLp x.1) * v a := by
      funext x; show M.DrC n u η x v = _; simp [DrC]
    rw [e]
    exact (Finset.measurable_fun_sum _ fun a _ => (((measurable_const.mul
      ((measurable_foldSum (M.dθ_meas _ (M.ptS_mem n _ η) a) _).comp hof)).div (measurable_Zc n)).mul_const
      _)).aestronglyMeasurable
  · have e : (fun x => M.LηNG g n u η x v) = fun x : E × Fin 2 => (M.Zc n (WithLp.ofLp x.1))⁻¹ *
        foldSum (M.h n) (fun ξ => DfG g (M.chart n (u, η)) ξ (0, v)) (WithLp.ofLp x.1) := by
      funext x
      rw [LηNG, smul_apply, foldSumV_apply (M.hh n) M.hAB.s_gt (norm_DfG_inr_le_thick hJ hp), smul_eq_mul]
      rfl
    rw [e]
    exact ((measurable_Zc n).inv.mul ((measurable_foldSum (hDm _ hpH _) _).comp
      hof)).aestronglyMeasurable

include hHv hDm

/-- **`P3RegMatchesL2` for `l2RepN` with the nuisance atoms `nuisAtomsH U H`, (H)(i) for `g`.** -/
theorem l2RepN_regMatchesL2Hg_d (hB : M.AssBC2) {Cs : ℝ} (hCs : max M.CbAB 1 ≤ Cs) (hCsN : M.KN CN ≤ Cs)
    (A : P3Atoms q r M.N) :
    P3RegMatchesL2 (M.toFoldCov.toCovData.toModel
        (M.nuisAtomsH U H (A.withL2Local (M.l2RepN Cs) d M.toFoldCov.toCovData.SigU))) (M.l2RepN Cs) where
  reg := fun calU H₀ h5 _ hN => by
    obtain ⟨C₀, hC₀⟩ := h5
    obtain ⟨n₀, hn₀⟩ := hC₀.exists
    have h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ calU n}, ∀ η ∈ H₀,
        M.NRegionH U H n u η := hN.mono fun n hn u hu η hη => (hn _ hu η hη).1
    exact ⟨wN γ', C₀, d, M.LηNG g, ⟨hn₀.1, hC₀.mono fun n hn => hn.2⟩, l2RepN_hW hJ.γ'_gt Cs,
      l2RepN_regEnv Cs γ', l2RepN_bddOn Cs _ H₀, l2RepN_HN1on_JHg hJ Cs h𝒰, l2RepN_HE_JH hB hCs h𝒰,
      l2RepN_HC1on_JHg_d hJ hHv hDm Cs h𝒰, l2RepN_HNmixOn_JHg hJ hCsN h𝒰, l2RepN_RegDer_JHg_d hJ hHv hDm Cs h𝒰⟩

/-- **(d3), (d1) Step 1 and Step 2 of (d) for `l2RepN`, (H)(i) for `g`**, given `P3AllMatchesL2`. -/
theorem l2RepN_lk_d_JHg_d (hB : M.AssBC2) {Cs : ℝ} (hCs : max M.CbAB 1 ≤ Cs) (hCsN : M.KN CN ≤ Cs)
    (hL : (M.l2RepN Cs).LocalM) (A : P3Atoms q r M.N) (nobs : ℕ → ℝ)
    (hA : P3AllMatchesL2 (M.toFoldCov.toCovData.toModel
        (M.nuisAtomsH U H (A.withL2Local (M.l2RepN Cs) d M.toFoldCov.toCovData.SigU)))
      M.toFoldCov.toCovData.toCovData (M.l2RepN Cs)) :
    let P := M.toFoldCov.toCovData.toModel
      (M.nuisAtomsH U H (A.withL2Local (M.l2RepN Cs) d M.toFoldCov.toCovData.SigU))
    P3LkSupMatWithin P nobs M.toFoldCov.toCovData.toCovData ∧ P3LkKLMat P nobs M.toFoldCov.toCovData.toCovData ∧
      P3LkTailHS P nobs M.toFoldCov.toCovData.toCovData :=
  p3Lk_d_of_l2 (l2RepN_repMatchesL2H hL A U H nobs) hA (l2RepN_regMatchesL2Hg_d hJ hHv hDm hB hCs hCsN A)

/-- The atoms of the `L²` route with the nuisance region `NRegionH U H`: `l2AtomsH U H`. -/
theorem l2RepN_allMatchesL2Hg_d (Cs : ℝ) (A : P3Atoms q r M.N) :
    P3AllMatchesL2 (M.toFoldCov.toCovData.toModel (M.l2AtomsH U H Cs A))
      M.toFoldCov.toCovData.toCovData (M.l2RepN Cs) :=
  P3AllMatchesL2.of_l2Spec (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun n u => M.toFoldCov.toCovData.kl_law n u)
    (l2RepN_nuis_JHg hJ Cs _ M.toFoldCov.toCovData.SigU)

/-- **(d) for `l2RepN`, (H)(i) for `g`** (as `l2RepN_lk_d_JH_full`). -/
theorem l2RepN_lk_d_JHg_full_d (hB : M.AssBC2) {Cs : ℝ}
    (hCs : max M.CbAB 1 ≤ Cs) (hCsN : M.KN CN ≤ Cs) (hL : (M.l2RepN Cs).LocalM) (A : P3Atoms q r M.N)
    (nobs : ℕ → ℝ) :
    let P := M.toFoldCov.toCovData.toModel (M.l2AtomsH U H Cs A)
    P3LkSupMatWithin P nobs M.toFoldCov.toCovData.toCovData ∧ P3LkKLMat P nobs M.toFoldCov.toCovData.toCovData ∧
      P3LkTailHS P nobs M.toFoldCov.toCovData.toCovData :=
  l2RepN_lk_d_JHg_d hJ hHv hDm hB hCs hCsN hL (A.withL2Spec (M.l2RepN Cs)) nobs
    (l2RepN_allMatchesL2Hg_d hJ hHv hDm Cs A)


end FieldsD

end P3FoldModelAB

end MLEJets.Bridge

import MLEJets.Bridge.PcSymbNuis_56a
import MLEJets.Bridge.P3CentNuisModel

/-!
# `lem:pc-symb` (`supp/part3.tex`), all clauses

* **(a)** `pc_symb_a_56a`: known smoothness, Assumptions A–B, uniformly in `θ, θ' ∈ Θ'`, `h ≤ 1`, `ω ∈ ℝ^d`.
* **(b)** `pc_symb_b_56a`: unknown smoothness, Assumptions E–F, uniformly on the sets `N_h` of `lem:foldS`, `h` small; the
  gradient bounds at the points where F(iii) holds with a given constant.
* **(c)** `pc_symb_c_known_56a`, `pc_symb_c_unknown_56a`: nuisance, Assumption H(i), uniformly in `η ∈ conv(H)`.

`f_{ϑ,η} = exp(L η ϑ ·)` (`f > 0`). `(∂_a∂_ηf)_h` folds the `η`-derivative of `∂_af` (equal to `∂_a∂_ηf`, `f` being
`C²`). `FoldLe_56a h g ω B`: the series `g_h(ω)` converges absolutely and `‖g_h(ω)‖ ≤ B`.

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

variable {p q r d : ℕ}

/-- **The bounds of `lem:pc-symb`(c)** at `(x, e)`: `F e y η = f_{y,e}(η)`, directions `v_a`, `M a = M^h_a(ω)`,
`m' = m_{γ'}(ω)`, `f₀h = f_{0,h}(ω)`; `H2` is the condition `|∂²_ηlog f| ≤ Cw_{γ'}` of the last bound. -/
def NuisSymb_56a {V W ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup W] [Module ℝ W]
    (F : V → W → (Fin d → ℝ) → ℝ) (v : ι → W) (M : ι → ℝ) (m' f₀h C' h : ℝ) (ω : Fin d → ℝ) (x : W) (η₀ e : V)
    (H2 : Prop) : Prop :=
  -- `f_{ϑ,η,h}/f_{ϑ,η₀,h} ∈ [c,C]`
  (0 < foldSum h (F η₀ x) ω ∧ C'⁻¹ ≤ foldSum h (F e x) ω / foldSum h (F η₀ x) ω ∧
    foldSum h (F e x) ω / foldSum h (F η₀ x) ω ≤ C') ∧
  -- `|f_{ϑ,η,h} − f_{ϑ,η₀,h}| ≤ Cm_{γ'}f_{0,h}`
  |foldSum h (F e x) ω - foldSum h (F η₀ x) ω| ≤ C' * m' * f₀h ∧
  -- `|(∂_ηf)_h| ≤ Cm_{γ'}f_{0,h}`
  FoldLe_56a h (fun η => fderiv ℝ (fun e => F e x η) e) ω (C' * m' * f₀h) ∧
  -- `|(∂_a∂_ηf)_h| ≤ CM^h_am_{γ'}f_{0,h}`
  (∀ a, FoldLe_56a h (fun η => fderiv ℝ (fun e => dirD_56a (fun y => F e y η) x (v a)) e) ω (C' * (M a * m') * f₀h)) ∧
  -- `|(∂_af_{ϑ,η})_h − (∂_af_{ϑ,η₀})_h| ≤ CM^h_am_{γ'}f_{0,h}`
  (∀ a, |foldSum h (fun η => dirD_56a (fun y => F e y η) x (v a)) ω -
    foldSum h (fun η => dirD_56a (fun y => F η₀ y η) x (v a)) ω| ≤ C' * (M a * m') * f₀h) ∧
  -- `|(∂²_ηf)_h| ≤ Cm_{γ'}f_{0,h}`
  (H2 → FoldLe_56a h (fun η => fderiv ℝ (fderiv ℝ (fun e => F e x η)) e) ω (C' * m' * f₀h))

/-- The convex hull of the compact `H ⊆ H'` stays in the convex `H'` and at bounded distance of `η₀`. -/
lemma hull_56a {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {H H' : Set V} (hc : IsCompact H) (hco : Convex ℝ H')
    (hs : H ⊆ H') (η₀ : V) : convexHull ℝ H ⊆ H' ∧ ∃ D₀, 0 ≤ D₀ ∧ ∀ e ∈ convexHull ℝ H, ‖e - η₀‖ ≤ D₀ := by
  refine ⟨convexHull_min hs hco, ?_⟩
  obtain ⟨D, hD⟩ := hc.isBounded.subset_closedBall η₀
  refine ⟨max D 0, le_max_right _ _, fun e he => ?_⟩
  have := convexHull_min hD (convex_closedBall η₀ D) he
  rw [mem_closedBall_iff_norm] at this
  exact this.trans (le_max_left _ _)

/-- For `φ` jointly `C²`, `e ↦ ∂_vφ(·,e)(x)` is differentiable. -/
lemma mixed_diff_56a {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {φ : W × V → ℝ} {S : Set W} {H' : Set V} (hS : IsOpen S) (hH : IsOpen H') (hφ : ContDiffOn ℝ 2 φ (S ×ˢ H')) {x : W}
    (hx : x ∈ S) (v : W) {e : V} (he : e ∈ H') : DifferentiableAt ℝ (fun e' => dirD_56a (fun y => φ (y, e')) x v) e := by
  have ho : IsOpen (S ×ˢ H') := hS.prod hH
  have hd : ∀ e' ∈ H', DifferentiableAt ℝ φ (x, e') := fun e' he' =>
    (hφ.contDiffAt (ho.mem_nhds ⟨hx, he'⟩)).differentiableAt (by norm_num)
  have hev : (fun e' => dirD_56a (fun y => φ (y, e')) x v) =ᶠ[𝓝 e] fun e' => fderiv ℝ φ (x, e') (v, 0) := by
    refine eventually_of_mem (hH.mem_nhds he) fun e' he' => ?_
    have h1 : HasFDerivAt (fun y : W => (y, e')) (ContinuousLinearMap.inl ℝ W V) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const e' x)
    have h2 := (hd e' he').hasFDerivAt.comp x h1
    show dirD_56a (fun y => φ (y, e')) x v = _
    rw [dirD_eq_56a (f := fun y => φ (y, e')) h2.differentiableAt]
    have h3 : fderiv ℝ (fun y => φ (y, e')) x = _ := h2.fderiv
    rw [h3]
    simp
  have hc : DifferentiableAt ℝ (fderiv ℝ φ) (x, e) :=
    ((hφ.contDiffAt (ho.mem_nhds ⟨hx, he⟩)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h4 : DifferentiableAt ℝ (fun e' => fderiv ℝ φ (x, e')) e :=
    hc.comp e ((differentiableAt_const x).prodMk differentiableAt_id)
  exact (h4.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq hev

/-! ### Known smoothness -/

/-- **Assumption H(i), smoothness known**, for `log f_{θ,η}(ω) = L η θ ω` on `Θ' × H'` (`H` compact, `H'` open convex). -/
structure AssHi_56a (L : P3Vec r → P3Vec q → (Fin d → ℝ) → ℝ) (Θ' : Set (P3Vec q)) (H H' : Set (P3Vec r)) (η₀ : P3Vec r)
    (γ : Fin q → ℝ) (γ' CN : ℝ) : Prop where
  Θ_open : IsOpen Θ'
  isOpen : IsOpen H'
  convex : Convex ℝ H'
  H_compact : IsCompact H
  H_sub : H ⊆ H'
  η0_mem : η₀ ∈ H
  γ'_gt : (d : ℝ) / 2 < γ'
  CN_nonneg : 0 ≤ CN
  C2 : ∀ ω, ContDiffOn ℝ 2 (fun z : P3Vec q × P3Vec r => L z.2 z.1 ω) (Θ' ×ˢ H')
  bd : ∀ θ ∈ Θ', ∀ e ∈ H', ∀ ω, ‖fderiv ℝ (fun e => L e θ ω) e‖ ≤ CN * Partials19b.wEnv γ' ω
  bd_a : ∀ θ ∈ Θ', ∀ e ∈ H', ∀ ω a, ‖fderiv ℝ (fun e => dirD_56a (fun θ => L e θ ω) θ (EuclideanSpace.single a 1)) e‖ ≤
    CN * (Partials19b.wEnv γ' ω * Partials19b.wEnv (γ a) ω)

set_option maxHeartbeats 1600000 in
/-- **`lem:pc-symb`(c), smoothness known**: `θ, θ₀ ∈ Θ'`, `η ∈ conv(H)`, `0 < h ≤ 1`, `ω ∈ ℝ^d`. -/
theorem pc_symb_c_known_56a {L : P3Vec r → P3Vec q → (Fin d → ℝ) → ℝ} {Θ' : Set (P3Vec q)} {H H' : Set (P3Vec r)}
    {η₀ : P3Vec r} {γ : Fin q → ℝ} {γ' CN c C β : ℝ}
    (hAB : AssAB_56a Θ' (fun θ ω => Real.exp (L η₀ θ ω)) γ c C β) (hH : AssHi_56a L Θ' H H' η₀ γ γ' CN) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ θ₀ ∈ Θ', ∀ θ ∈ Θ', ∀ e ∈ convexHull ℝ H, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ ω : Fin d → ℝ,
      NuisSymb_56a (fun e θ η => Real.exp (L e θ η)) (fun a : Fin q => (EuclideanSpace.single a 1 : P3Vec q))
        (fun a => mEnv h (γ a) ω) (mEnv h γ' ω) (foldSum h (fun η => Real.exp (L η₀ θ₀ η)) ω) C' h ω θ η₀ e
        (∀ θ ∈ Θ', ∀ e ∈ H', ∀ ω, ‖fderiv ℝ (fderiv ℝ (fun e => L e θ ω)) e‖ ≤ CN * Partials19b.wEnv γ' ω) := by
  rcases Θ'.eq_empty_or_nonempty with rfl | ⟨θ₁, hθ₁⟩
  · exact ⟨1, one_pos, fun θ hθ => absurd hθ (notMem_empty _)⟩
  have hC := hAB.C_pos hθ₁
  have hc := hAB.c_pos
  have hγ' : 0 ≤ γ' := le_trans (by positivity) hH.γ'_gt.le
  obtain ⟨hsub, D₀, hD₀, hD⟩ := hull_56a hH.H_compact hH.convex hH.H_sub η₀
  obtain ⟨C', e₀, hC', he₀, hcore⟩ := nuis_fold_56a (d := d) (V := P3Vec r) (C₀ := Real.log (C / c)) (K := 0)
    (by positivity : 0 < c * (√d + 1) ^ (-(2 * β))) hC.le hAB.decay le_rfl hH.CN_nonneg hD₀ hC.le hγ'
  have hη₀ := hH.H_sub hH.η0_mem
  have hle := fun η => wEnvE_le_wEnv (d := d) hγ' η
  refine ⟨C', hC', fun θ₀ hθ₀ θ hθ e he h hh hh1 ω => ?_⟩
  have heH := hsub he
  have hd1 : ∀ ω, ∀ e' ∈ H', ContDiffAt ℝ 2 (fun e => L e θ ω) e' := fun ω e' he' =>
    ((hH.C2 ω).contDiffAt ((hH.Θ_open.prod hH.isOpen).mem_nhds ⟨hθ, he'⟩)).comp e' (contDiffAt_const.prodMk contDiffAt_id)
  have hd2 : ∀ ω, ∀ e' ∈ H', DifferentiableAt ℝ (fun θ => L e' θ ω) θ := fun ω e' he' =>
    (((hH.C2 ω).contDiffAt ((hH.Θ_open.prod hH.isOpen).mem_nhds ⟨hθ, he'⟩)).comp θ
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  obtain ⟨c1, c2, c3, c4, c5⟩ := hcore _ (fun e ω => L e θ ω) H' η₀ e h 0 (hAB.near hθ hθ₀ hh hh1) he₀.le hH.isOpen hH.convex
    hη₀ heH (hD e he) (fun ω e' he' => (hd1 ω e' he').differentiableAt (by norm_num))
    (fun ω e' he' => (hH.bd θ hθ e' he' ω).trans (mul_le_mul_of_nonneg_left (hle ω) hH.CN_nonneg)) ω
  have eD : ∀ a, ∀ e' ∈ H', ∀ η, dirD_56a (fun θ => Real.exp (L e' θ η)) θ (EuclideanSpace.single a 1) =
      Real.exp (L e' θ η) * dirD_56a (fun θ => L e' θ η) θ (EuclideanSpace.single a 1) := fun a e' he' η =>
    dirD_exp_56a (hd2 η e' he') _
  have hdir := fun a => c4 (fun e ω => dirD_56a (fun θ => L e θ ω) θ (EuclideanSpace.single a 1)) 0 (γ a) (by norm_num)
    (hAB.order a).1 (fun ω e' he' => mixed_diff_56a hH.Θ_open hH.isOpen (hH.C2 ω) hθ _ he')
    (fun ω e' he' => (hH.bd_a θ hθ e' he' ω a).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hle ω) (wEnvE_le_wEnv (hAB.order a).1 ω) (Partials19b.wEnv_nonneg _ _) (GaussianLean.wEnv_nonneg _ _))
      hH.CN_nonneg))
    (fun ω => by
      have h1 := hAB.b1 θ hθ ω a
      rw [dirD_exp_56a (hd2 ω η₀ hη₀), abs_mul, abs_of_pos (Real.exp_pos _), mul_comm] at h1
      rw [pow_zero, mul_one]
      exact (le_of_mul_le_mul_right h1 (Real.exp_pos _)).trans
        (mul_le_mul_of_nonneg_left (wEnvE_le_wEnv (hAB.order a).1 ω) hC.le))
  refine ⟨c1, c2, c3, fun a => ?_, fun a => ?_, fun h2 => ?_⟩
  · have h1 := (hdir a).1
    simp only [pow_zero, mul_one] at h1
    have e1 : (fun η => fderiv ℝ (fun e => dirD_56a (fun θ => Real.exp (L e θ η)) θ (EuclideanSpace.single a 1)) e) =
        fun η => fderiv ℝ (fun e => Real.exp (L e θ η) * dirD_56a (fun θ => L e θ η) θ (EuclideanSpace.single a 1)) e := by
      funext η
      exact Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hH.isOpen.mem_nhds heH) fun e' he' => eD a e' he' η)
    rw [e1]
    exact h1
  · have h1 := (hdir a).2
    simp only [pow_zero, mul_one] at h1
    simp only [eD a e heH, eD a η₀ hη₀]
    exact h1
  · exact c5 (fun ω e' he' => (hd1 ω e' he').contDiffWithinAt) (fun ω e' he' => (h2 θ hθ e' he' ω).trans
      (mul_le_mul_of_nonneg_left (hle ω) hH.CN_nonneg))

/-! ### Unknown smoothness -/

set_option maxHeartbeats 1600000 in
/-- **`lem:pc-symb`(c), smoothness unknown** (derivatives in centred coordinates): Assumption H (`AssHS`) and the
log-scale form of the model on `H'`; raw points `x ∈ N_h`, `η ∈ conv(H)`, `h` small, `ω ∈ ℝ^d`; `f_{0,h} = f_{ϑ₀,η₀,h}`. -/
theorem pc_symb_c_unknown_56a {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η₀ : P3Vec r} {γ' CN : ℝ} {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hH : AssHS L x₀ U γ H H' η₀ γ' CN dηL dηpd)
    (hU : IsOpen U) (hLS : ∀ e ∈ H', ∀ x ω, L e x ω = x.1 + L e (0, x.2) ω)
    {Nh : ℝ → Set (Jet p)} {εh : ℝ → ℝ} {C : ℝ} (hN : NhS_56a (L η₀) x₀ U Nh εh C) :
    ∃ C' h₀ : ℝ, 0 < C' ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ x ∈ Nh h, ∀ e ∈ convexHull ℝ H, ∀ ω : Fin d → ℝ,
      NuisSymb_56a (fun e x η => Real.exp (L e x η)) (fun a : Fin (p + 2) => (centLin h (EuclideanSpace.single a 1) : Jet p))
        (fun a => centEnv γ h a ω) (mEnv h γ' ω) (foldSum h (fun η => Real.exp (L η₀ x₀ η)) ω) C' h ω x η₀ e
        (∀ x ∈ U, ∀ e ∈ H', ∀ ω, ‖fderiv ℝ (fderiv ℝ (fun e => L e x ω)) e‖ ≤ CN * Partials19b.wEnv γ' ω) := by
  have hE := hH.E η₀ hH.η0_mem
  have hF := hH.F η₀ hH.η0_mem
  have hη₀ := hH.H_sub hH.η0_mem
  obtain ⟨c₁, C₁, hc₁, hC₁, hb⟩ := assE_sup hE
  have hs : (d : ℝ) < 2 * x₀.2.2 := by linarith [hE.decay]
  have hγ' : 0 ≤ γ' := le_trans (by positivity) hH.γ'_gt.le
  obtain ⟨hsub, D₀, hD₀, hD⟩ := hull_56a hH.H_compact hH.convex hH.H_sub η₀
  obtain ⟨A, hA, hp1⟩ := abs_pd_centLin_le hF hU (hLS η₀ hη₀)
  obtain ⟨C', e₀, hC', he₀, hcore⟩ := nuis_fold_56a (d := d) (V := P3Vec r) (C₀ := C) (K := C * C)
    hc₁ hC₁.le hs (mul_nonneg hN.C_nonneg hN.C_nonneg) hH.CN_nonneg hD₀ hA hγ'
  obtain ⟨h₀, hh₀, hh₀1, hsmall⟩ := hN.small he₀
  have hle := fun η => wEnvE_le_wEnv (d := d) hγ' η
  have hγ := fun j => (hF.order j).1
  refine ⟨C', h₀, hC', hh₀, hh₀1, fun h hh hlt x hx e he ω => ?_⟩
  have hh1 := hlt.trans hh₀1
  have hxU := hN.sub h hh hh1 hx
  have heH := hsub he
  have hd1 : ∀ ω, ∀ e' ∈ H', ContDiffAt ℝ 2 (fun e => L e x ω) e' := fun ω e' he' =>
    ((hH.C2 ω).contDiffAt ((hU.prod hH.isOpen).mem_nhds ⟨hxU, he'⟩)).comp e' (contDiffAt_const.prodMk contDiffAt_id)
  have hd2 : ∀ ω, ∀ e' ∈ H', DifferentiableAt ℝ (fun y => L e' y ω) x := fun ω e' he' =>
    (((hH.C2 ω).contDiffAt ((hU.prod hH.isOpen).mem_nhds ⟨hxU, he'⟩)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have hCN := hH.CN_nonneg
  obtain ⟨c1, c2, c3, c4, c5⟩ := hcore _ (fun e ω => L e x ω) H' η₀ e h _ (hN.near hb hh hh1 hx) (hsmall h hh hlt)
    hH.isOpen hH.convex hη₀ heH (hD e he) (fun ω e' he' => (hd1 ω e' he').differentiableAt (by norm_num))
    (fun ω e' he' => by
      rw [(hH.hasDeriv_L x hxU e' he' ω).fderiv]
      exact (hH.bd_L x hxU e' he' ω).trans (mul_le_mul_of_nonneg_left (hle ω) hCN)) ω
  -- the centred score as a function of the nuisance
  have hscore : ∀ (a : Fin (p + 2)) ω, ∀ e' ∈ H', ∃ T : P3Vec r →L[ℝ] ℝ,
      HasFDerivAt (fun e => pd (L e) x (centLin h (EuclideanSpace.single a 1)) ω) T e' ∧
      ‖T‖ ≤ CN * (GaussianLean.wEnv γ' ω * GaussianLean.wEnv (cgam γ a) ω) := by
    intro a ω e' he'
    have hnhds := hH.isOpen.mem_nhds he'
    have hw0 := GaussianLean.wEnv_nonneg γ' ω
    induction a using Fin.cases with
    | zero =>
      refine ⟨0, (hasFDerivAt_const (1 : ℝ) e').congr_of_eventuallyEq (eventually_of_mem hnhds fun e'' he'' =>
        pd_centLin_tau (hd2 ω e'' he'') (hLS e'' he'') h), ?_⟩
      rw [norm_zero]; exact mul_nonneg hCN (mul_nonneg hw0 (GaussianLean.wEnv_nonneg _ _))
    | succ b =>
      induction b using Fin.lastCases with
      | last =>
        refine ⟨dηpd e' x eBe ω, ((hH.hasDeriv_pd x hxU e' he' eBe ω).add_const (2 * Real.log (1 / h))).congr_of_eventuallyEq
          (eventually_of_mem hnhds fun e'' he'' => pd_centLin_beta (hd2 ω e'' he'') (hLS e'' he'') h), ?_⟩
        rw [cgam_beta, wEnv_zero_56a, mul_one]
        exact (hH.bd_be x hxU e' he' ω).trans (mul_le_mul_of_nonneg_left (hle ω) hCN)
      | cast j =>
        refine ⟨dηpd e' x (eTh j) ω, (hH.hasDeriv_pd x hxU e' he' (eTh j) ω).congr_of_eventuallyEq
          (eventually_of_mem hnhds fun e'' he'' => pd_centLin_theta (hd2 ω e'' he'') (hLS e'' he'') h j), ?_⟩
        rw [cgam_theta]
        exact (hH.bd_th x hxU e' he' j ω).trans (mul_le_mul_of_nonneg_left (mul_le_mul (hle ω) (wEnvE_le_wEnv (hγ j) ω)
          (Partials19b.wEnv_nonneg _ _) hw0) hCN)
  have eD : ∀ a, ∀ e' ∈ H', ∀ η, dirD_56a (fun y => Real.exp (L e' y η)) x (centLin h (EuclideanSpace.single a 1)) =
      Real.exp (L e' x η) * pd (L e') x (centLin h (EuclideanSpace.single a 1)) η := fun a e' he' η =>
    dirD_exp_56a (hd2 η e' he') _
  have hdir := fun a => c4 (fun e ω => pd (L e) x (centLin h (EuclideanSpace.single a 1)) ω) (ck a) (cgam γ a) (ck_le_one a)
    (cgam_nonneg hγ a) (fun ω e' he' => (hscore a ω e' he').choose_spec.1.differentiableAt)
    (fun ω e' he' => by rw [(hscore a ω e' he').choose_spec.1.fderiv]; exact (hscore a ω e' he').choose_spec.2)
    (fun ω => hp1 h hh x hxU a ω)
  refine ⟨c1, c2, c3, fun a => ?_, fun a => ?_, fun h2 => ?_⟩
  · have e1 : (fun η => fderiv ℝ (fun e => dirD_56a (fun y => Real.exp (L e y η)) x (centLin h (EuclideanSpace.single a 1))) e) =
        fun η => fderiv ℝ (fun e => Real.exp (L e x η) * pd (L e) x (centLin h (EuclideanSpace.single a 1)) η) e := by
      funext η
      exact Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hH.isOpen.mem_nhds heH) fun e' he' => eD a e' he' η)
    show FoldLe_56a h _ ω (C' * (centEnv γ h a ω * mEnv h γ' ω) * _)
    rw [e1, centEnv_eq]
    exact (hdir a).1
  · show |_| ≤ C' * (centEnv γ h a ω * mEnv h γ' ω) * _
    simp only [eD a e heH, eD a η₀ hη₀]
    rw [centEnv_eq]
    exact (hdir a).2
  · exact c5 (fun ω e' he' => (hd1 ω e' he').contDiffWithinAt) (fun ω e' he' => (h2 x hxU e' he' ω).trans
      (mul_le_mul_of_nonneg_left (hle ω) hCN))

/-- **`lem:pc-symb`**, all clauses. -/
theorem lem_pc_symb_paper_56a : (type_of% @pc_symb_a_56a) ∧ (type_of% @pc_symb_b_56a) ∧ (type_of% @pc_symb_c_known_56a) ∧
    (type_of% @pc_symb_c_unknown_56a) :=
  ⟨@pc_symb_a_56a, @pc_symb_b_56a, @pc_symb_c_known_56a, @pc_symb_c_unknown_56a⟩

end MLEJets.Bridge

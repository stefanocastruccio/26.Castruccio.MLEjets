import MLEJets.Bridge.LemPcSymbPaper_56a

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.RevU

open Real Set Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b MLEJets.Bridge

variable {p q r d : ℕ}

set_option maxHeartbeats 1600000 in
/-- **`lem:pc-symb`(c), smoothness unknown** (derivatives in centred coordinates): Assumption H (`AssHS`) and the
log-scale form of the model on `H'`; raw points `x ∈ N_h`, `η ∈ conv(H)`, `h` small, `ω ∈ ℝ^d`; `f_{0,h} = f_{ϑ₀,η₀,h}`. -/
theorem pc_symb_c_unknown_Hi {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η₀ : P3Vec r} {γ' CN : ℝ} {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hH : AssHS L x₀ U γ {η₀} H' η₀ γ' CN dηL dηpd)
    (hHc : IsCompact H) (hHs : H ⊆ H')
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
  obtain ⟨hsub, D₀, hD₀, hD⟩ := hull_56a hHc hH.convex hHs η₀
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


/-- The canonical hypothesis gives the weaker one: Assumptions E, F only at `η₀`. -/
theorem assHS_base {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η₀ : P3Vec r} {γ' CN : ℝ} {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (h : AssHS L x₀ U γ H H' η₀ γ' CN dηL dηpd) :
    AssHS L x₀ U γ {η₀} H' η₀ γ' CN dηL dηpd :=
  { h with
    H_compact := isCompact_singleton
    H_sub := singleton_subset_iff.2 (h.H_sub h.η0_mem)
    η0_mem := mem_singleton _
    E := fun e he => by rw [mem_singleton_iff.1 he]; exact h.E _ h.η0_mem
    F := fun e he => by rw [mem_singleton_iff.1 he]; exact h.F _ h.η0_mem
    logScale := fun e he => by rw [mem_singleton_iff.1 he]; exact h.logScale _ h.η0_mem }

/-! ### (ii) order of the derivatives -/

/-- `∂_w^η ∂_v^ϑ φ = ∂_v^ϑ ∂_w^η φ` for `φ` jointly `C²`. -/
theorem mixed_comm {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {φ : W × V → ℝ} {S : Set W} {H' : Set V} (hS : IsOpen S) (hH : IsOpen H') (hφ : ContDiffOn ℝ 2 φ (S ×ˢ H')) {x : W}
    (hx : x ∈ S) {e : V} (he : e ∈ H') (v : W) (w : V) :
    fderiv ℝ (fun e' => dirD_56a (fun y => φ (y, e')) x v) e w =
      dirD_56a (fun y => fderiv ℝ (fun e' => φ (y, e')) e w) x v := by
  have ho : IsOpen (S ×ˢ H') := hS.prod hH
  have hat : ∀ y ∈ S, ∀ e' ∈ H', ContDiffAt ℝ 2 φ (y, e') := fun y hy e' he' => hφ.contDiffAt (ho.mem_nhds ⟨hy, he'⟩)
  have hdd : DifferentiableAt ℝ (fderiv ℝ φ) (x, e) :=
    ((hat x hx e he).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : (fun e' => dirD_56a (fun y => φ (y, e')) x v) =ᶠ[𝓝 e] fun e' => fderiv ℝ φ (x, e') (v, 0) := by
    refine eventually_of_mem (hH.mem_nhds he) fun e' he' => ?_
    have h2 : HasFDerivAt (fun y => φ (y, e')) _ x :=
      ((hat x hx e' he').differentiableAt (by norm_num)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const e' x))
    show dirD_56a (fun y => φ (y, e')) x v = _
    rw [dirD_eq_56a h2.differentiableAt, h2.fderiv]; simp
  have h3 : (fun y => fderiv ℝ (fun e' => φ (y, e')) e w) =ᶠ[𝓝 x] fun y => fderiv ℝ φ (y, e) (0, w) := by
    refine eventually_of_mem (hS.mem_nhds hx) fun y hy => ?_
    have h2 : HasFDerivAt (fun e' => φ (y, e')) _ e :=
      ((hat y hy e he).differentiableAt (by norm_num)).hasFDerivAt.comp e
        ((hasFDerivAt_const y e).prodMk (hasFDerivAt_id e))
    show fderiv ℝ (fun e' => φ (y, e')) e w = _
    rw [h2.fderiv]; simp
  have h4 : HasFDerivAt (fun e' => fderiv ℝ φ (x, e') (v, 0)) _ e :=
    (hdd.hasFDerivAt.comp e ((hasFDerivAt_const x e).prodMk (hasFDerivAt_id e))).clm_apply (hasFDerivAt_const (v, (0 : V)) e)
  have h5 : HasFDerivAt (fun y => fderiv ℝ φ (y, e) (0, w)) _ x :=
    (hdd.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const e x))).clm_apply (hasFDerivAt_const ((0 : W), w) x)
  have hsymm := (hat x hx e he).isSymmSndFDerivAt (by simp)
  rw [h1.fderiv_eq, h4.fderiv, dirD_eq_56a (h5.differentiableAt.congr_of_eventuallyEq h3), h3.fderiv_eq, h5.fderiv]
  simpa using hsymm (0, w) (v, 0)

/-! ### (i) sup norm and Euclidean norm -/

/-- Euclidean distance to the dual lattice -/
def distE (h : ℝ) (ω : Fin d → ℝ) : ℝ := ⨅ q : Fin d → ℤ, Partials19b.eNorm (ω - (2 * π / h) • intVec q)

theorem dist_compare (h : ℝ) (ω : Fin d → ℝ) :
    Metric.infDist ω (dualLattice h) ≤ distE h ω ∧ distE h ω ≤ (√d + 1) * Metric.infDist ω (dualLattice h) := by
  have hbdd : BddBelow (range fun q : Fin d → ℤ => Partials19b.eNorm (ω - (2 * π / h) • intVec q)) :=
    ⟨0, by rintro _ ⟨q, rfl⟩; exact eNorm_nonneg _⟩
  have hmem : ∀ q : Fin d → ℤ, (2 * π / h) • intVec q ∈ dualLattice (d := d) h := fun q => ⟨q, rfl⟩
  have hsd : 0 < √(d : ℝ) + 1 := by positivity
  constructor
  · refine le_ciInf fun q => ?_
    refine (Metric.infDist_le_dist_of_mem (hmem q)).trans ?_
    rw [dist_eq_norm]; exact norm_le_eNorm _
  · rw [← div_le_iff₀' hsd]
    refine (Metric.le_infDist ⟨_, hmem 0⟩).2 ?_
    rintro _ ⟨q, rfl⟩
    rw [div_le_iff₀' hsd, dist_eq_norm]
    refine (ciInf_le hbdd q).trans ((eNorm_le_sqrt_mul_norm _).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- the paper's `m_γ`, Euclidean distance -/
def mE (h γ : ℝ) (ω : Fin d → ℝ) : ℝ := (1 + distE h ω) ^ (-γ)

/-- **`m_γ` in the two norms**: `m^E ≤ m ≤ (√d+1)^γ m^E`. -/
theorem mEnv_compare {γ : ℝ} (hγ : 0 ≤ γ) (h : ℝ) (ω : Fin d → ℝ) :
    mE h γ ω ≤ mEnv h γ ω ∧ mEnv h γ ω ≤ (√d + 1) ^ γ * mE h γ ω := by
  obtain ⟨h1, h2⟩ := dist_compare h ω
  have h0 : 0 ≤ Metric.infDist ω (dualLattice h) := Metric.infDist_nonneg
  have hsd : 0 < √(d : ℝ) + 1 := by positivity
  have hs0 := Real.sqrt_nonneg (d : ℝ)
  refine ⟨Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith), ?_⟩
  have h3 := Real.rpow_le_rpow_of_nonpos (z := -γ) (by linarith : 0 < 1 + distE h ω)
    (by nlinarith : 1 + distE h ω ≤ (√d + 1) * (1 + Metric.infDist ω (dualLattice h))) (by linarith)
  rw [Real.mul_rpow hsd.le (by linarith), Real.rpow_neg hsd.le] at h3
  have h4 : 0 < (√(d : ℝ) + 1) ^ γ := Real.rpow_pos_of_pos hsd _
  rw [inv_mul_le_iff₀ h4] at h3
  exact h3

/-- **`Λ̄_h` in the two norms** differ by at most the factor `1 + log(√d+1)`, for any two comparable distances (also
for `Λ_h` itself, in the hypothesis of `N_h`). -/
theorem lambda_compare {h a b : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (√d + 1) * a) :
    1 + |Real.log (h * (1 + a))| ≤ (1 + Real.log (√d + 1)) * (1 + |Real.log (h * (1 + b))|) ∧
    1 + |Real.log (h * (1 + b))| ≤ (1 + Real.log (√d + 1)) * (1 + |Real.log (h * (1 + a))|) := by
  have hs0 := Real.sqrt_nonneg (d : ℝ)
  have hsd : 0 < √(d : ℝ) + 1 := by positivity
  set K := Real.log (√(d : ℝ) + 1)
  have hK : 0 ≤ K := Real.log_nonneg (by linarith)
  have p1 : 0 < h * (1 + a) := by positivity
  have p2 : 0 < h * (1 + b) := mul_pos hh (by linarith)
  have l1 : Real.log (h * (1 + a)) ≤ Real.log (h * (1 + b)) := Real.log_le_log p1 (by nlinarith)
  have l2 : Real.log (h * (1 + b)) ≤ K + Real.log (h * (1 + a)) := by
    rw [← Real.log_mul hsd.ne' p1.ne']
    exact Real.log_le_log p2 (by nlinarith [mul_nonneg hh.le hs0])
  set A := Real.log (h * (1 + a))
  set B := Real.log (h * (1 + b))
  have h1 : |A| ≤ K + |B| := by rw [abs_le]; constructor <;> linarith [abs_nonneg B, le_abs_self B, neg_abs_le B]
  have h2 : |B| ≤ K + |A| := by rw [abs_le]; constructor <;> linarith [abs_nonneg A, le_abs_self A, neg_abs_le A]
  constructor <;> nlinarith [mul_nonneg hK (abs_nonneg A), mul_nonneg hK (abs_nonneg B)]

end MLEJets.Bridge.RevU


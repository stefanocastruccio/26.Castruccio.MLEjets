import MLEJets.Bridge.ComposePart3FarLinkN
import MLEJets.Bridge.GridCentGlobalGrid
import MLEJets.GridTaper.CompanionLoc
import MLEJets.GridTaper.FarBlockDataGrid
import MLEJets.AssFGrad

/-!
# `thm:grid` (unknown smoothness), the far link (`P3GridFarLinkN`) for the centred grid

Paper: `supp/part3.tex`, `cor:far`(a) and the remark after it, `ass:K`(i)–(ii).

The far region is handled in raw coordinates `p = ϑ ∈ ℝ^{p+2}` (`rawv`, `jetR`), with the spectral density
`f_p = exp L(p)` on `U` (`fClip`, clipped to `f_{ϑ₀}` off `U` so that every `f_p` is a folded density), the covariance
data `C_p = Σ_h[f_{ϑ₀ + v}]` over displacements `v` (`farCov`), and the stage-dependent map
`φₙ(u, η) = A_h(ϑᶜ₀ + Δₙu) - ϑ₀` (clipped as `centModel`).

* `assE_at`: Assumption E at any `ϑ ∈ U` from Assumption E at `ϑ₀` and `ass:K`(i) (`centAssKi`);
* `fClip_bounds`, `fClip_foldDens`, `farCov`: the covariance data of `cor:far`(a);
* `cgM_Sig_eq_farCov`: `Σₙ(u, η) = C.Σₙ(φₙ(u, η))` (`specCov_grid_eq_covMat`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
open Classical

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Raw coordinates of a jet. -/
def rawv (x : Jet p) : Fin (p + 2) → ℝ := WithLp.ofLp (ofJet x)

/-- The jet of raw coordinates. -/
def jetR (v : Fin (p + 2) → ℝ) : Jet p := jetOf (WithLp.toLp 2 v : P3Vec (p + 2))

@[simp] lemma jetR_rawv (x : Jet p) : jetR (rawv x) = x := by
  simp [jetR, rawv]

lemma rawv_beta (x : Jet p) : rawv x (iBeta p) = x.2.2 := ofJet_beta x

lemma jetR_beta (v : Fin (p + 2) → ℝ) : (jetR v).2.2 = v (iBeta p) := rfl

section Clip

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}

/-- **Assumption E at any `ϑ ∈ U`** from Assumption E at `ϑ₀` and `ass:K`(i). -/
lemma assE_at (hE : AssE L x₀ U) (hK : centAssKi L U γ) {x : Jet p} (hx : x ∈ U) : AssE L x U := by
  obtain ⟨⟨βm, hβm, hβ⟩, ⟨c, C, hc, hb⟩, -, -⟩ := hK
  have hC : 0 < C := by
    have h1 := (hb x hx 0).2
    have h2 : 0 < (1 + Partials19b.eNorm (0 : Fin d → ℝ)) ^ (-2 * x.2.2) := by
      have : 0 ≤ Partials19b.eNorm (0 : Fin d → ℝ) := Real.sqrt_nonneg _
      exact Real.rpow_pos_of_pos (by linarith) _
    by_contra hn; push Not at hn
    have := mul_nonpos_of_nonpos_of_nonneg hn h2.le
    linarith [Real.exp_pos (L x 0)]
  exact ⟨by linarith [hβ x hx], hE.even, hE.cont, ⟨c, C, hc, hC, hb x hx⟩⟩

/-- The spectral density at raw coordinates `v`: `exp L(v)` on `U`, `exp L(ϑ₀)` off `U`. -/
def fClip (L : Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (U : Set (Jet p)) (v : Fin (p + 2) → ℝ) (ω : Fin d → ℝ) : ℝ :=
  if jetR v ∈ U then Real.exp (L (jetR v) ω) else Real.exp (L x₀ ω)

lemma fClip_of_mem {v : Fin (p + 2) → ℝ} (hv : jetR v ∈ U) : fClip L x₀ U v = fun ω => Real.exp (L (jetR v) ω) := by
  funext ω; simp [fClip, hv]

lemma fClip_rawv {x : Jet p} (hx : x ∈ U) : fClip L x₀ U (rawv x) = fun ω => Real.exp (L x ω) := by
  rw [fClip_of_mem (by rwa [jetR_rawv]), jetR_rawv]

/-- `fClip` is `exp L(y)` for some `y ∈ U` (`x₀ ∈ U`). -/
lemma fClip_eq_some (hx₀ : x₀ ∈ U) (v : Fin (p + 2) → ℝ) :
    ∃ y ∈ U, fClip L x₀ U v = fun ω => Real.exp (L y ω) := by
  by_cases hv : jetR v ∈ U
  · exact ⟨jetR v, hv, fClip_of_mem hv⟩
  · exact ⟨x₀, hx₀, by funext ω; simp [fClip, hv]⟩

/-- **Every `f_p` is a folded density** (Assumption E at the point). -/
lemma fClip_foldDens (hE : AssE L x₀ U) (hK : centAssKi L U γ) (hx₀ : x₀ ∈ U) (v : Fin (p + 2) → ℝ) {h : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) : FoldDens h (fClip L x₀ U v) := by
  obtain ⟨y, hy, e⟩ := fClip_eq_some (L := L) hx₀ v
  have hEy := assE_at hE hK hy
  obtain ⟨c, C, hc, -, hb⟩ := assE_sup hEy
  rw [e]
  exact foldDens_of_bounds hc (fun η => (hb η).1) (fun η => (hb η).2) (by linarith [hEy.decay])
    (hEy.cont y hy).measurable (fun η => hEy.even y hy η) hh hh1

/-- `f_y = exp L(y)` is a folded density for `y ∈ U`. -/
lemma foldDens_exp_at (hE : AssE L x₀ U) (hK : centAssKi L U γ) {y : Jet p} (hy : y ∈ U) {h : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) : FoldDens h (fun ω => Real.exp (L y ω)) := by
  have hEy := assE_at hE hK hy
  obtain ⟨c, C, hc, -, hb⟩ := assE_sup hEy
  exact foldDens_of_bounds hc (fun η => (hb η).1) (fun η => (hb η).2) (by linarith [hEy.decay])
    (hEy.cont y hy).measurable (fun η => hEy.even y hy η) hh hh1

open Microergodic.CompanionLoc in
/-- **The covariance data of `cor:far`(a)** over raw displacements `v` (`ϑ = ϑ₀ + v`): `Σₙ(v) = Σ_{hₙ}[f_{ϑ₀+v}]`
on the grid design `hₙm`. -/
def farCov (hE : AssE L x₀ U) (hK : centAssKi L U γ) (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hm : ∀ n, Function.Injective (m n)) :
    CovData N (p + 2) Unit where
  Sig n v _ := gridSig (dotB d) (h n) (m n) (fClip L x₀ U (rawv x₀ + v))
  dSig _ _ _ := 0
  η₀ := ()
  Sig_pd n v _ := by
    obtain ⟨y, hy, e⟩ := fClip_eq_some (L := L) hx₀ (rawv x₀ + v)
    have hEy := assE_at hE hK hy
    obtain ⟨c, C, hc, -, hb⟩ := assE_sup hEy
    rw [e]
    exact gridSig_posDef (dotB d) hc (by linarith [hEy.decay]) (hh n) (hh1 n) dotB_apply (hm n)
      (fun η => (hb η).1) (fun η => (hb η).2) (hEy.cont y hy).measurable (fun η => hEy.even y hy η)
  dSig_symm _ _ _ := by simp

lemma jetR_add_smul (v w : Fin (p + 2) → ℝ) (a b : ℝ) : jetR (a • v + b • w) = a • jetR v + b • jetR w := by
  simp only [jetR, jetOf]; ext <;> simp

/-- `jetR` as a continuous linear map. -/
def jetRL : (Fin (p + 2) → ℝ) →L[ℝ] Jet p :=
  LinearMap.toContinuousLinearMap
    { toFun := jetR
      map_add' := fun v w => by simpa using jetR_add_smul v w 1 1
      map_smul' := fun t v => by simpa using jetR_add_smul v 0 t 0 }

@[simp] lemma jetRL_apply (v : Fin (p + 2) → ℝ) : (jetRL : (Fin (p + 2) → ℝ) →L[ℝ] Jet p) v = jetR v := rfl

lemma jetR_single_tau : jetR (Pi.single (0 : Fin (p + 2)) (1 : ℝ)) = eTau := by
  simp only [jetR, jetOf, eTau]; ext <;> simp [Pi.single_apply]

lemma jetR_single_theta (j : Fin p) : jetR (Pi.single (Fin.succ (Fin.castSucc j)) (1 : ℝ)) = eTh j := by
  simp only [jetR, jetOf, eTh]
  ext k
  · simp [Pi.single_apply]
  · simp [Pi.single_apply, Fin.succ_inj, Fin.castSucc_inj]
  · simp [Pi.single_apply, Fin.succ_inj]

lemma jetR_single_beta : jetR (Pi.single (iBeta p) (1 : ℝ)) = eBe := by
  simp only [jetR, jetOf, eBe, iBeta]
  ext k
  · simp [Pi.single_apply]
  · simp [Pi.single_apply, Fin.succ_inj]
  · simp [Pi.single_apply]

lemma InFarClass.mono {c c' C C' A s : ℝ} {f : (Fin d → ℝ) → ℝ} (hf : InFarClass c C A s f) (hcc : c' ≤ c)
    (hCC : C ≤ C') : InFarClass c' C' A s f := by
  obtain ⟨hs, hlo, hhi, hm, hev, f', hd, hd'⟩ := hf
  exact ⟨hs, fun η => le_trans (mul_le_mul_of_nonneg_right hcc (by positivity)) (hlo η),
    fun η => le_trans (hhi η) (mul_le_mul_of_nonneg_right hCC (by positivity)), hm, hev, f', hd, hd'⟩

lemma log_one_add_sq_le (t : ℝ) (ht : 0 ≤ t) : Real.log (1 + t ^ 2) ≤ 2 * Real.log (1 + t) := by
  rw [← Real.log_rpow (by linarith)]
  exact Real.log_le_log (by positivity) (by
    rw [show (1 + t) ^ (2 : ℝ) = (1 + t) ^ (2 : ℕ) by norm_cast]
    nlinarith)

/-- **The class bounds of `sec:far-brackets`** on `U' = {v : jetR v ∈ Θ}` for `f_v = exp L(v)` (`Θ ⊆ U`, `|β| ≤ R`
on `Θ`, `ass:K`(i), Assumptions E–F, the log-scale structure). -/
theorem centFarClass (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (hK : centAssKi L U γ) {Θ : Set (Jet p)} (hΘU : Θ ⊆ U) {R : ℝ} (hΘR : ∀ x ∈ Θ, |x.2.2| ≤ R) :
    ∃ (c Cc Acl sm sp Msc : ℝ) (sexp : (Fin (p + 2) → ℝ) → ℝ)
      (F' : (Fin d → ℝ) → (Fin (p + 2) → ℝ) → (Fin (p + 2) → ℝ) →L[ℝ] ℝ),
    0 < c ∧ c ≤ Cc ∧ (d : ℝ) < sm ∧ 0 ≤ Acl ∧ 0 ≤ Msc ∧
    (∀ v ∈ {v | jetR v ∈ Θ}, sm ≤ sexp v ∧ sexp v + 1 ≤ sp ∧ InFarClass c Cc Acl (sexp v) (fClip L x₀ U v)) ∧
    (∀ ω, ∀ v ∈ {v | jetR v ∈ Θ}, HasFDerivWithinAt (fun v => Real.log (fClip L x₀ U v ω)) (F' ω v)
      {v | jetR v ∈ Θ} v) ∧
    (∀ ω, ∀ v ∈ {v | jetR v ∈ Θ}, ∀ a, |F' ω v (Pi.single a 1)| ≤
      Msc * (1 + Real.log (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖))) := by
  obtain ⟨⟨βm, hβm, hβ⟩, ⟨c, C, hc, hb⟩, hreg, ⟨Cg, hg⟩⟩ := hK
  obtain ⟨C1, hC1⟩ := hF.first
  set K := max 1 √(d : ℝ) with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  set sp := 2 * max R βm + 1 with hspdef
  set c' := c * K ^ (-sp) with hc'def
  have hc' : 0 < c' := by positivity
  set A := √(d : ℝ) * |Cg| with hAdef
  have hA : 0 ≤ A := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨c', max C c', A * K, 2 * βm, sp, |C1| + 2, fun v => 2 * (jetR v).2.2,
    fun ω v => (fderiv ℝ (fun y => L y ω) (jetR v)).comp jetRL, hc', le_max_right _ _, by linarith,
    by positivity, by positivity, fun v hv => ?_, fun ω v hv => ?_, fun ω v hv a => ?_⟩
  · set x := jetR v
    have hxU : x ∈ U := hΘU hv
    have hβx := hβ x hxU
    have hRx : x.2.2 ≤ max R βm := le_trans (le_abs_self _) ((hΘR x hv).trans (le_max_left _ _))
    refine ⟨by linarith, by linarith, ?_⟩
    rw [fClip_of_mem hxU]
    have hs : (d : ℝ) < 2 * x.2.2 := by linarith
    have hcl := inFarClass_of_euclid (f := fun ω => Real.exp (L x ω)) hc.le hA hs
      (fun η => by
        have := (hb x hxU η).1
        rw [eNorm_eq_norm_toLp, show -2 * x.2.2 = -(2 * x.2.2) by ring] at this
        exact this)
      (fun η => by
        have := (hb x hxU η).2
        rw [eNorm_eq_norm_toLp, show -2 * x.2.2 = -(2 * x.2.2) by ring] at this
        exact this)
      (hreg x hxU).1.continuous.rexp.measurable (fun η => hE.even x hxU η)
      (fun y => (Real.exp (L x (WithLp.ofLp y)) • fderiv ℝ (L x) (WithLp.ofLp y)).comp ofLpCLM)
      (fun y _ => ((((hreg x hxU).1.differentiable one_ne_zero (WithLp.ofLp y)).hasFDerivAt).exp).comp y
        ofLpCLM.hasFDerivAt)
      (fun y _ => by
        set η := WithLp.ofLp y
        have hdx : DifferentiableAt ℝ (L x) η := (hreg x hxU).1.differentiable one_ne_zero η
        have h1 : ‖fderiv ℝ (L x) η‖ ≤ A * (1 + ‖y‖)⁻¹ := by
          calc ‖fderiv ℝ (L x) η‖ ≤ √(d : ℝ) * gradNorm (L x) η := norm_fderiv_le_sqrt_mul_gradNorm hdx
            _ ≤ √(d : ℝ) * (|Cg| * Partials19b.wEnv 1 η) := mul_le_mul_of_nonneg_left
                (((hg x hxU η).1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (wEnv_nonneg 1 η)))
                (Real.sqrt_nonneg _)
            _ = A * (1 + ‖y‖)⁻¹ := by
                rw [wEnv_one, eNorm_eq_norm_toLp, WithLp.toLp_ofLp]; ring
        calc ‖(Real.exp (L x η) • fderiv ℝ (L x) η).comp ofLpCLM‖
            ≤ ‖Real.exp (L x η) • fderiv ℝ (L x) η‖ * ‖(ofLpCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖Real.exp (L x η) • fderiv ℝ (L x) η‖ * 1 :=
              mul_le_mul_of_nonneg_left norm_ofLpCLM_le (norm_nonneg _)
          _ = Real.exp (L x η) * ‖fderiv ℝ (L x) η‖ := by
              rw [mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          _ ≤ Real.exp (L x η) * (A * (1 + ‖y‖)⁻¹) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = A * (1 + ‖y‖)⁻¹ * Real.exp (L x η) := by ring)
    refine InFarClass.mono hcl ?_ (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)) hc.le
  · set x := jetR v
    have hxU : x ∈ U := hΘU hv
    have hdiff : DifferentiableAt ℝ (fun y => L y ω) x :=
      ((hF.smooth ω).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)
    have hd := hdiff.hasFDerivAt.comp v (jetRL : (Fin (p + 2) → ℝ) →L[ℝ] Jet p).hasFDerivAt
    refine hd.hasFDerivWithinAt.congr (fun w hw => ?_) ?_
    · rw [fClip_of_mem (hΘU hw), Real.log_exp]; rfl
    · rw [fClip_of_mem hxU, Real.log_exp]; rfl
  · set x := jetR v
    have hxU : x ∈ U := hΘU hv
    have hdiff : DifferentiableAt ℝ (fun y => L y ω) x :=
      ((hF.smooth ω).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)
    have hlog0 : 0 ≤ Real.log (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) :=
      Real.log_nonneg (by linarith [norm_nonneg (WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))])
    have hC0 : 0 ≤ |C1| := abs_nonneg _
    rw [ContinuousLinearMap.comp_apply, jetRL_apply, ← pd_eq_fderiv hdiff]
    induction a using Fin.cases with
    | zero =>
      rw [jetR_single_tau, pd_tau_of_logScale hLS, abs_one]
      nlinarith
    | succ b =>
      induction b using Fin.lastCases with
      | last =>
        rw [show (Fin.succ (Fin.last p) : Fin (p + 2)) = iBeta p from rfl, jetR_single_beta]
        have h1 := (hC1 x hxU ω).2
        have hn : nsq ω = ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
          rw [← eNorm_eq_norm_toLp, Partials19b.eNorm, Real.sq_sqrt (nsq_nonneg ω)]
        have h2 := log_one_add_sq_le _ (norm_nonneg (WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d)))
        have h3 : 0 ≤ Real.log (1 + nsq ω) := Real.log_nonneg (by linarith [nsq_nonneg ω])
        rw [hn] at h1 h3
        have h4 : |pd L x eBe ω| ≤ |C1| + Real.log (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by
          have := abs_sub (pd L x eBe ω + Real.log (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖ ^ 2))
            (Real.log (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖ ^ 2))
          rw [add_sub_cancel_right, abs_of_nonneg h3] at this
          linarith [le_abs_self C1]
        nlinarith
      | cast j =>
        rw [jetR_single_theta]
        have h1 := (hC1 x hxU ω).1 j
        have hw := Partials19b.wEnv_le_one (d := d) (hF.order j).1 ω
        have hw0 := Partials19b.wEnv_nonneg (d := d) (γ j) ω
        have h2 : |pd L x (eTh j) ω| ≤ |C1| := by
          refine h1.trans ?_
          calc C1 * Partials19b.wEnv (γ j) ω ≤ |C1| * Partials19b.wEnv (γ j) ω :=
                mul_le_mul_of_nonneg_right (le_abs_self _) hw0
            _ ≤ |C1| * 1 := mul_le_mul_of_nonneg_left hw hC0
            _ = |C1| := mul_one _
        nlinarith

lemma abs_beta_le_norm (x : Jet p) : |x.2.2| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_snd_le x.2).trans (norm_snd_le x)

lemma norm_rawv_le (x : Jet p) : ‖rawv x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  induction i using Fin.cases with
  | zero =>
    show |rawv x 0| ≤ ‖x‖
    rw [show rawv x 0 = x.1 from ofJet_tau x, ← Real.norm_eq_abs]; exact norm_fst_le x
  | succ b =>
    induction b using Fin.lastCases with
    | last =>
      rw [show rawv x (Fin.succ (Fin.last p)) = x.2.2 from ofJet_beta x]; exact abs_beta_le_norm x
    | cast j =>
      rw [show rawv x (Fin.succ (Fin.castSucc j)) = x.2.1 j from ofJet_theta x j, ← Real.norm_eq_abs]
      exact (norm_le_pi_norm x.2.1 j).trans ((norm_fst_le x.2).trans (norm_snd_le x))

lemma rawv_jetR (v : Fin (p + 2) → ℝ) : rawv (jetR v) = v := by
  funext i
  induction i using Fin.cases with
  | zero => exact ofJet_tau _
  | succ b =>
    induction b using Fin.lastCases with
    | last => exact ofJet_beta _
    | cast j => exact ofJet_theta _ j

/-- **`eq:far-bandgrid` at `a = 0`** from `ass:K`(ii) (`centBandK`, the infimum over `a` is at most its value at
`a = 0`), in raw coordinates on `P = {v : jetR v ∈ Θ}` (`Θ ⊆ U`, `ϑ₀ ∈ U`). -/
theorem centFarBand {Θ : Set (Jet p)} (hΘU : Θ ⊆ U) (hx₀ : x₀ ∈ U) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hband : centBandK L x₀ Θ h) :
    ∃ cb : ℝ, 0 < cb ∧ ∀ᶠ n in atTop, ∀ v ∈ {v | jetR v ∈ Θ},
      1 / Real.log (1 / h n) ≤ |v (iBeta p) - rawv x₀ (iBeta p)| →
      cb * min ((v (iBeta p) - rawv x₀ (iBeta p)) ^ 2) 1 ≤ h n ^ d * ∫ ω in (closedAnnulus (π / (4 * h n))
        (π / (2 * h n)) : Set (EuclideanSpace ℝ (Fin d))),
          min (logRatioFold (h n) (fClip L x₀ U v) (fClip L x₀ U (rawv x₀)) ω ^ 2) 1 := by
  obtain ⟨c, hc, hb⟩ := hband
  refine ⟨c, hc, ?_⟩
  filter_upwards [hb] with n hn v hv hβ
  have hvx : v (iBeta p) = (jetR v).2.2 := rfl
  rw [hvx, rawv_beta] at hβ ⊢
  have h1 := hn (jetR v) hv hβ
  rw [fClip_of_mem (hΘU hv), fClip_rawv hx₀]
  refine h1.trans ?_
  have hbdd : BddBelow (Set.range fun a : ℝ => h n ^ d * ∫ ω in (closedAnnulus (π / (4 * h n))
      (π / (2 * h n)) : Set (EuclideanSpace ℝ (Fin d))), min ((logRatioFold (h n) (fun ξ => Real.exp (L (jetR v) ξ))
        (fun ξ => Real.exp (L x₀ ξ)) ω - a) ^ 2) 1) := by
    refine ⟨h n ^ d * 0, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact mul_le_mul_of_nonneg_left (integral_nonneg fun ω => le_min (sq_nonneg _) zero_le_one)
      (pow_nonneg (hh n).le d)
  refine (ciInf_le hbdd 0).trans (le_of_eq ?_)
  simp only [sub_zero]

end Clip


section Cent

variable {r : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
  (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
  (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
  (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
  (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
  (hm : ∀ n, Function.Injective (m n)) {Dd : Set (EuclideanSpace ℝ (Fin d))} (hΔ : ∀ n a, 0 < centDelta Dd L x₀ h n a)

/-- The raw displacement `A_h(ϑᶜ₀ + Δₙu) - ϑ₀` of the parameter used by `centModel` at `u` (clipped). -/
def cgPhi (n : ℕ) (w : P3Vec (p + 2) × P3Vec r) : (Fin (p + 2) → ℝ) × Unit :=
  (rawv (cent x₀.2.2 (h n) ((cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).ptS n w.1)) - rawv x₀, ())

open Microergodic.CompanionLoc in
/-- **`Σₙ(u, η) = C.Σₙ(φₙ(u, η))`** for the centred grid and the far covariance data. -/
theorem cgM_Sig_eq_farCov (hK : centAssKi L U γ)
    (A : P3Atoms (p + 2) r (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N)
    (n : ℕ) (w : P3Vec (p + 2) × P3Vec r) :
    ((cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A).Sig n w.1 w.2 =
      (farCov hE hK hx₀ N h hh hh1 m hm).Sig n
        (cgPhi hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ n w).1
        (cgPhi hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ n w).2 := by
  set M := cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ
  set y := cent x₀.2.2 (h n) (M.ptS n w.1) with hy
  have hyU : y ∈ U := (M.ptS_mem n w.1).1.1
  show specCov volume (fun j => h n • zE (m n j))
      ((Ch (h n) : Set E).indicator (foldE (h n) (fun ω => Real.exp (L y ω)))) =
    gridSig (dotB d) (h n) (m n) (fClip L x₀ U (rawv x₀ + (rawv y - rawv x₀)))
  rw [add_sub_cancel, fClip_rawv hyU]
  exact specCov_grid_eq_covMat (dotB d) (hh n) dotB_apply (m n) (foldDens_exp_at hE hK hyU (hh n) (hh1 n))

/-- The base point: `Σₙ(0, η₀) = C.Σₙ(0, ())`. -/
theorem cgM_Sig0_eq_farCov (hK : centAssKi L U γ)
    (A : P3Atoms (p + 2) r (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N)
    (n : ℕ) :
    ((cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A).Sig n 0
        ((cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A).η0 =
      (farCov hE hK hx₀ N h hh hh1 m hm).Sig n 0 (farCov hE hK hx₀ N h hh hh1 m hm).η₀ := by
  have e := cgM_Sig_eq_farCov hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ hK A n (0, η0)
  have e2 : (cgPhi hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ n (0, η0)).1 = 0 := by
    show rawv (cent x₀.2.2 (h n) ((cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).ptS n 0)) - rawv x₀ = 0
    rw [P3FoldModelN.ptS_zero]
    show rawv (cent x₀.2.2 (h n) (ofJet x₀)) - rawv x₀ = 0
    rw [cent_ofJet, sub_self]
  rw [e2] at e
  exact e


/-- **The far region in raw coordinates**: `(u, η)` far (`|Δ_ββu_β| ≥ C₀/L`, `u ∈ centU Θ`) has raw parameter
`A_h(ϑᶜ₀+Δₙu) ∈ Θ` with `|β - β₀| ≥ C₀/L` (`Θ` inside the domain `Θ'ₙ` of `centModel`). -/
theorem centFarOf (Θ : Set (Jet p))
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (A : P3Atoms (p + 2) r (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N)
    (C0 : ℝ) (n : ℕ)
    (w : P3Vec (p + 2) × P3Vec r)
    (hw : w ∈ P3far ((cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A)
      (iBeta p) (fun n => Real.log (1 / h n)) C0 (centU x₀ Θ h (centDelta Dd L x₀ h)) {η0} n) :
    rawv x₀ + (cgPhi hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ n w).1 ∈ {v | jetR v ∈ Θ} ∧
      C0 / Real.log (1 / h n) ≤
        |(rawv x₀ + (cgPhi hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ n w).1) (iBeta p) -
          rawv x₀ (iBeta p)| := by
  set M := cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ
  obtain ⟨hu, hfar, -⟩ := hw
  have hmem : M.pt n w.1 ∈ M.Θ' n := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hΘ _ hu
    exact ⟨⟨h1, Metric.mem_ball.2 h2⟩, h3⟩
  have hpt : M.ptS n w.1 = M.pt n w.1 := by unfold P3FoldModelN.ptS; rw [ite_eq_left hmem]
  have e1 : rawv x₀ + (cgPhi hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ n w).1 =
      rawv (cent x₀.2.2 (h n) (M.pt n w.1)) := by
    show rawv x₀ + (rawv (cent x₀.2.2 (h n) (M.ptS n w.1)) - rawv x₀) = _
    rw [hpt, add_sub_cancel]
  rw [e1]
  refine ⟨by show jetR (rawv _) ∈ Θ; rw [jetR_rawv]; exact hu, ?_⟩
  rw [rawv_beta, rawv_beta, cent_beta]
  have hb := centModel_beta_sub hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1 hm n
    (WithLp.ofLp w.1)
  rw [WithLp.toLp_ofLp] at hb
  have e2 : WithLp.ofLp (M.pt n w.1) (iBeta p) = (jetOf (M.pt n w.1)).2.2 := rfl
  rw [e2, hb]
  exact hfar

open Microergodic.CompanionLoc in
/-- **The far link of the centred grid** (`P3GridFarLinkN` with nuisance type `Unit`): the covariance data `farCov`,
the map `cgPhi`, the grid design `G_h = hℤ^d ∩ D` (`D°` nonempty), raw coordinates `P = U' = {v : jetR v ∈ Θ}`,
`p₀ = ϑ₀`, `f = fClip`. Hypotheses besides the paper's: `Θ ⊆ U ∩ B(ϑ₀,1) ∩ {|β-β₀| < ε₀/2}` (the domain of
`centModel`). -/
def cgFarLink (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0)) (hK : centAssKi L U γ)
    (hDd : Bornology.IsBounded Dd) (hDint : (interior Dd).Nonempty)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (Θ : Set (Jet p)) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (A : P3Atoms (p + 2) r (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N) :
    P3GridFarLinkN (centGrid hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Θ A) (iBeta p)
      (fun n => Real.log (1 / h n)) (centU x₀ Θ h (centDelta Dd L x₀ h)) {η0} Unit where
  C := farCov hE hK hx₀ N h hh hh1 m hm
  φ := cgPhi hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ
  hφ := cgM_Sig_eq_farCov hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ hK A
  hbase := cgM_Sig0_eq_farCov hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ hK A
  d := d
  hd := hd
  B := dotB d
  hBdot := dotB_apply
  h := h
  hh := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend (Eventually.of_forall hh)
  hLh := fun _ => rfl
  mdes := m
  hinj := hm
  Do := interior Dd
  hDo := isOpen_interior
  hDne := hDint
  hdesign := fun n z hz => (hgrid n z).1 (interior_subset hz)
  RD := max hDd.exists_norm_le.choose 0
  hRD := le_max_right _ _
  hDb := fun n i => (hDd.exists_norm_le.choose_spec _ ((hgrid n _).2 ⟨i, rfl⟩)).trans (le_max_left _ _)
  q' := p + 2
  e := fun θ => rawv x₀ + θ.1
  f := fClip L x₀ U
  hSigGrid := fun _ _ => rfl
  hFD := fun n _ => fClip_foldDens hE hK hx₀ _ (hh n) (hh1 n)
  P := {v | jetR v ∈ Θ}
  U' := {v | jetR v ∈ Θ}
  hPU := subset_rfl
  hUc := fun v hv w hw a b ha hb hab => by
    show jetR (a • v + b • w) ∈ Θ
    rw [jetR_add_smul]; exact hΘv hv hw ha hb hab
  RP := max hΘc.isBounded.exists_norm_le.choose 0
  hRP := le_max_right _ _
  hPb := fun v hv => by
    rw [← rawv_jetR v]
    exact (norm_rawv_le _).trans ((hΘc.isBounded.exists_norm_le.choose_spec _ hv).trans (le_max_left _ _))
  p₀ := rawv x₀
  hp₀ := by show jetR (rawv x₀) ∈ Θ; rw [jetR_rawv]; exact hx₀Θ
  he₀ := add_zero _
  hfpos := fun v ω => by unfold fClip; split_ifs <;> exact Real.exp_pos _
  iβ' := iBeta p
  class_of := fun _ => centFarClass hE hF hU hLS hK (fun x hx => (hΘ x hx).1.1)
    (R := max hΘc.isBounded.exists_norm_le.choose 0) (fun x hx =>
      (abs_beta_le_norm x).trans ((hΘc.isBounded.exists_norm_le.choose_spec _ hx).trans (le_max_left _ _)))
  band_of := fun hb => centFarBand (fun x hx => (hΘ x hx).1.1) hx₀ hh hb
  far_of := fun C0 _ n w hw => centFarOf hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Θ hΘ A C0 n w hw

end Cent

end MLEJets.Bridge

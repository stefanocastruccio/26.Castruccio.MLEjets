import MLEJets.Bridge.P3CentNuisPaper
import MLEJets.Bridge.P3MaternInfoSAll
import MLEJets.Bridge.P3MaternGrid

/-!
# `thm:grid`(a),(c) with the smoothness unknown for `d ≤ 3`: the Matérn range as a nuisance

Paper: `paper/sections/part1.tex`, `thm:grid`(c) ("parts (a) and (b) hold with the smoothness unknown") and
`cor:matern`(a) (`d ≤ 3`: the range is a nuisance), proved in `supp/part3.tex` Section `sec:unknown` with
Assumption H (`AssHS`) and the nuisance-centred route (`P3_thm_onestepS_nuis_paper`, `P3_prop_uniformS_nuis_paper`).

The model: jet `ϑ = (τ, β)` (`p = 0`), nuisance `a = α² ∈ H = [c-ρ, c+ρ] ⊂ (0,∞)` (`P3Vec 1`),
`log f_{ϑ,a}(ω) = τ - β log(a + |ω|²)` (`nL`). Assumption H holds with `γ' = 2 > d/2` (`d ≤ 3`).

* `nassE`, `nassF`: Assumptions E and F for `ϑ ↦ nL a ϑ` at every `a > 0` (`β₀ > d/2`).
* `nassHS`: Assumption H (`AssHS`) on `U × H'`, `H' = (c-ρ', c+ρ')`, `γ' = 2`, `d ≤ 3`.
* `centSym_nL`: the centred folded scores are the `τ`- and `β`-symbols `sSymb · 0`, `sSymb · 2` of `thm:gammaS`.
* `nhG_seq`: the growth part of Assumption G at `a* ∈ H` along every `0 < h_n ≤ 1`, `h_n → 0` (`1 ≤ d`).
* `nhG2`, `gram2T_posDef`: the limit part, `Γ` = the `{τ, β}` block of `gramLim` (correlation of `1, Λ₀` in
  `L²([-π,π]^d)`), positive definite.
* **`maternNuis_info`** (`thm:grid`(c)(a), `1 ≤ d ≤ 3`): `Δ_h(I_h(η) - Ĩ_h(ϑ₀,η*))Δ_h → 0` for every `η ∈ H`.
* **`maternNuis_onestep`** (`thm:grid`(c)(b), `1 ≤ d ≤ 3`): the centred one-step estimator is efficient under every
  nuisance `η ∈ H`.

* `gammaSInputs_tb`, `growth_b'`, `growth_tb` (general for the Matérn symbols): the `{τ^c, β}` inputs of
  `thm:gammaS`(b) and the growth for `β` in every `d ≥ 1`, with the domination `a + 8|w|^{-1/4}` (the library's
  `|w|^{-1/2}` is square integrable on `[-π,π]^d` only for `d ≥ 2`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge.MaternNuisD3

open Real MeasureTheory Filter Topology Matrix GaussianLean MLEJets.Partials19b MLEJets.Bridge
open GaussianLean.Skeleton GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

/-! ### The model -/

/-- `log f_{(τ,β),a}(ω) = τ - β log(a + |ω|²)`, `a = e₀`. -/
noncomputable def nL (e : P3Vec 1) (x : Jet 0) (ω : Fin d → ℝ) : ℝ := x.1 - x.2.2 * Real.log (e.ofLp 0 + nsq ω)

/-- The truth `ϑ₀ = (τ₀, β₀)`. -/
def nX0 (τ₀ β₀ : ℝ) : Jet 0 := (τ₀, 0, β₀)

/-- `U = ℝ × (β₀-1, β₀+1)`. -/
def nU (β₀ : ℝ) : Set (Jet 0) := Set.univ ×ˢ (Set.univ ×ˢ Set.Ioo (β₀ - 1) (β₀ + 1))

lemma nU_isOpen (β₀ : ℝ) : IsOpen (nU β₀) := isOpen_univ.prod (isOpen_univ.prod isOpen_Ioo)

lemma nU_convex (β₀ : ℝ) : Convex ℝ (nU β₀) := convex_univ.prod (convex_univ.prod (convex_Ioo _ _))

lemma nX0_mem (τ₀ β₀ : ℝ) : nX0 τ₀ β₀ ∈ nU β₀ := by
  refine ⟨trivial, trivial, ?_⟩; simp [nX0]

lemma nU_b {β₀ : ℝ} {x : Jet 0} (hx : x ∈ nU β₀) : |x.2.2| ≤ |β₀| + 1 := by
  obtain ⟨-, -, h1, h2⟩ := hx
  rw [abs_le]; constructor <;> [linarith [neg_abs_le β₀]; linarith [le_abs_self β₀]]

lemma nL_x0 (e : P3Vec 1) (τ₀ β₀ : ℝ) : nL (d := d) e (nX0 τ₀ β₀) = matL (matX0 τ₀ (e.ofLp 0) β₀) := rfl

lemma nL_logScale (e : P3Vec 1) (x : Jet 0) (ω : Fin d → ℝ) : nL e x ω = x.1 + nL e (0, x.2) ω := by
  simp [nL]; ring

lemma pd_nL (e : P3Vec 1) (x v : Jet 0) (ω : Fin d → ℝ) :
    pd (nL e) x v ω = v.1 - v.2.2 * Real.log (e.ofLp 0 + nsq ω) := by
  set c := Real.log (e.ofLp 0 + nsq ω)
  have : (fun t : ℝ => nL e (x + t • v) ω) = fun t => (x.1 - x.2.2 * c) + t * (v.1 - v.2.2 * c) := by
    funext t; simp [nL, c]; ring
  unfold pd; rw [this]
  exact ((hasDerivAt_mul_const _).const_add _).deriv

lemma pd2_nL (e : P3Vec 1) (x u v : Jet 0) (ω : Fin d → ℝ) : pd2 (nL e) x u v ω = 0 := by
  unfold pd2; simp_rw [pd_nL]; simp

lemma contDiff_nL (e : P3Vec 1) (ω : Fin d → ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : Jet 0 => nL e x ω) :=
  contDiff_fst.sub (contDiff_snd.snd.mul contDiff_const)

/-- **Assumption E** for `ϑ ↦ nL a ϑ`. -/
theorem nassE {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) :
    AssE (nL (d := d) e) (nX0 τ₀ β₀) (nU β₀) := by
  refine ⟨by show (d : ℝ) / 2 < β₀; linarith, fun x _ ω => by simp [nL, nsq_neg], fun x _ => ?_,
    (matern_assE (τ₀ := τ₀) ha hβ).bounds⟩
  have hpos : ∀ ω : Fin d → ℝ, e.ofLp 0 + nsq ω ≠ 0 := fun ω => by linarith [nsq_nonneg ω]
  unfold nL
  exact Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul
    (Continuous.log (continuous_const.add (contDiff_nsq (n := 0)).continuous) hpos)))

/-- The (empty) orders of `p = 0`. -/
def γ0 : Fin 0 → ℝ := Fin.elim0

/-- **Assumption F** for `ϑ ↦ nL a ϑ` (`p = 0`). -/
theorem nassF {e : P3Vec 1} (ha : 0 < e.ofLp 0) (τ₀ β₀ : ℝ) :
    AssF (nL (d := d) e) (nX0 τ₀ β₀) (nU β₀) γ0 := by
  set a := e.ofLp 0
  refine ⟨fun j => j.elim0, fun ω => (contDiff_nL e ω).contDiffOn, ?_, ?_, ?_, ?_⟩
  · refine ⟨(1 + 2 * a) * (1 + 2 / a), fun x _ ω => ⟨fun j => j.elim0, ?_⟩⟩
    rw [pd_nL]
    have := abs_log_sub_le (a := a) ha (by linarith) (by linarith) (nsq_nonneg ω)
    simpa [eBe] using this
  · exact ⟨0, fun x _ ω => ⟨fun j => j.elim0, fun j => j.elim0, by rw [pd2_nL, abs_zero]⟩⟩
  · have hpos : ∀ ω : Fin d → ℝ, a + nsq ω ≠ 0 := fun ω => by linarith [nsq_nonneg ω]
    have hlog : ContDiff ℝ 1 fun ω : Fin d → ℝ => Real.log (a + nsq ω) :=
      (contDiff_const.add contDiff_nsq).log hpos
    refine ⟨contDiff_const.sub (contDiff_const.mul hlog), ?_, fun j => j.elim0, ?_⟩
    · have : pd (nL e) (nX0 τ₀ β₀) eTau = fun _ : Fin d → ℝ => (1 : ℝ) := funext fun ω => by
        rw [pd_nL]; simp [eTau]
      rw [this]; exact contDiff_const
    · have : pd (nL e) (nX0 τ₀ β₀) eBe = fun ω : Fin d → ℝ => -Real.log (a + nsq ω) := funext fun ω => by
        rw [pd_nL]; simp [eBe, a]
      rw [this]; exact hlog.neg
  · set K₀ := 2 * (1 + 1 / a)
    have hK₀ : 0 < K₀ := by positivity
    set K₁ := 2 * (1 + 1 / (1 : ℝ))
    refine ⟨2 * |β₀| * K₀ + 2 * (K₀ + K₁), fun ω => ⟨?_, fun j => j.elim0, ?_⟩⟩
    all_goals
      have hn := nsq_nonneg ω
      have hp : 0 < a + nsq ω := by linarith
      have hs := eNorm_nonneg ω
      have hw1 := Partials19b.wEnv_nonneg 1 ω
      have e1 : Partials19b.eNorm ω * (a + nsq ω)⁻¹ ≤ K₀ * Partials19b.wEnv 1 ω := mul_inv_le_wEnv_one ha ω
      have e3 : Partials19b.eNorm ω * (1 + nsq ω)⁻¹ ≤ K₁ * Partials19b.wEnv 1 ω := mul_inv_le_wEnv_one one_pos ω
      have hb := abs_nonneg β₀
    · have hD : HasDerivAt (fun r => τ₀ - β₀ * Real.log (a + r)) (-(β₀ * (1 / (a + nsq ω)))) (nsq ω) := by
        have := (((hasDerivAt_id (nsq ω)).const_add a).log hp.ne').const_mul β₀ |>.const_sub τ₀
        simpa using this
      have hfun : nL (d := d) e (nX0 τ₀ β₀) = fun ω => (fun r => τ₀ - β₀ * Real.log (a + r)) (nsq ω) := rfl
      rw [hfun, gradNorm_radial hD.differentiableAt, hD.deriv]
      rw [abs_neg, abs_mul, one_div, abs_of_pos (inv_pos.2 hp)]
      have h1 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 2 * |β₀|)
      have eq : 2 * (|β₀| * (a + nsq ω)⁻¹) * Partials19b.eNorm ω = 2 * |β₀| * (Partials19b.eNorm ω * (a + nsq ω)⁻¹) := by ring
      have : 0 ≤ (2 * (K₀ + K₁)) * Partials19b.wEnv 1 ω := mul_nonneg (by positivity) hw1
      have eq2 : (2 * |β₀| * K₀ + 2 * (K₀ + K₁)) * Partials19b.wEnv 1 ω =
        2 * |β₀| * (K₀ * Partials19b.wEnv 1 ω) + (2 * (K₀ + K₁)) * Partials19b.wEnv 1 ω := by ring
      rw [eq, eq2]; exact h1.trans (le_add_of_nonneg_right this)
    · have hfun : (fun ω : Fin d → ℝ => pd (nL e) (nX0 τ₀ β₀) eBe ω + Real.log (1 + nsq ω)) =
          fun ω => (fun r => -Real.log (a + r) + Real.log (1 + r)) (nsq ω) := by
        funext ω; rw [pd_nL]; simp [eBe, a]
      have hp1 : 0 < 1 + nsq ω := by linarith
      have hD : HasDerivAt (fun r => -Real.log (a + r) + Real.log (1 + r))
          (-(1 / (a + nsq ω)) + 1 / (1 + nsq ω)) (nsq ω) := by
        have := (((hasDerivAt_id (nsq ω)).const_add a).log hp.ne').neg.add
          (((hasDerivAt_id (nsq ω)).const_add 1).log hp1.ne')
        exact this
      rw [hfun, gradNorm_radial hD.differentiableAt, hD.deriv]
      have h1 : |-(1 / (a + nsq ω)) + 1 / (1 + nsq ω)| ≤ (a + nsq ω)⁻¹ + (1 + nsq ω)⁻¹ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, one_div, one_div, abs_of_pos (inv_pos.2 hp), abs_of_pos (inv_pos.2 hp1)]
      have h2 : 2 * |-(1 / (a + nsq ω)) + 1 / (1 + nsq ω)| * Partials19b.eNorm ω ≤
          2 * (Partials19b.eNorm ω * (a + nsq ω)⁻¹ + Partials19b.eNorm ω * (1 + nsq ω)⁻¹) := by nlinarith
      have : 0 ≤ (2 * |β₀| * K₀) * Partials19b.wEnv 1 ω := mul_nonneg (by positivity) hw1
      nlinarith

/-! ### Assumption H -/

/-- The coordinate `e ↦ e₀` of `ℝ¹`. -/
noncomputable abbrev proj0 : P3Vec 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)

/-- `∂_η log f = -β(a+|ω|²)⁻¹ de₀`. -/
noncomputable def dηL (e : P3Vec 1) (x : Jet 0) (ω : Fin d → ℝ) : P3Vec 1 →L[ℝ] ℝ :=
  (-x.2.2 * (e.ofLp 0 + nsq ω)⁻¹) • proj0

/-- `∂_η∂_v log f = -v_β(a+|ω|²)⁻¹ de₀`. -/
noncomputable def dηpd (e : P3Vec 1) (_x v : Jet 0) (ω : Fin d → ℝ) : P3Vec 1 →L[ℝ] ℝ :=
  (-v.2.2 * (e.ofLp 0 + nsq ω)⁻¹) • proj0

lemma hasFDerivAt_aux (u w : ℝ) {e : P3Vec 1} (ω : Fin d → ℝ) (he : 0 < e.ofLp 0) :
    HasFDerivAt (fun e' : P3Vec 1 => u - w * Real.log (e'.ofLp 0 + nsq ω))
      ((-w * (e.ofLp 0 + nsq ω)⁻¹) • proj0) e := by
  have hp : proj0 e + nsq ω ≠ 0 := by
    show e.ofLp 0 + nsq ω ≠ 0; linarith [nsq_nonneg ω]
  have h0 : HasDerivAt (fun t => u - w * Real.log (t + nsq ω)) (-(w * (1 / (proj0 e + nsq ω)))) (proj0 e) := by
    have := (((hasDerivAt_id (proj0 e)).add_const (nsq ω)).log hp).const_mul w |>.const_sub u
    simpa using this
  have h1 := h0.comp_hasFDerivAt e proj0.hasFDerivAt
  refine h1.congr_fderiv ?_
  ext v; simp [proj0]; try ring

lemma norm_smul_proj0_le (c : ℝ) : ‖c • proj0‖ ≤ |c| := by
  rw [norm_smul, Real.norm_eq_abs]
  have := MaternGrid.MaternParams.norm_proj_le
  nlinarith [abs_nonneg c]

/-- **Assumption H** for the Matérn model with the range as a nuisance: `H = B̄(c,ρ)`, `H' = B(c,ρ')`,
`ρ < ρ' < c₀` (so `a ≥ c₀ - ρ' > 0` on `H'`), `γ' = 2 > d/2` (`d ≤ 3`). -/
theorem nassHS (hd3 : d ≤ 3) {τ₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) {c η0 : P3Vec 1} {ρ ρ' : ℝ} (hρ : ρ < ρ')
    (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) :
    AssHS (nL (d := d)) (nX0 τ₀ β₀) (nU β₀) γ0 (Metric.closedBall c ρ) (Metric.ball c ρ') η0 2
      ((|β₀| + 1) * (2 * (1 + 1 / (c.ofLp 0 - ρ')))) dηL dηpd := by
  set a' := c.ofLp 0 - ρ'
  have ha' : 0 < a' := by simp only [a']; linarith
  have hlo : ∀ e ∈ Metric.ball c ρ', a' < e.ofLp 0 := fun e he => by
    have h1 := MaternGrid.abs_coord_sub_le e c
    rw [Metric.mem_ball, dist_eq_norm] at he
    have := (abs_lt.1 (h1.trans_lt he)).1
    simp only [a']; linarith
  have hsub : Metric.closedBall c ρ ⊆ Metric.ball c ρ' := Metric.closedBall_subset_ball hρ
  have hpos : ∀ e ∈ Metric.ball c ρ', 0 < e.ofLp 0 := fun e he => ha'.trans (hlo e he)
  set K := 2 * (1 + 1 / a')
  have hK0 : 0 < K := mul_pos two_pos (add_pos one_pos (one_div_pos.2 ha'))
  have hinv : ∀ e ∈ Metric.ball c ρ', ∀ ω : Fin d → ℝ, (e.ofLp 0 + nsq ω)⁻¹ ≤ K * Partials19b.wEnv 2 ω := fun e he ω =>
    (inv_anti₀ (by linarith [nsq_nonneg ω]) (by linarith [hlo e he])).trans (inv_le_wEnv_two ha' ω)
  have hB : (0 : ℝ) ≤ |β₀| + 1 := by positivity
  refine
    { isOpen := Metric.isOpen_ball
      convex := convex_ball _ _
      H_compact := isCompact_closedBall _ _
      H_sub := hsub
      η0_mem := hη0
      γ'_gt := by
        have : (d : ℝ) ≤ 3 := by exact_mod_cast hd3
        linarith
      CN_nonneg := by positivity
      C2 := fun ω => ?_
      hasDeriv_L := fun x _ e he ω => hasFDerivAt_aux x.1 x.2.2 ω (hpos e he)
      hasDeriv_pd := fun x _ e he v ω => by
        simp_rw [pd_nL]; exact hasFDerivAt_aux v.1 v.2.2 ω (hpos e he)
      bd_L := fun x hx e he ω => ?_
      bd_tau := fun x _ e he ω => ?_
      bd_th := fun x _ e he j => j.elim0
      bd_be := fun x _ e he ω => ?_
      E := fun e he => nassE (hpos e (hsub he)) hβ
      F := fun e he => nassF (hpos e (hsub he)) τ₀ β₀
      logScale := fun e _ x ω => nL_logScale e x ω }
  · have h1 : ContDiff ℝ 2 (fun z : Jet 0 × P3Vec 1 => proj0 z.2 + nsq ω) :=
      (proj0.contDiff.comp contDiff_snd).add contDiff_const
    have hp : ∀ z ∈ nU β₀ ×ˢ Metric.ball c ρ', proj0 z.2 + nsq ω ≠ 0 := fun z hz => by
      show z.2.ofLp 0 + nsq ω ≠ 0; linarith [nsq_nonneg ω, hpos z.2 hz.2]
    exact (contDiff_fst.fst.contDiffOn.sub (contDiff_fst.snd.snd.contDiffOn.mul (h1.contDiffOn.log hp)))
  · refine (norm_smul_proj0_le _).trans ?_
    have hp : 0 < e.ofLp 0 + nsq ω := by linarith [nsq_nonneg ω, hpos e he]
    rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 hp), mul_assoc]
    exact mul_le_mul (nU_b hx) (hinv e he ω) (inv_nonneg.2 hp.le) hB
  · refine (norm_smul_proj0_le _).trans ?_
    simp [eTau]; exact mul_nonneg (mul_nonneg hB hK0.le) (Partials19b.wEnv_nonneg 2 ω)
  · refine (norm_smul_proj0_le _).trans ?_
    have hp : 0 < e.ofLp 0 + nsq ω := by linarith [nsq_nonneg ω, hpos e he]
    simp only [eBe]
    rw [abs_mul, abs_neg, abs_one, one_mul, abs_of_pos (inv_pos.2 hp), mul_assoc]
    have := hinv e he ω
    have : 0 ≤ K * Partials19b.wEnv 2 ω := mul_nonneg hK0.le (Partials19b.wEnv_nonneg 2 ω)
    have := abs_nonneg β₀
    nlinarith


/-! ### The centred scores and Assumption G at `a* ∈ H` -/

open MLEJets.Bridge.MaternInfoS

/-- The coordinates `τ^c, β` of `p = 0` inside the coordinates `τ^c, a, β` of `thm:gammaS`. -/
def emb : Fin 2 → Fin 3 := ![0, 2]

lemma emb_mem (a : Fin 2) : emb a ∈ ({0, 2} : Set (Fin 3)) := by
  fin_cases a <;> simp [emb]

/-! ### Domination with `‖w‖^{-1/4}` (all `d ≥ 1`; the library's `‖w‖^{-1/2}` needs `d ≥ 2`) -/

lemma abs_log_rhoE_zero_le' {w : Fin d → ℝ} (hw : ‖w‖ ≤ π) (hw0 : w ≠ 0) :
    |Real.log (rhoE w 0)| ≤ Real.log (d * π ^ 2 + 1) + 8 * ‖w‖ ^ (-(1 / 4 : ℝ)) := by
  have hρ0 := rhoE_pos hw hw0 0
  have hup := rhoE_zero_le_const hw
  have hlo := norm_sq_le_rhoE_zero w
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hL : 0 ≤ Real.log (d * π ^ 2 + 1) := Real.log_nonneg (by have := pi_pos; nlinarith [sq_nonneg π])
  have hr : 0 ≤ 8 * ‖w‖ ^ (-(1 / 4 : ℝ)) := by positivity
  by_cases h1 : 1 ≤ rhoE w 0
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have := Real.log_le_log hρ0 (by linarith : rhoE w 0 ≤ d * π ^ 2 + 1)
    linarith
  · push Not at h1
    rw [abs_of_neg (Real.log_neg hρ0 h1), ← Real.log_inv]
    have h4 := Real.log_le_rpow_div (inv_pos.2 hρ0).le (by norm_num : (0:ℝ) < 1 / 8)
    have e : (rhoE w 0)⁻¹ ^ (1 / 8 : ℝ) = rhoE w 0 ^ (-(1 / 8 : ℝ)) := by
      rw [Real.inv_rpow hρ0.le, Real.rpow_neg hρ0.le]
    have h5 : rhoE w 0 ^ (-(1 / 8 : ℝ)) ≤ ‖w‖ ^ (-(1 / 4 : ℝ)) := by
      calc rhoE w 0 ^ (-(1 / 8 : ℝ)) ≤ (‖w‖ ^ 2) ^ (-(1 / 8 : ℝ)) :=
            rpow_le_rpow_of_nonpos (by positivity) hlo (by norm_num)
        _ = ‖w‖ ^ (-(1 / 4 : ℝ)) := by
            rw [← rpow_natCast, ← rpow_mul hn.le]; norm_num
    rw [e] at h4
    have : (rhoE w 0 ^ (-(1 / 8 : ℝ))) / (1 / 8) = 8 * rhoE w 0 ^ (-(1 / 8 : ℝ)) := by ring
    linarith

/-- `Λ_h(w/h) ≤ a + 8‖w‖^{-1/4}` on `[-π,π]^d∖{0}`, `0 < h ≤ 1`. -/
lemma lamEnv_inv_smul_le' {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) {w : Fin d → ℝ} (hw : ‖w‖ ≤ π) (hw0 : w ≠ 0) :
    lamEnv h (h⁻¹ • w) ≤ (1 + Real.log (2 + d * π ^ 2) + Real.log (d * π ^ 2 + 1)) +
      8 * ‖w‖ ^ (-(1 / 4 : ℝ)) := by
  have hρ0 := rhoE_pos hw hw0 0
  have hρc := rhoE_zero_le_const hw
  have hlog := abs_log_rhoE_zero_le' hw hw0
  have he : Partials19b.eNorm w = √(rhoE w 0) := by rw [Partials19b.eNorm, nsq_eq_rhoE]
  have hep : 0 < Partials19b.eNorm w := by rw [he]; exact Real.sqrt_pos.2 hρ0
  have hsq : Partials19b.eNorm w ^ 2 = rhoE w 0 := by rw [← nsq_eq_rhoE, eNorm_sq]
  have harg : h * (1 + Partials19b.eNorm (h⁻¹ • w)) = h + Partials19b.eNorm w := by
    rw [eNorm_inv_smul h0]; field_simp
  have hB : 0 ≤ Real.log (2 + d * π ^ 2) := Real.log_nonneg (by have := pi_pos; nlinarith [sq_nonneg π])
  have hab : |Real.log (h + Partials19b.eNorm w)| ≤ Real.log (2 + d * π ^ 2) + |Real.log (rhoE w 0)| := by
    have hpos : 0 < h + Partials19b.eNorm w := by linarith
    by_cases hc : 1 ≤ h + Partials19b.eNorm w
    · rw [abs_of_nonneg (Real.log_nonneg hc)]
      have : h + Partials19b.eNorm w ≤ 2 + d * π ^ 2 := by nlinarith [sq_nonneg (Partials19b.eNorm w - 1)]
      have := Real.log_le_log hpos this
      linarith [abs_nonneg (Real.log (rhoE w 0))]
    · push Not at hc
      rw [abs_of_neg (Real.log_neg hpos hc)]
      have h2 : Real.log (Partials19b.eNorm w) ≤ Real.log (h + Partials19b.eNorm w) :=
        Real.log_le_log hep (by linarith)
      have h3 : Real.log (Partials19b.eNorm w) = Real.log (rhoE w 0) / 2 := by rw [he, Real.log_sqrt hρ0.le]
      have h4 : Real.log (rhoE w 0) < 0 := by
        have : Partials19b.eNorm w < 1 := by linarith
        have : rhoE w 0 < 1 := by rw [← hsq]; nlinarith
        exact Real.log_neg hρ0 this
      rw [abs_of_neg h4]; linarith
  unfold lamEnv; rw [harg]; linarith

lemma integrable_domFun_sq' (hd : 1 ≤ d) (a : ℝ) :
    Integrable (fun w : Fin d → ℝ => (a + 8 * ‖w‖ ^ (-(1 / 4 : ℝ))) ^ 2) (μc d) := by
  have hd0 : 0 < d := by omega
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have i1 := integrable_norm_rpow_cell hd0 (s := 1 / 2) (by linarith)
  have hmeas : Measurable fun w : Fin d → ℝ => (a + 8 * ‖w‖ ^ (-(1 / 4 : ℝ))) ^ 2 := by fun_prop
  refine Integrable.mono' (((integrable_const (a ^ 2)).add (i1.const_mul 64)).const_mul 2)
    hmeas.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hx : (‖w‖ ^ (-(1 / 4 : ℝ))) ^ 2 = ‖w‖ ^ (-(1 / 2 : ℝ)) := by
    rw [← rpow_natCast, ← rpow_mul (norm_nonneg _)]; norm_num
  have := sq_nonneg (a - 8 * ‖w‖ ^ (-(1 / 4 : ℝ)))
  simp only [Pi.add_apply]
  nlinarith [hx]

/-- **`GammaSInputs` for the coordinates `τ^c, β` in every dimension `d ≥ 1`** (the library's
`gammaSInputs_concrete` needs `d ≥ 2` for them). -/
theorem gammaSInputs_tb {Dv a₀ β₀ : ℝ} (hd : 1 ≤ d) (hDv : 0 < Dv) (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀)
    {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hh : Tendsto hs atTop (𝓝[>] 0)) :
    GammaSInputs d a₀ β₀ hs (fun n => Jh d Dv a₀ β₀ (hs n)) {0, 2} := by
  have hd0 : 0 < d := by omega
  obtain ⟨K, hK, hK2⟩ := abs_gSymb_two_le hβ ha (d := d)
  set L := Real.log (d * π ^ 2 + 1)
  have hL : 0 ≤ L := Real.log_nonneg (by have := pi_pos; nlinarith [sq_nonneg π])
  set a := 1 + K + L
  have hev : ∀ᶠ n in atTop, 0 < hs n ∧ hs n ≤ 1 := by
    have h2 : ∀ᶠ n in atTop, hs n < 1 :=
      (tendsto_nhdsWithin_iff.1 hh).1.eventually (gt_mem_nhds one_pos)
    filter_upwards [h2] with n b using ⟨hpos n, b.le⟩
  refine ⟨Jh_scale hd0 hDv hβ ha hpos, fun i _ => Eventually.of_forall fun n => gSymb_aestronglyMeasurable hd0 hβ ha _ i,
    ⟨fun w => a + 8 * ‖w‖ ^ (-(1 / 4 : ℝ)), integrable_domFun_sq' hd a, ?_⟩,
    fun c _ h => gLim_indep hd0 hβ c h⟩
  intro i hi
  filter_upwards [hev] with n hn
  obtain ⟨hn0, hn1⟩ := hn
  filter_upwards [ae_cell_ne_zero hd0] with w hw'
  obtain ⟨-, hw, hw0⟩ := hw'
  have p1 : 0 ≤ 8 * ‖w‖ ^ (-(1 / 4 : ℝ)) := by positivity
  have hlog := abs_log_rhoE_zero_le' hw hw0
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl
  · simp only [gSymb, Matrix.cons_val_zero, abs_one]
    simp only [a]; linarith
  · have := hK2 (hs n) hn0 hn1 w hw hw0
    simp only [a]; linarith

/-- **Growth for `β`** in every dimension `d ≥ 1` (`growth_b` needs `d ≥ 2`). -/
theorem growth_b' {Dv a₀ β₀ : ℝ} (hd : 1 ≤ d) (hDv : 0 < Dv) (hβ : (d : ℝ) < 2 * β₀) (ha : 0 < a₀) :
    ∃ C, ∀ᶠ h in 𝓝[>] (0 : ℝ), IntegrableOn (fun ω => lamEnv h ω ^ 2) (cellH d h) ∧
      ∫ ω in cellH d h, lamEnv h ω ^ 2 ≤ C * Jh d Dv a₀ β₀ h 2 2 := by
  have hd0 : 0 < d := by omega
  have hL := (gammaS_b_gram hd0 hβ ha.le seq_inv_tendsto (gammaSInputs_tb hd hDv hβ ha.le seq_inv_pos
    seq_inv_tendsto)).1 2 (by simp)
  set Lβ := ∫ w, gLim (d := d) β₀ w 2 ^ 2 ∂μc d
  obtain ⟨K, hK, hK2⟩ := abs_gSymb_two_le hβ ha.le (d := d)
  set L := Real.log (d * π ^ 2 + 1)
  have hL0 : 0 ≤ L := Real.log_nonneg (by have := pi_pos; nlinarith [sq_nonneg π])
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h ≤ 1 :=
    Filter.mem_of_superset (Ioc_mem_nhdsGT one_pos) fun h hh => ⟨hh.1, hh.2⟩
  have hT : Tendsto (fun h => ∫ w, gSymb a₀ β₀ h w 2 * gSymb a₀ β₀ h w 2 ∂μc d) (𝓝[>] 0)
      (𝓝 (∫ w, gLim (d := d) β₀ w 2 * gLim β₀ w 2 ∂μc d)) := by
    have hlim : ∀ᵐ w ∂μc d, Tendsto (fun h => gSymb a₀ β₀ h w 2) (𝓝[>] 0) (𝓝 (gLim β₀ w 2)) := by
      filter_upwards [ae_cell_ne_zero hd0] with w hw'
      exact (gammaS_b_limits hβ ha.le hw'.2.1 hw'.2.2).1
    have hdom : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ w ∂μc d,
        |gSymb a₀ β₀ h w 2| ≤ (1 + K + L) + 8 * ‖w‖ ^ (-(1 / 4 : ℝ)) := by
      filter_upwards [hev] with h hh
      filter_upwards [ae_cell_ne_zero hd0] with w hw'
      have := hK2 h hh.1 hh.2 w hw'.2.1 hw'.2.2
      have := abs_log_rhoE_zero_le' hw'.2.1 hw'.2.2
      linarith
    exact tendsto_integral_mul_of_dominated (Eventually.of_forall fun h => gSymb_aestronglyMeasurable hd0 hβ ha.le h 2)
      (Eventually.of_forall fun h => gSymb_aestronglyMeasurable hd0 hβ ha.le h 2) hlim hlim hdom hdom
      (integrable_domFun_sq' hd _)
  have hLeq : ∫ w, gLim (d := d) β₀ w 2 * gLim β₀ w 2 ∂μc d = Lβ := by
    simp only [Lβ, sq]
  rw [hLeq] at hT
  have hbig : ∀ᶠ h in 𝓝[>] (0 : ℝ), Lβ / 2 < ∫ w, gSymb a₀ β₀ h w 2 * gSymb a₀ β₀ h w 2 ∂μc d :=
    hT.eventually (Ioi_mem_nhds (half_lt_self hL))
  set a := 1 + Real.log (2 + d * π ^ 2) + Real.log (d * π ^ 2 + 1)
  set Q := ∫ w, (a + 8 * ‖w‖ ^ (-(1 / 4 : ℝ))) ^ 2 ∂μc d
  have hQ : 0 ≤ Q := integral_nonneg fun w => sq_nonneg _
  set cD := Dv / (2 * (2 * π) ^ d)
  have hcD : 0 < cD := by have := pi_pos; positivity
  refine ⟨2 * Q / (cD * Lβ), ?_⟩
  filter_upwards [hev, hbig] with h hh hJ
  obtain ⟨h0, h1⟩ := hh
  refine ⟨((continuous_lamEnv h0).pow 2).continuousOn.integrableOn_compact isCompact_Icc, ?_⟩
  rw [integral_cellH h0]
  have hle : ∫ w, lamEnv h (h⁻¹ • w) ^ 2 ∂μc d ≤ Q := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun w => sq_nonneg _)
      (integrable_domFun_sq' hd _) ?_
    filter_upwards [ae_cell_ne_zero hd0] with w hw'
    have h1' := lamEnv_inv_smul_le' h0 h1 hw'.2.1 hw'.2.2
    have h0' : 0 ≤ lamEnv h (h⁻¹ • w) := by unfold lamEnv; positivity
    exact pow_le_pow_left₀ h0' h1' 2
  rw [Jh_eq hd0 hβ ha.le h0]
  simp only [scl, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_one]
  have hhd : 0 < (h ^ d)⁻¹ := by positivity
  calc (h ^ d)⁻¹ * ∫ w, lamEnv h (h⁻¹ • w) ^ 2 ∂μc d ≤ (h ^ d)⁻¹ * Q := mul_le_mul_of_nonneg_left hle hhd.le
    _ = 2 * Q / (cD * Lβ) * (cD * (h ^ d)⁻¹ * (Lβ / 2)) := by field_simp
    _ ≤ 2 * Q / (cD * Lβ) * (cD * (h ^ d)⁻¹ * ∫ w, gSymb a₀ β₀ h w 2 * gSymb a₀ β₀ h w 2 ∂μc d) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ.le (by positivity)) (by positivity)

/-- The growth part of Assumption G for the coordinates `τ^c, β` (envelopes `1`, `Λ_h`), any `d ≥ 1`. -/
theorem growth_tb {Dv a₀ β₀ : ℝ} (hd : 1 ≤ d) (hDv : 0 < Dv) (hβ : (d : ℝ) < 2 * β₀) (ha : 0 < a₀) :
    ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a : Fin 2,
      IntegrableOn (fun ω => matEnv h ω (emb a) ^ 2) (cellH d h) ∧
      ∫ ω in cellH d h, matEnv h ω (emb a) ^ 2 ≤ C * Jh d Dv a₀ β₀ h (emb a) (emb a) := by
  obtain ⟨Cb, hCb⟩ := growth_b' hd hDv hβ ha
  set cD := Dv / (2 * (2 * π) ^ d)
  have hcD : 0 < cD := by have := pi_pos; positivity
  refine ⟨1 / cD + |Cb|, ?_⟩
  filter_upwards [hCb, Ioc_mem_nhdsGT one_pos] with h hb hh
  have hJ := Jh_diag_nonneg (d := d) Dv a₀ β₀ h hDv
  intro a
  fin_cases a
  · refine ⟨continuous_const.continuousOn.integrableOn_compact isCompact_Icc, ?_⟩
    simp only [emb, matEnv, Fin.zero_eta, Matrix.cons_val_zero, one_pow]
    have e : Jh d Dv a₀ β₀ h 0 0 = cD * ∫ _ω in cellH d h, (1 : ℝ) := by
      simp [Jh, sSymb, cD]
    have := hJ 0
    rw [e] at this ⊢
    have hI : 0 ≤ ∫ _ω in cellH d h, (1 : ℝ) := integral_nonneg fun _ => zero_le_one
    have : 0 ≤ |Cb| * (cD * ∫ _ω in cellH d h, (1 : ℝ)) := by positivity
    calc ∫ _ω in cellH d h, (1 : ℝ) = 1 / cD * (cD * ∫ _ω in cellH d h, (1 : ℝ)) := by field_simp
      _ ≤ _ := by nlinarith
  · obtain ⟨hi, hb'⟩ := hb
    refine ⟨hi, ?_⟩
    simp only [emb, matEnv, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have := mul_le_mul_of_nonneg_right (le_abs_self Cb) (hJ 2)
    have := hJ 2
    have : 0 ≤ 1 / cD * Jh d Dv a₀ β₀ h 2 2 := by positivity
    nlinarith

lemma nL_differentiableAt (e : P3Vec 1) (x : Jet 0) (ω : Fin d → ℝ) :
    DifferentiableAt ℝ (fun y => nL (d := d) e y ω) x :=
  ((contDiff_nL e ω (n := 1)).differentiable one_ne_zero).differentiableAt

/-- **The centred folded scores of the `(τ, β)` Matérn jet at the nuisance `a`** are the symbols
`sSymb a β₀ h · 0`, `sSymb a β₀ h · 2` of `thm:gammaS`. -/
theorem centSym_nL {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) {h : ℝ} (hh : 0 < h)
    (a : Fin 2) (ω : Fin d → ℝ) :
    centSym (nL (d := d) e) (nX0 τ₀ β₀) h a ω = sSymb (e.ofLp 0) β₀ h ω (emb a) := by
  set a₀ := e.ofLp 0
  have hdiff := fun η => nL_differentiableAt (d := d) e (nX0 τ₀ β₀) η
  have hLS : ∀ x ω, nL (d := d) e x ω = x.1 + nL e (0, x.2) ω := nL_logScale e
  have hE := Real.exp_pos τ₀
  have h1s : ∀ η : Fin d → ℝ, Real.exp (nL e (nX0 τ₀ β₀) η) = Real.exp τ₀ * (a₀ + nsq η) ^ (-β₀) :=
    fun η => (matL_scores τ₀ a₀ β₀ ha η).1
  have hβs : ∀ η : Fin d → ℝ, Real.exp (nL e (nX0 τ₀ β₀) η) * pd (nL e) (nX0 τ₀ β₀) eBe η =
      Real.exp τ₀ * ((a₀ + nsq η) ^ (-β₀) * -Real.log (a₀ + nsq η)) := fun η => by
    rw [h1s, pd_nL]; simp [eBe, a₀]; ring
  set S0 := ∑' q : Fin d → ℤ, (a₀ + rhoH h ω q) ^ (-β₀) with hS0
  have hS0pos : 0 < S0 := tsum_rpow_rhoH_pos ha hβ hh ω
  have hden : foldSum h (fun η => Real.exp (nL e (nX0 τ₀ β₀) η)) ω = Real.exp τ₀ * S0 := by
    unfold foldSum
    simp_rw [h1s, nsq_fold]
    rw [tsum_mul_left]
  unfold centSym
  rw [hden]
  fin_cases a
  · show foldSum h (fun η => Real.exp (nL e (nX0 τ₀ β₀) η) *
      pd (nL e) (nX0 τ₀ β₀) (centLin h (EuclideanSpace.single (0 : Fin (0 + 2)) 1)) η) ω / _ = sSymb a₀ β₀ h ω 0
    simp_rw [pd_centLin_tau (hdiff _) hLS, mul_one]
    rw [hden, div_self (by positivity)]; simp [sSymb]
  · show foldSum h (fun η => Real.exp (nL e (nX0 τ₀ β₀) η) *
      pd (nL e) (nX0 τ₀ β₀) (centLin h (EuclideanSpace.single (Fin.succ (Fin.last 0)) 1)) η) ω /
        _ = sSymb a₀ β₀ h ω 2
    simp_rw [pd_centLin_beta (hdiff _) hLS, mul_add]
    unfold foldSum
    have hs1 := (summable_rpow_log_fold (h := h) ha hβ hh ω).mul_left (-Real.exp τ₀)
    have hs2 := (summable_rpow_fold (h := h) ha hβ hh ω).mul_left (Real.exp τ₀ * (2 * Real.log (1 / h)))
    simp_rw [hβs, h1s]
    rw [Summable.tsum_add (by convert hs1 using 1; funext q; ring) (by convert hs2 using 1; funext q; ring)]
    simp_rw [nsq_fold]
    rw [tsum_mul_left, show (fun q => Real.exp τ₀ * (a₀ + rhoH h ω q) ^ (-β₀) * (2 * Real.log (1 / h))) =
      fun q => (Real.exp τ₀ * (2 * Real.log (1 / h))) * (a₀ + rhoH h ω q) ^ (-β₀) by funext q; ring,
      tsum_mul_left]
    simp only [sSymb, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← hS0]
    field_simp

/-- `J_h` of `thm:infoS` at `a` is the `{τ, β}` block of `Jh`. -/
theorem p3JmatS_nL {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) {h : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) (V : ℝ) (n : ℕ) (a b : Fin 2) :
    p3JmatS h (fun n a => centSym (nL (d := d) e) (nX0 τ₀ β₀) (h n) a) (V / (2 * π) ^ d) n a b =
      Jh d V (e.ofLp 0) β₀ (h n) (emb a) (emb b) := by
  simp only [p3JmatS, Jh, Matrix.of_apply, gridCube_zero_eq_cellH]
  simp_rw [centSym_nL ha hβ (hh n)]
  ring

lemma centJ_nL {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) {h : ℝ} (hh : 0 < h)
    (V : ℝ) (a : Fin 2) :
    V / (2 * π) ^ d / 2 * ∫ ω in gridCube (d := d) h 0,
      centSym (nL (d := d) e) (nX0 τ₀ β₀) h a ω * centSym (nL (d := d) e) (nX0 τ₀ β₀) h a ω =
        Jh d V (e.ofLp 0) β₀ h (emb a) (emb a) := by
  simp only [Jh, Matrix.of_apply, gridCube_zero_eq_cellH]
  simp_rw [centSym_nL ha hβ hh]
  ring

lemma centEnv_emb (h : ℝ) (a : Fin 2) (ω : Fin d → ℝ) :
    centEnv (p := 0) γ0 h a ω = centEnv (p := 1) (fun _ => (2 : ℝ)) h (emb a) ω := by
  fin_cases a
  · rfl
  · exact (centEnv_beta γ0 h ω).trans (centEnv_beta (p := 1) _ h ω).symm

/-- The growth part of Assumption G in the form of `thm:infoS`, for small `h` (`1 ≤ d`). -/
theorem nhG_small (hd : 1 ≤ d) {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ Dv : ℝ} (hβ : (d : ℝ) < 2 * β₀)
    (hDv : 0 < Dv) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, ∀ h : ℝ, 0 < h → h < h₀ → ∀ a : Fin 2,
      ∫ ω in gridCube (d := d) h 0, centEnv γ0 h a ω ^ 2 ≤
        C * (Dv / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) h 0, centSym (nL (d := d) e) (nX0 τ₀ β₀) h a ω *
            centSym (nL (d := d) e) (nX0 τ₀ β₀) h a ω) := by
  obtain ⟨C, hC⟩ := growth_tb (d := d) hd hDv hβ ha
  obtain ⟨h₀, hh₀, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hC
  refine ⟨h₀, hh₀, (1 + d) ^ 2 * C, fun h hh hlt a => ?_⟩
  obtain ⟨hint, hle⟩ := hsub ⟨hh, hlt⟩ a
  rw [centJ_nL ha hβ hh, gridCube_zero_eq_cellH]
  have hcont : Continuous fun ω => centEnv (d := d) (p := 1) (fun _ => (2 : ℝ)) h (emb a) ω ^ 2 :=
    (continuous_centEnv hh _).pow 2
  simp_rw [centEnv_emb]
  calc ∫ ω in cellH d h, centEnv (p := 1) (fun _ => (2 : ℝ)) h (emb a) ω ^ 2
      ≤ ∫ ω in cellH d h, (1 + d) ^ 2 * matEnv h ω (emb a) ^ 2 :=
        setIntegral_mono_on (hcont.continuousOn.integrableOn_compact isCompact_Icc) (hint.const_mul _)
          measurableSet_Icc fun ω hω => centEnv_sq_le_matEnv_sq (by omega) hh hω _
    _ = (1 + d) ^ 2 * ∫ ω in cellH d h, matEnv h ω (emb a) ^ 2 := integral_const_mul _ _
    _ ≤ (1 + d) ^ 2 * (C * Jh d Dv (e.ofLp 0) β₀ h (emb a) (emb a)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by ring

/-- **`s_β < 0` on the corner cube `[π/(2h), π/h]^d`**, any `d ≥ 1` (the `d ≥ 4` version is `sSymb_two_neg`):
`|ω|² ≥ π²/(4h²) > h⁻²`. -/
lemma sSymb_two_neg' (hd : 1 ≤ d) {a₀ β₀ h : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀) (hh : 0 < h)
    {ω : Fin d → ℝ} (hω : ω ∈ Set.Icc (fun _ => π / (2 * h)) (fun _ => π / h)) :
    sSymb a₀ β₀ h ω 2 < 0 := by
  have hp := pi_pos
  have hcell : ω ∈ cellH d h := by
    refine ⟨fun i => ?_, fun i => hω.2 i⟩
    have := hω.1 i
    have : -π / h ≤ π / (2 * h) := by
      rw [neg_div]; exact (neg_nonpos.2 (by positivity)).trans (by positivity)
    simp only; linarith
  have hr : ∀ q, 0 ≤ rhoH h ω q := fun q => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hn0 : 0 ≤ nsq ω := Finset.sum_nonneg fun i _ => sq_nonneg _
  have s1 := summable_rpow_rhoH ha hβ hh ω
  have s2 : Summable fun q : Fin d → ℤ => (a₀ + rhoH h ω q) ^ (-β₀) * (-Real.log (a₀ + rhoH h ω q)) := by
    have := (summable_rpow_log_fold ha hβ hh ω).neg
    simpa only [nsq_fold, mul_neg] using this
  have hden := tsum_rpow_rhoH_pos ha hβ hh ω
  have hnum : ∑' q, (a₀ + rhoH h ω q) ^ (-β₀) * (-Real.log (a₀ + rhoH h ω q)) ≤
      -Real.log (a₀ + nsq ω) * ∑' q, (a₀ + rhoH h ω q) ^ (-β₀) := by
    rw [← tsum_mul_left]
    refine s2.tsum_le_tsum (fun q => ?_) (s1.mul_left _)
    have := hr q
    rw [mul_comm (-Real.log (a₀ + nsq ω))]
    refine mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log (by positivity) ?_)) (by positivity)
    linarith [rhoH_ge_nsq hh hcell q]
  have hq : (∑' q, (a₀ + rhoH h ω q) ^ (-β₀) * (-Real.log (a₀ + rhoH h ω q))) /
      ∑' q, (a₀ + rhoH h ω q) ^ (-β₀) ≤ -Real.log (a₀ + nsq ω) := (div_le_iff₀ hden).2 hnum
  have hsq : (1 / h) ^ 2 < a₀ + nsq ω := by
    have i0 : Fin d := ⟨0, hd⟩
    have h1 : (π / (2 * h)) ^ 2 ≤ ω i0 ^ 2 := pow_le_pow_left₀ (by positivity) (hω.1 i0) 2
    have h2 : ω i0 ^ 2 ≤ nsq ω := by
      unfold nsq
      exact Finset.single_le_sum (f := fun i => ω i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i0)
    have hpi : (1 / h) ^ 2 < (π / (2 * h)) ^ 2 := by
      rw [show (π / (2 * h)) ^ 2 = (π / 2) ^ 2 * (1 / h) ^ 2 by field_simp]
      have : 1 < (π / 2) ^ 2 := by nlinarith [pi_gt_three]
      have : 0 < (1 / h) ^ 2 := by positivity
      nlinarith
    linarith
  have hlog : 2 * Real.log (1 / h) < Real.log (a₀ + nsq ω) := by
    rw [show (2 : ℝ) * Real.log (1 / h) = Real.log ((1 / h) ^ 2) by rw [Real.log_pow]; norm_num]
    exact Real.log_lt_log (by positivity) hsq
  simp only [sSymb, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  linarith

/-- **`∫_{C_h} s_a² > 0` for `a = τ^c, β` and every `h ∈ (0, 1]`** (`d ≥ 1`). -/
theorem integral_centSym_sq_pos_nL (hd : 1 ≤ d) {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ : ℝ}
    (hβ : (d : ℝ) < 2 * β₀) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (a : Fin 2) :
    0 < ∫ ω in gridCube (d := d) h 0, centSym (nL (d := d) e) (nX0 τ₀ β₀) h a ω *
      centSym (nL (d := d) e) (nX0 τ₀ β₀) h a ω := by
  set s := centSym (nL (d := d) e) (nX0 τ₀ β₀) h a with hs
  obtain ⟨K, hK, hb⟩ := centSym_bounds (nassE (τ₀ := τ₀) ha hβ) (nassF ha τ₀ β₀) (nU_isOpen β₀)
    (nX0_mem τ₀ β₀) (nL_logScale e)
  have hm : Measurable s := measurable_centSym (nassF ha τ₀ β₀) (nU_isOpen β₀) (nX0_mem τ₀ β₀) h a
  have hint : IntegrableOn (fun ω => s ω * s ω) (gridCube (d := d) h 0) := by
    refine Integrable.mono' (integrableOn_gridCube (((continuous_centEnv (d := d) (p := 0)
      (γ := γ0) hh a).pow 2).const_mul (K ^ 2)) _ _) (hm.mul hm).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul_self, ← _root_.sq]
    have h1 := (hb h hh hh1 a ω).1
    have : s ω ^ 2 ≤ (K * centEnv γ0 h a ω) ^ 2 :=
      sq_le_sq.2 (h1.trans (le_abs_self _))
    rw [mul_pow] at this
    exact this
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun ω => mul_self_nonneg _) hint]
  have hp := pi_pos
  have hR : Set.Icc (fun _ : Fin d => π / (2 * h)) (fun _ => π / h) ⊆
      Function.support (fun ω => s ω * s ω) ∩ gridCube (d := d) h 0 := by
    intro ω hω
    have hcell : ω ∈ cellH d h := by
      refine ⟨fun i => ?_, fun i => hω.2 i⟩
      have := hω.1 i
      have : -π / h ≤ π / (2 * h) := by
        rw [neg_div]; exact (neg_nonpos.2 (by positivity)).trans (by positivity)
      simp only; linarith
    refine ⟨?_, by rw [gridCube_zero_eq_cellH]; exact hcell⟩
    rw [Function.mem_support, hs, centSym_nL ha hβ hh]
    refine mul_self_ne_zero.2 ?_
    fin_cases a
    · simp [sSymb, emb]
    · exact (sSymb_two_neg' hd ha hβ hh hω).ne
  refine lt_of_lt_of_le ?_ (measure_mono hR)
  rw [Real.volume_Icc_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  rw [Ne, ENNReal.ofReal_eq_zero, not_le, sub_pos]
  exact div_lt_div_of_pos_left hp hh (by linarith)

/-- **The growth input `hG` at `a`** along any spacings `0 < h_n ≤ 1`, `h_n → 0` (`1 ≤ d`). -/
theorem nhG_seq (hd : 1 ≤ d) {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀)
    {Dd : Set EE} (hDd0 : 0 < (volume (closure Dd)).toReal) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0)) :
    ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ0 (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (nL (d := d) e) (nX0 τ₀ β₀) (h n) a ω *
          centSym (nL (d := d) e) (nX0 τ₀ β₀) (h n) a ω) := by
  obtain ⟨h₀, hh₀, C₀, hC₀⟩ := nhG_small hd ha (τ₀ := τ₀) hβ hDd0
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 htend).2 h₀ hh₀)
  set V := (volume (closure Dd)).toReal
  set En : ℕ → Fin 2 → ℝ := fun n a => ∫ ω in gridCube (d := d) (h n) 0, centEnv γ0 (h n) a ω ^ 2
  set Jn : ℕ → Fin 2 → ℝ := fun n a => V / (2 * π) ^ d / 2 *
    ∫ ω in gridCube (d := d) (h n) 0, centSym (nL (d := d) e) (nX0 τ₀ β₀) (h n) a ω *
      centSym (nL (d := d) e) (nX0 τ₀ β₀) (h n) a ω
  have hp := pi_pos
  have hJ : ∀ n a, 0 < Jn n a := fun n a =>
    mul_pos (by positivity) (integral_centSym_sq_pos_nL (by omega) ha hβ (hh n) (hh1 n) a)
  have hE : ∀ n a, 0 ≤ En n a := fun n a => integral_nonneg fun ω => sq_nonneg _
  have hr : ∀ n a, 0 ≤ En n a / Jn n a := fun n a => div_nonneg (hE n a) (hJ n a).le
  set S := ∑ n ∈ Finset.range N, ∑ a, En n a / Jn n a
  have hS : 0 ≤ S := Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun a _ => hr n a
  refine ⟨|C₀| + S, fun n a => ?_⟩
  show En n a ≤ (|C₀| + S) * Jn n a
  rcases lt_or_ge n N with hn | hn
  · have h1 : En n a / Jn n a ≤ S :=
      (Finset.single_le_sum (fun a _ => hr n a) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun n => ∑ a, En n a / Jn n a)
          (fun n _ => Finset.sum_nonneg fun a _ => hr n a) (Finset.mem_range.2 hn))
    have h2 : En n a = En n a / Jn n a * Jn n a := by field_simp [(hJ n a).ne']
    rw [h2]
    have := hJ n a
    nlinarith [abs_nonneg C₀]
  · have h1 : En n a ≤ C₀ * Jn n a := hC₀ (h n) (hh n) (hN n hn) a
    have h2 : 0 ≤ (|C₀| - C₀ + S) * Jn n a :=
      mul_nonneg (by linarith [le_abs_self C₀]) (hJ n a).le
    nlinarith

/-- **The limit `Γ` for `p = 0`**: the `{τ^c, β}` block of `gramLim`, the correlation matrix of `1, Λ₀` in
`L²([-π,π]^d)`. -/
noncomputable def gram2 (d : ℕ) (β₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => gramLim d β₀ (emb a) (emb b)

/-- `gram2` is positive definite (`1` and `Λ₀` are linearly independent, `gLim_indep`). -/
theorem gram2_posDef (hd : 1 ≤ d) {β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) : (gram2 d β₀).PosDef := by
  have H := gammaSInputs_tb (d := d) (Dv := 1) (a₀ := 1) hd one_pos hβ zero_le_one seq_inv_pos seq_inv_tendsto
  obtain ⟨-, hint, -⟩ := gammaS_b_gram (by omega) hβ zero_le_one seq_inv_tendsto H
  have hpd := corrMatrix_posDef (μ := μc d) (fun i w => gLim (d := d) β₀ w (emb i)) (fun _ => False)
    (fun i j _ _ => hint _ (emb_mem i) _ (emb_mem j)) (fun c _ hc => by
      have h3 := gLim_indep (by omega : 0 < d) hβ ![c 0, 0, c 1] (by
        filter_upwards [hc] with w hw
        simpa [Fin.sum_univ_succ, emb] using hw)
      ext i; fin_cases i
      · simpa using congr_fun h3 0
      · simpa using congr_fun h3 2)
  convert hpd using 1
  ext a b
  simp [gram2, gramLim]

/-- **The limit part of Assumption G at `a`** in the form of `thm:infoS` (`1 ≤ d`): `Δ_hJ_hΔ_h → gram2`. -/
theorem nhG2 (hd : 1 ≤ d) {e : P3Vec 1} (ha : 0 < e.ofLp 0) {τ₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀)
    {Dd : Set EE} (hDd0 : 0 < (volume (closure Dd)).toReal) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (htend : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => P3norm (fun a => centDelta Dd (nL (d := d) e) (nX0 τ₀ β₀) h n a)
      (p3JmatS h (fun n a => centSym (nL (d := d) e) (nX0 τ₀ β₀) (h n) a)
        ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 (gram2 d β₀)) := by
  have hT : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall hh⟩
  have H := gammaSInputs_tb (d := d) hd hDd0 hβ ha.le hh hT
  obtain ⟨-, -, hconv⟩ := gammaS_b_gram (by omega) hβ ha.le hT H
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  refine (hconv _ (emb_mem a) _ (emb_mem b)).congr fun n => ?_
  have hJ0 : ∀ c, 0 ≤ Jh d (volume (closure Dd)).toReal (e.ofLp 0) β₀ (h n) (emb c) (emb c) := fun c => by
    rw [← centJ_nL ha (τ₀ := τ₀) hβ (hh n)]
    exact mul_nonneg (by positivity) (integral_nonneg fun ω => mul_self_nonneg _)
  rw [P3norm_apply, p3JmatS_nL ha hβ hh]
  unfold centDelta
  rw [centJ_nL ha hβ (hh n), centJ_nL ha hβ (hh n), rpow_neg_half_eq (hJ0 a), rpow_neg_half_eq (hJ0 b)]
  simp [normd]

/-! ### `thm:grid`(c) for `1 ≤ d ≤ 3` -/

lemma pos_of_mem_H {c e : P3Vec 1} {ρ ρ' : ℝ} (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0)
    (he : e ∈ Metric.closedBall c ρ) : 0 < e.ofLp 0 := by
  have h1 := MaternGrid.abs_coord_sub_le e c
  rw [Metric.mem_closedBall, dist_eq_norm] at he
  have := (abs_le.1 (h1.trans he)).1
  linarith

lemma tendsto_zero_of_entries {q : ℕ} {X : ℕ → Matrix (Fin q) (Fin q) ℝ}
    (hX : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i j, |X n i j| ≤ ε) : Tendsto X atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hX (ε / 2) (by positivity)] with n hn
  have := hn i j
  calc dist (X n i j) ((0 : Matrix (Fin q) (Fin q) ℝ) i j) = |X n i j| := by simp
    _ < ε := by linarith

variable {τ₀ β₀ : ℝ} {c η0 ηs : P3Vec 1} {ρ ρ' : ℝ}

/-- **`thm:grid`(c)(b) for the Matérn model with the smoothness unknown, `1 ≤ d ≤ 3`** (the range `a = α²` a
nuisance, `cor:matern`(a) with `ν` unknown): the centred one-step estimator of `ϑ = (τ, β)` from a pilot
`ũ = O_P(1)` (the spectral moment estimator in the paper), with the exact or Whittle information at `(ϑ̃, a*)`,
`a* ∈ H`, is efficient under every true range `a ∈ H`: `T = Γₙ⁻¹Zₙ(a) + o_P(1)` and `T ⇒ N(0, gram2⁻¹)`.
Assumptions E–H and G at `a*` are derived (`nassHS`, `nhG_seq`, `nhG2`, `gram2_posDef`); kept: the design, the
pilot. -/
theorem maternNuis_onestep (hd : 1 ≤ d) (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀) (hρ : ρ < ρ')
    (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) (hηs : ηs ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (noise : Option (Fin (0 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (0 + 2) 1 (centNuisCov (nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
      (nX0_mem τ₀ β₀) N (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0).F ηs hηs) (by omega) hh hh1 hDd0
        (nhG_seq hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N) :
    let hH := nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0
    let hG := nhG_seq hd (pos_of_mem_H hρ hc hηs) (τ₀ := τ₀) hβ hDd0 hh hh1 htend
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let D := (centNuisCov hH (nU_isOpen β₀) (nU_convex β₀) (nX0_mem τ₀ β₀) N (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h)
      noise h m (centDelta_pos (hH.F ηs hηs) (by omega) hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let P := D.toModel A
    let Mw := centModel (hH.E ηs hηs) (hH.F ηs hηs) (nU_isOpen β₀) (nU_convex β₀) (nX0_mem τ₀ β₀)
      (hH.logScale ηs hηs) N ηs (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h)
      noise h m (centDelta_pos (hH.F ηs hηs) (by omega) hh hh1 hDd0 hG) hh hh1 hm
    ∀ (ut : ℕ → P.Ω → P3Vec (0 + 2)) (Ihat : ℕ → P.Ω → Matrix (Fin (0 + 2)) (Fin (0 + 2)) ℝ)
      (T : ℕ → P.Ω → P3Vec (0 + 2)),
      P3OP (P.QM P.η0) ut → D.IsStageStat ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => Mw.JwS cD n (ut n ω))) →
      P.IsOneStep ηs (centCalU (hH.E ηs hηs) (hH.F ηs hηs) (nU_isOpen β₀) (nU_convex β₀) (nX0_mem τ₀ β₀)
        (hH.logScale ηs hηs) N ηs (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h) noise h m
        (centDelta_pos (hH.F ηs hηs) (by omega) hh hh1 hDd0 hG) hh hh1 hm) ut Ihat T →
      ∀ η ∈ Metric.closedBall c ρ, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η)
          (ProbabilityTheory.multivariateGaussian 0 (gram2 d β₀)⁻¹)) :=
  P3_thm_onestepS_nuis_paper (nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
    (nX0_mem τ₀ β₀) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs
    (nhG_seq hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend)
    (nhG2 hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh htend) (gram2_posDef hd hβ) A

/-- **`thm:grid`(c)(a) for the Matérn model with the smoothness unknown, `1 ≤ d ≤ 3`** (range a nuisance): with
the norming `Δ_h = Δ_h(a*)` and the Whittle information `Ĩ_h(ϑ₀, a*)` (`Mw.JwS cD n 0`) at `a* ∈ H`,
`Δ_h{I_h(a) - Ĩ_h(ϑ₀,a*)}Δ_h → 0` for every `a ∈ H`, and `Δ_hĨ_h(ϑ₀,a*)Δ_h → gram2` (explicit). -/
theorem maternNuis_info (hd : 1 ≤ d) (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀) (hρ : ρ < ρ')
    (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) (hηs : ηs ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (noise : Option (Fin (0 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (0 + 2) 1 (centNuisCov (nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
      (nX0_mem τ₀ β₀) N (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0).F ηs hηs) (by omega) hh hh1 hDd0
        (nhG_seq hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N) :
    let hH := nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0
    let hG := nhG_seq hd (pos_of_mem_H hρ hc hηs) (τ₀ := τ₀) hβ hDd0 hh hh1 htend
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let D := (centNuisCov hH (nU_isOpen β₀) (nU_convex β₀) (nX0_mem τ₀ β₀) N (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h)
      noise h m (centDelta_pos (hH.F ηs hηs) (by omega) hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let P := D.toModel A
    let Mw := centModel (hH.E ηs hηs) (hH.F ηs hηs) (nU_isOpen β₀) (nU_convex β₀) (nX0_mem τ₀ β₀)
      (hH.logScale ηs hηs) N ηs (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h)
      noise h m (centDelta_pos (hH.F ηs hηs) (by omega) hh hh1 hDd0 hG) hh hh1 hm
    Tendsto (fun n => P3norm (P.Δ n) (Mw.JwS cD n 0)) atTop (𝓝 (gram2 d β₀)) ∧
    ∀ η ∈ Metric.closedBall c ρ,
      Tendsto (fun n => P3norm (P.Δ n) (P.Info n 0 η - Mw.JwS cD n 0)) atTop (𝓝 0) := by
  intro hH hG cD D P Mw
  obtain ⟨hΓ0, -, -, hJw, -, hcondH⟩ := centNuisS_ingredients (nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0)
    (nU_isOpen β₀) (nU_convex β₀) (nX0_mem τ₀ β₀) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    hηs (nhG_seq hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend)
    (nhG2 hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh htend) (gram2_posDef hd hβ) A
  have hd0 : Tendsto (fun n => P3norm (P.Δ n) (Mw.JwS cD n 0) - P.Γn n P.η0) atTop (𝓝 0) :=
    tendsto_zero_of_entries fun ε hε => (hJw 0 ε hε).mono fun n hn i j => hn 0 (by simp) i j
  have hJ : Tendsto (fun n => P3norm (P.Δ n) (Mw.JwS cD n 0)) atTop (𝓝 (gram2 d β₀)) := by
    have := hd0.add hΓ0
    rw [show (0 : Matrix (Fin (0 + 2)) (Fin (0 + 2)) ℝ) + gram2 d β₀ = gram2 d β₀ from zero_add _] at this
    exact this.congr fun n => sub_add_cancel _ _
  refine ⟨hJ, fun η hη => ?_⟩
  obtain ⟨-, -, hΓη, -⟩ := hcondH η hη
  have := hΓη.sub hJ
  rw [show gram2 d β₀ - gram2 d β₀ = (0 : Matrix (Fin (0 + 2)) (Fin (0 + 2)) ℝ) from sub_self _] at this
  refine this.congr fun n => ?_
  rw [P3norm_sub]; rfl

end MLEJets.Bridge.MaternNuisD3

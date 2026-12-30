import MLEJets.Bridge.SemiAugDefs_56c

/-! # Derivatives of the augmented family -/

set_option autoImplicit false

set_option linter.unusedSectionVars false

noncomputable section

open Set Filter Topology

namespace MLEJets.SemiAug56c

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma w_pos (γ : ℝ) (ω : E) : 0 < w γ ω := Real.rpow_pos_of_pos (by positivity) _

lemma w_le_one {γ : ℝ} (hγ : 0 ≤ γ) (ω : E) : w γ ω ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)

lemma w_one (ω : E) : w 1 ω = (1 + ‖ω‖)⁻¹ := by rw [w, Real.rpow_neg_one]

lemma env_pos (k : JetKind) (ω : E) : 0 < k.env ω := by
  cases k
  · exact one_pos
  · exact w_pos _ _
  · exact one_pos

/-! ### `h_⋆` -/

namespace Deviation

variable {γ' : ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ} {ch Ch : ℝ} (H : Deviation γ' h ch Ch)
include H

/-- Lower bound of `1 + th_⋆` on `(-δ,1+δ)`. -/
def lo (_ : Deviation γ' h ch Ch) : ℝ := min 1 ch / 2
/-- Upper bound of `1 + th_⋆`. -/
def hi (_ : Deviation γ' h ch Ch) : ℝ := 1 + 2 * Ch
/-- The width `δ`. -/
def del (_ : Deviation γ' h ch Ch) : ℝ := min 1 (min 1 ch / (2 * Ch))

lemma lo_pos : 0 < H.lo := by have := H.ch_pos; unfold lo; positivity
lemma hi_pos : 0 < H.hi := by have := H.Ch_pos; unfold hi; positivity
lemma del_pos : 0 < H.del := by have := H.ch_pos; have := H.Ch_pos; unfold del; positivity

lemma abs_le_two {t : ℝ} (ht : t ∈ Ioo (-H.del) (1 + H.del)) : |t| ≤ 2 := by
  have : H.del ≤ 1 := min_le_left _ _
  rw [abs_le]; constructor <;> linarith [ht.1, ht.2]

lemma abs_le_Ch (hγ : 0 ≤ γ') (ω : E) : |h ω| ≤ Ch :=
  (H.abs_h_le ω).trans (by nlinarith [w_le_one hγ ω, H.Ch_pos])

lemma q_bounds (hγ : 0 ≤ γ') {t : ℝ} (ht : t ∈ Ioo (-H.del) (1 + H.del)) (ω : E) :
    H.lo ≤ 1 + t * h ω ∧ 1 + t * h ω ≤ H.hi := by
  have hC := H.Ch_pos
  have ha := H.abs_le_Ch hγ ω
  have hd : H.del * Ch ≤ min 1 ch / 2 := by
    have : H.del ≤ min 1 ch / (2 * Ch) := min_le_right _ _
    calc H.del * Ch ≤ min 1 ch / (2 * Ch) * Ch := by gcongr
      _ = _ := by field_simp
  have h2 : |t * h ω| ≤ 2 * Ch := by
    rw [abs_mul]; exact mul_le_mul (H.abs_le_two ht) ha (abs_nonneg _) (by norm_num)
  refine ⟨?_, by unfold hi; linarith [(abs_le.1 h2).2]⟩
  have hl := H.lower ω
  have h1 : min 1 ch ≤ 1 := min_le_left _ _
  have h1' : min 1 ch ≤ ch := min_le_right _ _
  have hdp := H.del_pos
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  unfold lo
  rcases le_total 0 t with h0 | h0
  · rcases le_total t 1 with h3 | h3
    · have : 1 + t * h ω = (1 - t) + t * (1 + h ω) := by ring
      have hm : 0 < min 1 ch := lt_min one_pos H.ch_pos
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left (h1'.trans hl) h0]
    · have : 1 + t * h ω = (1 + h ω) + (t - 1) * h ω := by ring
      have h4 : -(H.del * Ch) ≤ (t - 1) * h ω := by
        have : |(t - 1) * h ω| ≤ H.del * Ch := by
          rw [abs_mul, abs_of_nonneg (by linarith)]
          exact mul_le_mul (by linarith [ht.2]) ha (abs_nonneg _) hdp.le
        exact (abs_le.1 this).1
      linarith
  · have h4 : -(H.del * Ch) ≤ t * h ω := by
      have : |t * h ω| ≤ H.del * Ch := by
        rw [abs_mul, abs_of_nonpos h0]
        exact mul_le_mul (by linarith [ht.1]) ha (abs_nonneg _) hdp.le
      exact (abs_le.1 this).1
    linarith

lemma q_pos (hγ : 0 ≤ γ') {t : ℝ} (ht : t ∈ Ioo (-H.del) (1 + H.del)) (ω : E) : 0 < 1 + t * h ω :=
  H.lo_pos.trans_le (H.q_bounds hγ ht ω).1

lemma Icc_sub : Icc (0 : ℝ) 1 ⊆ Ioo (-H.del) (1 + H.del) := fun t ht => by
  have := H.del_pos; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- `|h_⋆/(1+th_⋆)| ≤ (C/lo) w_{γ'}`. -/
lemma ratio_le (hγ : 0 ≤ γ') {t : ℝ} (ht : t ∈ Ioo (-H.del) (1 + H.del)) (ω : E) :
    |h ω / (1 + t * h ω)| ≤ Ch / H.lo * w γ' ω := by
  rw [abs_div, abs_of_pos (H.q_pos hγ ht ω), div_mul_eq_mul_div]
  exact div_le_div₀ (mul_nonneg H.Ch_pos.le (w_pos _ _).le) (H.abs_h_le ω) H.lo_pos (H.q_bounds hγ ht ω).1

lemma hasFDerivAt (ω : E) : HasFDerivAt h (fderiv ℝ h ω) ω := (H.grad ω).1.hasFDerivAt

lemma q_hasFDerivAt (t : ℝ) (ω : E) : HasFDerivAt (fun ω => 1 + t * h ω) (t • fderiv ℝ h ω) ω :=
  ((H.hasFDerivAt ω).const_mul t).const_add 1

/-- `|∇ log(1+th_⋆)| ≤ (2C/lo) w_{γ'} w₁`. -/
lemma grad_log (hγ : 0 ≤ γ') {t : ℝ} (ht : t ∈ Ioo (-H.del) (1 + H.del)) :
    GradLe (fun ω : E => Real.log (1 + t * h ω)) (fun ω => 2 * Ch / H.lo * (w γ' ω * w 1 ω)) := by
  intro ω
  have hq := H.q_pos hγ ht ω
  have h1 := (Real.hasDerivAt_log hq.ne').comp_hasFDerivAt ω (H.q_hasFDerivAt t ω)
  refine ⟨h1.differentiableAt, ?_⟩
  have h2 : fderiv ℝ (fun ω : E => Real.log (1 + t * h ω)) ω = _ := h1.fderiv
  have hlo := H.lo_pos
  have hC := H.Ch_pos
  have hw := w_pos γ' ω
  have hw1 := w_pos 1 ω
  have hi := inv_anti₀ hlo (H.q_bounds hγ ht ω).1
  rw [h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hq)]
  calc _ ≤ H.lo⁻¹ * (2 * (Ch * (w γ' ω * w 1 ω))) := by
        gcongr
        · exact H.abs_le_two ht
        · exact (H.grad ω).2
    _ = _ := by field_simp

/-- `|∇ {h_⋆/(1+th_⋆)}| ≤ (C/lo²) w_{γ'} w₁`: the gradient is `∇h_⋆/(1+th_⋆)²`. -/
lemma grad_ratio (hγ : 0 ≤ γ') {t : ℝ} (ht : t ∈ Ioo (-H.del) (1 + H.del)) :
    GradLe (fun ω : E => h ω / (1 + t * h ω)) (fun ω => Ch / H.lo ^ 2 * (w γ' ω * w 1 ω)) := by
  intro ω
  have hq := H.q_pos hγ ht ω
  have hlo := H.lo_pos
  have hC := H.Ch_pos
  have hw := w_pos γ' ω
  have hw1 := w_pos 1 ω
  have hd : HasDerivAt (fun x : ℝ => x / (1 + t * x)) (((1 + t * h ω) ^ 2)⁻¹) (h ω) := by
    have h0 : HasDerivAt (fun x : ℝ => 1 + t * x) t (h ω) := by
      simpa using ((hasDerivAt_id (h ω)).const_mul t).const_add 1
    refine (HasDerivAt.div (c := fun x : ℝ => x) (d := fun x : ℝ => 1 + t * x) (hasDerivAt_id (h ω)) h0
      hq.ne').congr_deriv ?_
    rw [inv_eq_one_div]; congr 1; ring
  have h1 := hd.comp_hasFDerivAt ω (H.hasFDerivAt ω)
  refine ⟨h1.differentiableAt, ?_⟩
  have h2 : fderiv ℝ (fun ω : E => h ω / (1 + t * h ω)) ω = _ := h1.fderiv
  have hi := inv_anti₀ (pow_pos hlo 2) (pow_le_pow_left₀ hlo.le (H.q_bounds hγ ht ω).1 2)
  rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (pow_pos hq 2))]
  calc _ ≤ (H.lo ^ 2)⁻¹ * (Ch * (w γ' ω * w 1 ω)) := by
        gcongr
        exact (H.grad ω).2
    _ = _ := by field_simp

/-- The gradient of `(h_⋆/(1+th_⋆))²`. -/
lemma grad_ratio_sq (hγ : 0 ≤ γ') {t : ℝ} (ht : t ∈ Ioo (-H.del) (1 + H.del)) :
    GradLe (fun ω : E => (h ω / (1 + t * h ω)) ^ 2)
      (fun ω => 2 * (Ch / H.lo) * (Ch / H.lo ^ 2) * (w γ' ω * w 1 ω)) := by
  intro ω
  obtain ⟨g1, g2⟩ := H.grad_ratio hγ ht ω
  have h1 := g1.hasFDerivAt.pow 2
  refine ⟨h1.differentiableAt, ?_⟩
  rw [h1.fderiv, norm_smul]
  have hlo := H.lo_pos
  have hC := H.Ch_pos
  have hw := w_pos γ' ω
  have hw1 := w_pos 1 ω
  have hr : |h ω / (1 + t * h ω)| ≤ Ch / H.lo :=
    (H.ratio_le hγ ht ω).trans (mul_le_of_le_one_right (by positivity) (w_le_one hγ ω))
  have : ‖(2 : ℕ) • (h ω / (1 + t * h ω)) ^ (2 - 1)‖ ≤ 2 * (Ch / H.lo) := by
    rw [nsmul_eq_mul, Real.norm_eq_abs, abs_mul]; simpa using hr
  calc _ ≤ 2 * (Ch / H.lo) * (Ch / H.lo ^ 2 * (w γ' ω * w 1 ω)) := by gcongr
    _ = _ := by ring

end Deviation

/-! ### `GradLe` -/

lemma GradLe.add {F G B B' : E → ℝ} (hF : GradLe F B) (hG : GradLe G B') :
    GradLe (fun ω => F ω + G ω) (fun ω => B ω + B' ω) := fun ω => by
  have := (hF ω).1.hasFDerivAt.add (hG ω).1.hasFDerivAt
  refine ⟨this.differentiableAt, ?_⟩
  have h2 : fderiv ℝ (fun ω => F ω + G ω) ω = _ := this.fderiv
  rw [h2]; exact (norm_add_le _ _).trans (add_le_add (hF ω).2 (hG ω).2)

lemma GradLe.const_mul {F B : E → ℝ} (hF : GradLe F B) (s : ℝ) :
    GradLe (fun ω => s * F ω) (fun ω => |s| * B ω) := fun ω => by
  have := (hF ω).1.hasFDerivAt.const_mul s
  refine ⟨this.differentiableAt, ?_⟩
  have h2 : fderiv ℝ (fun ω => s * F ω) ω = _ := this.fderiv
  rw [h2, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hF ω).2 (abs_nonneg _)

lemma GradLe.mono {F B B' : E → ℝ} (hF : GradLe F B) (h : ∀ ω, B ω ≤ B' ω) : GradLe F B' :=
  fun ω => ⟨(hF ω).1, (hF ω).2.trans (h ω)⟩

/-! ### The derivatives of `log f_{ϑ,(η,t)}` -/

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
  {f : (ι → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (ι → ℝ)} {H' : Set N} {T : Set ℝ}

lemma lineDeriv_eq_of_nhds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g g' : F → ℝ} {x : F} (v : F)
    (hg : g =ᶠ[𝓝 x] g') : lineDeriv ℝ g x v = lineDeriv ℝ g' x v := hg.lineDeriv_eq

lemma lineDeriv_add_const' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : F → ℝ) (c : ℝ) (x v : F) :
    lineDeriv ℝ (fun y => g y + c) x v = lineDeriv ℝ g x v := by
  unfold lineDeriv; exact deriv_add_const _

lemma lineDeriv_mul_const' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : F → ℝ) (c : ℝ) (x v : F) :
    lineDeriv ℝ (fun y => g y * c) x v = lineDeriv ℝ g x v * c := by
  unfold lineDeriv; exact deriv_mul_const_field c

lemma aug_lg (hpos : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, 0 < f θ η ω) (hT : ∀ t ∈ T, ∀ ω, 0 < 1 + t * h ω)
    {θ : ι → ℝ} (hθ : θ ∈ U) {e : N × ℝ} (he : e ∈ H' ×ˢ T) (ω : E) :
    lg (aug f h) ω θ e = lg f ω θ e.1 + Real.log (1 + e.2 * h ω) :=
  Real.log_mul (hpos θ hθ e.1 he.1 ω).ne' (hT e.2 he.2 ω).ne'

/-- **The jet scores do not depend on `t`.** -/
lemma aug_Dj (hU : IsOpen U) (hpos : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, 0 < f θ η ω)
    (hT : ∀ t ∈ T, ∀ ω, 0 < 1 + t * h ω) {θ : ι → ℝ} (hθ : θ ∈ U) {e : N × ℝ} (he : e ∈ H' ×ˢ T) (ω : E) (a : ι) :
    Dj a (lg (aug f h) ω) θ e = Dj a (lg f ω) θ e.1 := by
  unfold Dj
  rw [lineDeriv_eq_of_nhds (g' := fun θ' => lg f ω θ' e.1 + Real.log (1 + e.2 * h ω)), lineDeriv_add_const']
  filter_upwards [hU.mem_nhds hθ] with θ' hθ' using aug_lg hpos hT hθ' he ω

lemma aug_DjDj (hU : IsOpen U) (hpos : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, 0 < f θ η ω)
    (hT : ∀ t ∈ T, ∀ ω, 0 < 1 + t * h ω) {θ : ι → ℝ} (hθ : θ ∈ U) {e : N × ℝ} (he : e ∈ H' ×ˢ T) (ω : E) (a b : ι) :
    Dj b (Dj a (lg (aug f h) ω)) θ e = Dj b (Dj a (lg f ω)) θ e.1 := by
  refine lineDeriv_eq_of_nhds _ ?_
  filter_upwards [hU.mem_nhds hθ] with θ' hθ' using aug_Dj hU hpos hT hθ' he ω a

lemma lineDeriv_fst (g : N → ℝ) (e v : N × ℝ) :
    lineDeriv ℝ (fun e' : N × ℝ => g e'.1) e v = lineDeriv ℝ g e.1 v.1 := rfl

lemma aug_DnDj (hU : IsOpen U) (hH' : IsOpen H') (hTo : IsOpen T) (hpos : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, 0 < f θ η ω)
    (hT : ∀ t ∈ T, ∀ ω, 0 < 1 + t * h ω) {θ : ι → ℝ} (hθ : θ ∈ U) {e : N × ℝ} (he : e ∈ H' ×ˢ T) (ω : E) (a : ι)
    (v : N × ℝ) : Dn v (Dj a (lg (aug f h) ω)) θ e = Dn v.1 (Dj a (lg f ω)) θ e.1 := by
  unfold Dn
  rw [lineDeriv_eq_of_nhds (g' := fun e' : N × ℝ => Dj a (lg f ω) θ e'.1), lineDeriv_fst]
  filter_upwards [(hH'.prod hTo).mem_nhds he] with e' he' using aug_Dj hU hpos hT hθ he' ω a

lemma hasLineDerivAt_snd {g : ℝ → ℝ} {g' : ℝ} (e v : N × ℝ) (hg : HasDerivAt g g' e.2) :
    HasLineDerivAt ℝ (fun e' : N × ℝ => g e'.2) (v.2 * g') e v := by
  have h1 := (hg.hasFDerivAt.comp e (ContinuousLinearMap.snd ℝ N ℝ).hasFDerivAt).hasLineDerivAt v
  have h2 : ((ContinuousLinearMap.toSpanSingleton ℝ g').comp (ContinuousLinearMap.snd ℝ N ℝ)) v = v.2 * g' := by
    simp
  rw [← h2]; exact h1

/-- `log f_{ϑ,·}(ω)` is differentiable in the nuisance. -/
lemma diff_nuis {ω : E} (hU : IsOpen U) (hH' : IsOpen H')
    (hc : ContDiffOn ℝ 2 (fun p : (ι → ℝ) × N => Real.log (f p.1 p.2 ω)) (U ×ˢ H')) {θ : ι → ℝ} (hθ : θ ∈ U) {η : N}
    (hη : η ∈ H') : ContDiffAt ℝ 2 (lg f ω θ) η := by
  have h1 := hc.contDiffAt (x := (θ, η)) ((hU.prod hH').mem_nhds ⟨hθ, hη⟩)
  exact h1.comp (g := fun p : (ι → ℝ) × N => Real.log (f p.1 p.2 ω)) (f := fun η : N => (θ, η)) η
    (contDiffAt_const.prodMk contDiffAt_id)

/-- `Dn v (lg f ω) θ` is differentiable in the nuisance. -/
lemma diff_nuis' {ω : E} (hU : IsOpen U) (hH' : IsOpen H')
    (hc : ContDiffOn ℝ 2 (fun p : (ι → ℝ) × N => Real.log (f p.1 p.2 ω)) (U ×ˢ H')) {θ : ι → ℝ} (hθ : θ ∈ U) {η : N}
    (hη : η ∈ H') (v : N) : DifferentiableAt ℝ (Dn v (lg f ω) θ) η := by
  have h2 : ContDiffAt ℝ 1 (fun η => fderiv ℝ (lg f ω θ) η v) η :=
    ((diff_nuis hU hH' hc hθ hη).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  refine (h2.differentiableAt (by norm_num)).congr_of_eventuallyEq ?_
  filter_upwards [hH'.mem_nhds hη] with η' hη'
  exact ((diff_nuis hU hH' hc hθ hη').differentiableAt (by norm_num)).lineDeriv_eq_fderiv

/-- **The nuisance score**: `∂_{(v,s)} log f_{ϑ,(η,t)} = ∂_v log f_{ϑ,η} + s h_⋆/(1+th_⋆)`. -/
lemma aug_Dn (hU : IsOpen U) (hH' : IsOpen H') (hTo : IsOpen T) (hpos : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, 0 < f θ η ω)
    (hT : ∀ t ∈ T, ∀ ω, 0 < 1 + t * h ω) {ω : E}
    (hc : ContDiffOn ℝ 2 (fun p : (ι → ℝ) × N => Real.log (f p.1 p.2 ω)) (U ×ˢ H'))
    {θ : ι → ℝ} (hθ : θ ∈ U) {e : N × ℝ} (he : e ∈ H' ×ˢ T) (v : N × ℝ) :
    Dn v (lg (aug f h) ω) θ e = Dn v.1 (lg f ω) θ e.1 + v.2 * (h ω / (1 + e.2 * h ω)) := by
  unfold Dn
  rw [lineDeriv_eq_of_nhds (g' := fun e' : N × ℝ => lg f ω θ e'.1 + Real.log (1 + e'.2 * h ω))]
  · have hd := (diff_nuis hU hH' hc hθ he.1).differentiableAt (by norm_num)
    have h1 : HasLineDerivAt ℝ (fun e' : N × ℝ => lg f ω θ e'.1) (lineDeriv ℝ (lg f ω θ) e.1 v.1) e v :=
      hd.lineDifferentiableAt.hasLineDerivAt
    have hq := (hT e.2 he.2 ω).ne'
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 + t * h ω)) (h ω / (1 + e.2 * h ω)) e.2 := by
      have := (((hasDerivAt_id e.2).mul_const (h ω)).const_add 1).log hq
      simpa using this
    exact (HasDerivAt.add h1 (hasLineDerivAt_snd e v h2)).deriv
  · filter_upwards [(hH'.prod hTo).mem_nhds he] with e' he' using aug_lg hpos hT hθ he' ω

/-- **The second nuisance derivative**: `∂_v'∂_v log f − s s' h_⋆²/(1+th_⋆)²`. -/
lemma aug_DnDn (hU : IsOpen U) (hH' : IsOpen H') (hTo : IsOpen T) (hpos : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, 0 < f θ η ω)
    (hT : ∀ t ∈ T, ∀ ω, 0 < 1 + t * h ω) {ω : E}
    (hc : ContDiffOn ℝ 2 (fun p : (ι → ℝ) × N => Real.log (f p.1 p.2 ω)) (U ×ˢ H'))
    {θ : ι → ℝ} (hθ : θ ∈ U) {e : N × ℝ} (he : e ∈ H' ×ˢ T) (v v' : N × ℝ) :
    Dn v' (Dn v (lg (aug f h) ω)) θ e =
      Dn v'.1 (Dn v.1 (lg f ω)) θ e.1 + -(v.2 * v'.2) * (h ω / (1 + e.2 * h ω)) ^ 2 := by
  show lineDeriv ℝ (Dn v (lg (aug f h) ω) θ) e v' = _
  rw [lineDeriv_eq_of_nhds (g' := fun e' : N × ℝ => Dn v.1 (lg f ω) θ e'.1 + v.2 * (h ω / (1 + e'.2 * h ω)))]
  · have hd := diff_nuis' hU hH' hc hθ he.1 v.1
    have h1 : HasLineDerivAt ℝ (fun e' : N × ℝ => Dn v.1 (lg f ω) θ e'.1)
        (lineDeriv ℝ (Dn v.1 (lg f ω) θ) e.1 v'.1) e v' := hd.lineDifferentiableAt.hasLineDerivAt
    have hq := (hT e.2 he.2 ω).ne'
    have h2 : HasDerivAt (fun t : ℝ => v.2 * (h ω / (1 + t * h ω))) (-v.2 * (h ω / (1 + e.2 * h ω)) ^ 2) e.2 := by
      have h0 : HasDerivAt (fun t : ℝ => 1 + t * h ω) (h ω) e.2 := by
        simpa using ((hasDerivAt_id e.2).mul_const (h ω)).const_add 1
      refine ((HasDerivAt.div (c := fun _ : ℝ => h ω) (d := fun t : ℝ => 1 + t * h ω) (hasDerivAt_const e.2 (h ω)) h0
        hq).const_mul v.2).congr_deriv ?_
      rw [div_pow]; ring
    refine (HasDerivAt.add h1 (hasLineDerivAt_snd e v' h2)).deriv.trans ?_
    show _ + _ = lineDeriv ℝ (Dn v.1 (lg f ω) θ) e.1 v'.1 + _
    ring
  · filter_upwards [(hH'.prod hTo).mem_nhds he] with e' he' using aug_Dn hU hH' hTo hpos hT hc hθ he' v

/-- `log f_{ϑ,(η,t)}` is `C²` in `(ϑ,(η,t))`. -/
lemma aug_c2 (hpos : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, 0 < f θ η ω) (hT : ∀ t ∈ T, ∀ ω, 0 < 1 + t * h ω) {ω : E}
    (hc : ContDiffOn ℝ 2 (fun p : (ι → ℝ) × N => Real.log (f p.1 p.2 ω)) (U ×ˢ H')) :
    ContDiffOn ℝ 2 (fun p : (ι → ℝ) × (N × ℝ) => Real.log (aug f h p.1 p.2 ω)) (U ×ˢ (H' ×ˢ T)) := by
  have h1 : ContDiffOn ℝ 2 (fun p : (ι → ℝ) × (N × ℝ) => Real.log (f p.1 p.2.1 ω)) (U ×ˢ (H' ×ˢ T)) :=
    hc.comp (t := U ×ˢ H') (f := fun p : (ι → ℝ) × (N × ℝ) => (p.1, p.2.1))
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn (fun p hp => ⟨hp.1, hp.2.1⟩)
  have h2 : ContDiffOn ℝ 2 (fun p : (ι → ℝ) × (N × ℝ) => Real.log (1 + p.2.2 * h ω)) (U ×ˢ (H' ×ˢ T)) :=
    (contDiff_const.add ((contDiff_snd.comp contDiff_snd).mul contDiff_const)).contDiffOn.log
      (fun p hp => (hT p.2.2 hp.2.2 ω).ne')
  exact (h1.add h2).congr (fun p hp => aug_lg hpos hT hp.1 hp.2 ω)

/-- First and second jet derivatives of `f_{ϑ,(η,t)}` itself. -/
lemma aug_val_Dj (θ : ι → ℝ) (e : N × ℝ) (ω : E) (a : ι) :
    Dj a (val (aug f h) ω) θ e = Dj a (val f ω) θ e.1 * (1 + e.2 * h ω) :=
  lineDeriv_mul_const' (fun θ' => f θ' e.1 ω) _ _ _

lemma aug_val_DjDj (θ : ι → ℝ) (e : N × ℝ) (ω : E) (a b : ι) :
    Dj b (Dj a (val (aug f h) ω)) θ e = Dj b (Dj a (val f ω)) θ e.1 * (1 + e.2 * h ω) := by
  have : (fun θ' => Dj a (val (aug f h) ω) θ' e) = fun θ' => Dj a (val f ω) θ' e.1 * (1 + e.2 * h ω) := by
    funext θ'; exact aug_val_Dj θ' e ω a
  show lineDeriv ℝ (fun θ' => Dj a (val (aug f h) ω) θ' e) θ _ = _
  rw [this]; exact lineDeriv_mul_const' (fun θ' => Dj a (val f ω) θ' e.1) _ _ _

end

end MLEJets.SemiAug56c

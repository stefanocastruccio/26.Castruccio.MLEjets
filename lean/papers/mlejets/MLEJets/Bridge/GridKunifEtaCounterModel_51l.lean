import MLEJets.Bridge.GridKunifEtaCounter_51l
import MLEJets.Bridge.GridKunifEtaPaper_51l
import MLEJets.Bridge.GridMaternGlobalBox
import MLEJets.Bridge.GridCentNuisN2_50m
import MLEJets.Bridge.GridSliceModel

/-!
# G2 is independent of the other hypotheses of thm:jointbeta: a model

`d = 1`, `p = 0` (jet `(τ, β)`), one nuisance coordinate `t = η₀`-coordinate, `γ' = 1 > d/2`:
`log f_{ϑ,η}(ω) = τ - β log(1+ω²) + (β-2)² g(η, ω)` with the perturbation `g = KunifCounter.ceG` of
`GridKunifEtaCounter_51l` (`g(t,ω) = t² e^{-(tω)²} sin(ω⁴)/√(1+ω²)`), `ϑ₀ = (0, 2)`, `η₀ = 0`,
`U = Θ' = (-1,1) × (1,3)`, `H = B̄(0,1)`, `H' = B(0,2)`.

**`cm_counterexample`**: this model satisfies Assumption H with constants independent of `η` (`AssHSU`),
`|∂²_η log f| ≤ C w_{γ'}` (`AssH2S`) and Assumption K(i) for every `η ∈ H` (`centAssKi`), but NOT G2
(`hKunifEta`). At `η₀` the model is the Matérn model with range 1 (the perturbation vanishes), so every
hypothesis of thm:jointbeta that concerns `f_{·,η₀}` only (Assumption G, K(ii), K(iii)) is that of the
Matérn model. Hence thm:jointbeta's hypothesis "each `f_{ϑ,η}` satisfies Assumption K(i)" (supp/part3.tex l.775)
must be read with constants uniform in `η` (as `ass:globalbeta` states, l.20–21) for its proof (l.811–812) to apply.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.KunifCounter

open Real Set Metric Filter Topology GaussianLean.Skeleton MLEJets.Partials19b MLEJets.Bridge
  MLEJets.Bridge.MaternNuisD3

/-- The unit vector of `ℝ¹`. -/
def e₁ : P3Vec 1 := EuclideanSpace.single 0 1

lemma e₁_ofLp : e₁.ofLp 0 = 1 := by simp [e₁]

/-- The truth `ϑ₀ = (0, 2)`. -/
def cmX0 : Jet 0 := nX0 0 2
/-- `Θ' = (-1, 1) × (1, 3)`. -/
def cmU : Set (Jet 0) := nUb 0 2 1 1
/-- `H = B̄(0, 1)`. -/
def cmH : Set (P3Vec 1) := closedBall 0 1
/-- `H' = B(0, 2)`. -/
def cmH' : Set (P3Vec 1) := ball 0 2

/-- The log-density `τ - β log(1+ω²) + (β-2)² g(η₀-coordinate, ω)`. -/
def cmL (e : P3Vec 1) (x : Jet 0) (ω : Fin 1 → ℝ) : ℝ :=
  nL (d := 1) e₁ x ω + (x.2.2 - 2) ^ 2 * ceG (e.ofLp 0) (ω 0)

/-- The same as a function of the scalar frequency. -/
def cmPhi (e : P3Vec 1) (x : Jet 0) (s : ℝ) : ℝ := x.1 - x.2.2 * Real.log (1 + s ^ 2) + (x.2.2 - 2) ^ 2 * ceG (e.ofLp 0) s

lemma nsq_one (ω : Fin 1 → ℝ) : nsq ω = ω 0 ^ 2 := by simp [nsq]

lemma eNorm_one (ω : Fin 1 → ℝ) : Partials19b.eNorm ω = |ω 0| := by
  rw [Partials19b.eNorm, nsq_one, Real.sqrt_sq_eq_abs]

lemma wEnv_one_one (ω : Fin 1 → ℝ) : wEnv 1 ω = 1 / (1 + |ω 0|) := by
  rw [wEnv, eNorm_one, Real.rpow_neg_one, one_div]

lemma cmL_eq (e : P3Vec 1) (x : Jet 0) : cmL e x = fun ω => cmPhi e x (ω 0) := by
  funext ω; simp [cmL, cmPhi, nL, e₁_ofLp, nsq_one]

/-- `|∂_ω|` in `d = 1`. -/
lemma gradNorm_one {φ : ℝ → ℝ} {φ' : ℝ} {ω : Fin 1 → ℝ} (hφ : HasDerivAt φ φ' (ω 0)) :
    gradNorm (fun ω : Fin 1 → ℝ => φ (ω 0)) ω = |φ'| := by
  have hp : pdw (fun ω : Fin 1 → ℝ => φ (ω 0)) 0 ω = φ' := by
    have h1 : HasDerivAt (fun t : ℝ => φ (ω 0 + t)) φ' 0 :=
      HasDerivAt.comp_const_add (ω 0) 0 (by simpa using hφ)
    unfold pdw
    convert h1.deriv using 2
    funext t; simp
  unfold gradNorm
  rw [Fin.sum_univ_one, hp, Real.sqrt_sq_eq_abs]

lemma deriv_quad (A B C : ℝ) : deriv (fun t : ℝ => A + t * B + t ^ 2 * C) 0 = B := by
  have h := ((hasDerivAt_mul_const B).const_add A).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const C)
  have h' : HasDerivAt (fun t : ℝ => A + t * B + t ^ 2 * C) B 0 := by
    convert h using 1; simp
  exact h'.deriv

lemma pd_cmL (e : P3Vec 1) (x v : Jet 0) (ω : Fin 1 → ℝ) :
    pd (cmL e) x v ω = v.1 - v.2.2 * Real.log (1 + nsq ω) + 2 * (x.2.2 - 2) * v.2.2 * ceG (e.ofLp 0) (ω 0) := by
  set c := Real.log (1 + nsq ω)
  set G := ceG (e.ofLp 0) (ω 0)
  have : (fun t : ℝ => cmL e (x + t • v) ω) = fun t => (x.1 - x.2.2 * c + (x.2.2 - 2) ^ 2 * G) +
      t * (v.1 - v.2.2 * c + 2 * (x.2.2 - 2) * v.2.2 * G) + t ^ 2 * (v.2.2 ^ 2 * G) := by
    funext t; simp only [cmL, nL, e₁_ofLp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, c, G]
    ring
  unfold pd; rw [this, deriv_quad]

lemma pd2_cmL (e : P3Vec 1) (x u v : Jet 0) (ω : Fin 1 → ℝ) :
    pd2 (cmL e) x u v ω = 2 * u.2.2 * v.2.2 * ceG (e.ofLp 0) (ω 0) := by
  unfold pd2
  simp_rw [pd_cmL]
  set c := Real.log (1 + nsq ω)
  set G := ceG (e.ofLp 0) (ω 0)
  have : (fun s : ℝ => v.1 - v.2.2 * c + 2 * ((x + s • u).2.2 - 2) * v.2.2 * G) = fun s =>
      (v.1 - v.2.2 * c + 2 * (x.2.2 - 2) * v.2.2 * G) + s * (2 * u.2.2 * v.2.2 * G) + s ^ 2 * 0 := by
    funext s; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  rw [this, deriv_quad]

lemma contDiff_ceG_t (s : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (fun t => ceG t s) := by
  unfold ceG ceA; fun_prop

lemma contDiff_ceB {n : WithTop ℕ∞} : ContDiff ℝ n ceB := by
  unfold ceB
  have hq : ContDiff ℝ n (fun s : ℝ => √(1 + s ^ 2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun s => by positivity
  exact ((contDiff_id.pow 4).sin).div hq fun s => (sqrt_pos' s).ne'

lemma contDiff_ceG_w (t : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (ceG t) := by
  unfold ceG ceA
  exact (contDiff_const.mul ((contDiff_const.mul contDiff_id).pow 2).neg.exp).mul contDiff_ceB

lemma contDiff_ceG_joint {n : WithTop ℕ∞} : ContDiff ℝ n (fun z : ℝ × ℝ => ceG z.1 z.2) := by
  unfold ceG ceA
  exact ((contDiff_fst.pow 2).mul ((contDiff_fst.mul contDiff_snd).pow 2).neg.exp).mul
    (contDiff_ceB.comp contDiff_snd)

/-! ### Assumption H -/

/-- `∂_η log f = (β-2)² ∂_t g · de₀`. -/
def cmdηL (e : P3Vec 1) (x : Jet 0) (ω : Fin 1 → ℝ) : P3Vec 1 →L[ℝ] ℝ :=
  ((x.2.2 - 2) ^ 2 * ceGt (e.ofLp 0) (ω 0)) • proj0

/-- `∂_η∂_v log f = 2(β-2)v_β ∂_t g · de₀`. -/
def cmdηpd (e : P3Vec 1) (x v : Jet 0) (ω : Fin 1 → ℝ) : P3Vec 1 →L[ℝ] ℝ :=
  (2 * (x.2.2 - 2) * v.2.2 * ceGt (e.ofLp 0) (ω 0)) • proj0

/-- `∂²_η log f = (β-2)² ∂²_t g · de₀ ⊗ de₀`. -/
def cmd2ηL (e : P3Vec 1) (x : Jet 0) (ω : Fin 1 → ℝ) : P3Vec 1 →L[ℝ] P3Vec 1 →L[ℝ] ℝ :=
  (((x.2.2 - 2) ^ 2 * ceGtt (e.ofLp 0) (ω 0)) • proj0).smulRight proj0

lemma hasFDerivAt_ceG_eta (A k s : ℝ) (e : P3Vec 1) :
    HasFDerivAt (fun e' : P3Vec 1 => A + k * ceG (e'.ofLp 0) s) ((k * ceGt (e.ofLp 0) s) • proj0) e := by
  have h0 : HasDerivAt (fun t => A + k * ceG t s) (k * ceGt (proj0 e) s) (proj0 e) :=
    ((hasDerivAt_ceG_t (proj0 e) s).const_mul k).const_add A
  have h1 := h0.comp_hasFDerivAt e proj0.hasFDerivAt
  refine h1.congr_fderiv ?_
  ext v; simp [proj0]

lemma hasFDerivAt_ceGt_eta (k s : ℝ) (e : P3Vec 1) :
    HasFDerivAt (fun e' : P3Vec 1 => (k * ceGt (e'.ofLp 0) s) • proj0)
      (((k * ceGtt (e.ofLp 0) s) • proj0).smulRight proj0) e := by
  have h0 : HasDerivAt (fun t => k * ceGt t s) (k * ceGtt (proj0 e) s) (proj0 e) :=
    (hasDerivAt_ceGt_t (proj0 e) s).const_mul k
  have h1 : HasFDerivAt (fun e' : P3Vec 1 => k * ceGt (e'.ofLp 0) s) ((k * ceGtt (e.ofLp 0) s) • proj0) e := by
    refine (h0.comp_hasFDerivAt e proj0.hasFDerivAt).congr_fderiv ?_
    ext v; simp [proj0]
  exact h1.smul_const proj0

lemma abs_ofLp_lt_two {e : P3Vec 1} (he : e ∈ cmH') : |e.ofLp 0| ≤ 2 := by
  have h1 := MaternGrid.abs_coord_sub_le e 0
  have h0 : (0 : P3Vec 1).ofLp 0 = 0 := rfl
  rw [h0, sub_zero, sub_zero] at h1
  simp only [cmH', Metric.mem_ball, dist_zero_right] at he
  exact h1.trans he.le

lemma abs_ofLp_le_one {e : P3Vec 1} (he : e ∈ cmH) : |e.ofLp 0| ≤ 1 := by
  have h1 := MaternGrid.abs_coord_sub_le e 0
  have h0 : (0 : P3Vec 1).ofLp 0 = 0 := rfl
  rw [h0, sub_zero, sub_zero] at h1
  simp only [cmH, Metric.mem_closedBall, dist_zero_right] at he
  exact h1.trans he

lemma cmU_beta {x : Jet 0} (hx : x ∈ cmU) : 1 < x.2.2 ∧ x.2.2 < 3 := by
  obtain ⟨-, -, h1, h2⟩ := hx
  constructor <;> linarith

lemma cmU_sq_le {x : Jet 0} (hx : x ∈ cmU) : (x.2.2 - 2) ^ 2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := cmU_beta hx
  nlinarith

lemma cmU_abs_le {x : Jet 0} (hx : x ∈ cmU) : |x.2.2 - 2| ≤ 1 := by
  obtain ⟨h1, h2⟩ := cmU_beta hx
  rw [abs_le]; constructor <;> linarith

lemma norm_smul_proj0_le' (c : ℝ) : ‖c • proj0‖ ≤ |c| := norm_smul_proj0_le c

lemma contDiff_cmL_x (e : P3Vec 1) (ω : Fin 1 → ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : Jet 0 => cmL e x ω) := by
  unfold cmL
  exact (contDiff_nL e₁ ω).add (((contDiff_snd.snd.sub contDiff_const).pow 2).mul contDiff_const)

lemma cmL_x0 (e : P3Vec 1) : cmL e cmX0 = nL (d := 1) e₁ cmX0 := by
  funext ω; simp [cmL, cmX0, nX0]

lemma pd_cmL_x0_eBe (e : P3Vec 1) :
    (fun ω => pd (cmL e) cmX0 eBe ω + Real.log (1 + nsq ω)) =
      fun ω => pd (nL (d := 1) e₁) cmX0 eBe ω + Real.log (1 + nsq ω) := by
  funext ω; rw [pd_cmL, pd_nL]; simp [cmX0, nX0, eBe, e₁_ofLp]

lemma ceG_neg (t s : ℝ) : ceG t (-s) = ceG t s := by
  simp [ceG, ceA, ceB, neg_sq, show (-s) ^ 4 = s ^ 4 by ring]

lemma nassE₁ : AssE (nL (d := 1) e₁) cmX0 (nU 2) := nassE (by rw [e₁_ofLp]; norm_num) (by norm_num)

lemma nassF₁ : AssF (nL (d := 1) e₁) cmX0 (nU 2) γ0 := nassF (by rw [e₁_ofLp]; norm_num) 0 2

lemma cm_C2 (ω : Fin 1 → ℝ) : ContDiffOn ℝ 2 (fun z : Jet 0 × P3Vec 1 => cmL z.2 z.1 ω) (cmU ×ˢ cmH') := by
  refine ContDiff.contDiffOn ?_
  have h1 : ContDiff ℝ 2 (fun z : Jet 0 × P3Vec 1 => nL (d := 1) e₁ z.1 ω) := (contDiff_nL e₁ ω).comp contDiff_fst
  have h2 : ContDiff ℝ 2 (fun z : Jet 0 × P3Vec 1 => ceG (proj0 z.2) (ω 0)) :=
    by
    have hp : ContDiff ℝ 2 (fun z : Jet 0 × P3Vec 1 => proj0 z.2) := proj0.contDiff.comp contDiff_snd
    have hq : ContDiff ℝ 2 (fun z : Jet 0 × P3Vec 1 => ((proj0 z.2, ω 0) : ℝ × ℝ)) := hp.prodMk contDiff_const
    have hc := (contDiff_ceG_joint (n := 2)).comp hq
    have e : ((fun w : ℝ × ℝ => ceG w.1 w.2) ∘ fun z : Jet 0 × P3Vec 1 => ((proj0 z.2, ω 0) : ℝ × ℝ)) =
        fun z : Jet 0 × P3Vec 1 => ceG (proj0 z.2) (ω 0) := by
      funext z; simp only [Function.comp_apply]
    rwa [e] at hc
  have h3 : ContDiff ℝ 2 (fun z : Jet 0 × P3Vec 1 => (z.1.2.2 - 2) ^ 2) :=
    (contDiff_fst.snd.snd.sub contDiff_const).pow 2
  have e : (fun z : Jet 0 × P3Vec 1 => cmL z.2 z.1 ω) =
      fun z => nL (d := 1) e₁ z.1 ω + (z.1.2.2 - 2) ^ 2 * ceG (proj0 z.2) (ω 0) := by
    funext z; rfl
  rw [e]
  exact h1.add (h3.mul h2)

lemma cm_hasDeriv_pd (x : Jet 0) (e : P3Vec 1) (v : Jet 0) (ω : Fin 1 → ℝ) :
    HasFDerivAt (fun e' : P3Vec 1 => pd (cmL e') x v ω) (cmdηpd e x v ω) e := by
  have : (fun e' : P3Vec 1 => pd (cmL e') x v ω) = fun e' =>
      (v.1 - v.2.2 * Real.log (1 + nsq ω)) + (2 * (x.2.2 - 2) * v.2.2) * ceG (e'.ofLp 0) (ω 0) := by
    funext e'; rw [pd_cmL]
  rw [this]
  exact hasFDerivAt_ceG_eta _ _ (ω 0) e

lemma cm_bd_L {x : Jet 0} (hx : x ∈ cmU) {e : P3Vec 1} (he : e ∈ cmH') (ω : Fin 1 → ℝ) :
    ‖cmdηL e x ω‖ ≤ 16 * wEnv 1 ω := by
  refine (norm_smul_proj0_le' _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), wEnv_one_one]
  have h1 := abs_ceGt_le (e.ofLp 0) (ω 0) (abs_ofLp_lt_two he)
  have h2 := cmU_sq_le hx
  have h3 : 0 ≤ 8 / (1 + |ω 0|) := by positivity
  have h4 : 0 ≤ 1 / (1 + |ω 0|) := by positivity
  calc (x.2.2 - 2) ^ 2 * |ceGt (e.ofLp 0) (ω 0)| ≤ 1 * (8 / (1 + |ω 0|)) :=
        mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
    _ = 8 * (1 / (1 + |ω 0|)) := by ring
    _ ≤ 16 * (1 / (1 + |ω 0|)) := by nlinarith

lemma cm_bd_tau (x : Jet 0) (e : P3Vec 1) (ω : Fin 1 → ℝ) : ‖cmdηpd e x eTau ω‖ ≤ 16 * wEnv 1 ω := by
  have : cmdηpd e x eTau ω = 0 := by simp [cmdηpd, eTau]
  rw [this, norm_zero]; exact mul_nonneg (by norm_num) (wEnv_nonneg 1 ω)

lemma cm_bd_be {x : Jet 0} (hx : x ∈ cmU) {e : P3Vec 1} (he : e ∈ cmH') (ω : Fin 1 → ℝ) :
    ‖cmdηpd e x eBe ω‖ ≤ 16 * wEnv 1 ω := by
  refine (norm_smul_proj0_le' _).trans ?_
  have hb : (eBe : Jet 0).2.2 = (1 : ℝ) := rfl
  rw [hb, mul_one, abs_mul, abs_mul, wEnv_one_one, abs_two]
  have h1 := abs_ceGt_le (e.ofLp 0) (ω 0) (abs_ofLp_lt_two he)
  have h2 := cmU_abs_le hx
  calc 2 * |x.2.2 - 2| * |ceGt (e.ofLp 0) (ω 0)| ≤ 2 * 1 * (8 / (1 + |ω 0|)) := by gcongr
    _ = 16 * (1 / (1 + |ω 0|)) := by ring

lemma contDiff_cmPhi (e : P3Vec 1) (x : Jet 0) {n : WithTop ℕ∞} : ContDiff ℝ n (cmPhi e x) := by
  unfold cmPhi
  exact (contDiff_const.sub (contDiff_const.mul
    ((contDiff_const.add (contDiff_id.pow 2)).log fun s => by positivity))).add
    (contDiff_const.mul (contDiff_ceG_w _))

lemma contDiff_cmL_w (e : P3Vec 1) (x : Jet 0) {n : WithTop ℕ∞} : ContDiff ℝ n (cmL e x) := by
  rw [cmL_eq]; exact (contDiff_cmPhi e x).comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1))

lemma cmPhi_neg (e : P3Vec 1) (x : Jet 0) (s : ℝ) : cmPhi e x (-s) = cmPhi e x s := by
  simp only [cmPhi, ceG_neg, neg_sq]

lemma cm_assE (e : P3Vec 1) : AssE (cmL e) cmX0 cmU := by
  refine ⟨by norm_num [cmX0, nX0], fun x _ ω => ?_, fun x _ => ?_, ?_⟩
  · rw [cmL_eq]; simp only [Pi.neg_apply, cmPhi_neg]
  · exact Real.continuous_exp.comp (contDiff_cmL_w (n := 0) e x).continuous
  · rw [cmL_x0]; exact nassE₁.bounds

lemma contDiff_pd_cmL (e : P3Vec 1) (x v : Jet 0) {n : WithTop ℕ∞} : ContDiff ℝ n (pd (cmL e) x v) := by
  have : pd (cmL e) x v = fun ω => (fun s => v.1 - v.2.2 * Real.log (1 + s ^ 2) +
      2 * (x.2.2 - 2) * v.2.2 * ceG (e.ofLp 0) s) (ω 0) := by
    funext ω; rw [pd_cmL, nsq_one]
  rw [this]
  have hψ : ContDiff ℝ n (fun s => v.1 - v.2.2 * Real.log (1 + s ^ 2) +
      2 * (x.2.2 - 2) * v.2.2 * ceG (e.ofLp 0) s) :=
    (contDiff_const.sub (contDiff_const.mul
      ((contDiff_const.add (contDiff_id.pow 2)).log fun s => by positivity))).add
      (contDiff_const.mul (contDiff_ceG_w _))
  exact hψ.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1))

lemma abs_ceG_le_one {t : ℝ} (ht : |t| ≤ 1) (s : ℝ) : |ceG t s| ≤ 1 :=
  (abs_ceG_le t s).trans (by rw [← sq_abs]; nlinarith [abs_nonneg t])

lemma pd_cmL_eBe (e : P3Vec 1) (x : Jet 0) (ω : Fin 1 → ℝ) :
    pd (cmL e) x eBe ω + Real.log (1 + nsq ω) = 2 * (x.2.2 - 2) * ceG (e.ofLp 0) (ω 0) := by
  rw [pd_cmL]; simp [eBe]

lemma cm_assF {e : P3Vec 1} (he : e ∈ cmH) : AssF (cmL e) cmX0 cmU γ0 := by
  have ht := abs_ofLp_le_one he
  refine ⟨fun j => j.elim0, fun ω => (contDiff_cmL_x e ω).contDiffOn, ⟨2, fun x hx ω => ⟨fun j => j.elim0, ?_⟩⟩,
    ⟨2, fun x hx ω => ⟨fun j => j.elim0, fun j => j.elim0, ?_⟩⟩,
    ⟨contDiff_cmL_w e cmX0, contDiff_pd_cmL e cmX0 eTau, fun j => j.elim0, contDiff_pd_cmL e cmX0 eBe⟩, ?_⟩
  · rw [pd_cmL_eBe, abs_mul, abs_mul, abs_two]
    have h1 := cmU_abs_le hx
    have h2 := abs_ceG_le_one ht (ω 0)
    calc 2 * |x.2.2 - 2| * |ceG (e.ofLp 0) (ω 0)| ≤ 2 * 1 * 1 := by gcongr
      _ = 2 := by ring
  · rw [pd2_cmL]
    have h2 := abs_ceG_le_one ht (ω 0)
    simp only [eBe, mul_one, abs_mul, abs_two]
    linarith
  · obtain ⟨C, hC⟩ := nassF₁.grad
    refine ⟨C, fun ω => ⟨?_, fun j => j.elim0, ?_⟩⟩
    · rw [cmL_x0]; exact (hC ω).1
    · rw [pd_cmL_x0_eBe]; exact (hC ω).2.2

/-- **Assumption H** for the perturbed model (`γ' = 1`, `C = 16`). -/
theorem cm_assHS : AssHS cmL cmX0 cmU γ0 cmH cmH' 0 1 16 cmdηL cmdηpd where
  isOpen := Metric.isOpen_ball
  convex := convex_ball _ _
  H_compact := isCompact_closedBall _ _
  H_sub := Metric.closedBall_subset_ball (by norm_num)
  η0_mem := Metric.mem_closedBall_self (by norm_num)
  γ'_gt := by norm_num
  CN_nonneg := by norm_num
  C2 := cm_C2
  hasDeriv_L := fun x _ e _ ω => hasFDerivAt_ceG_eta (nL (d := 1) e₁ x ω) ((x.2.2 - 2) ^ 2) (ω 0) e
  hasDeriv_pd := fun x _ e _ v ω => cm_hasDeriv_pd x e v ω
  bd_L := fun x hx e he ω => cm_bd_L hx he ω
  bd_tau := fun x _ e _ ω => cm_bd_tau x e ω
  bd_th := fun _ _ _ _ j => j.elim0
  bd_be := fun x hx e he ω => cm_bd_be hx he ω
  E := fun e _ => cm_assE e
  F := fun e he => cm_assF he
  logScale := fun e _ x ω => by simp only [cmL, nL]; ring

/-- **Assumption H with constants independent of `η`** (`ass:H`(ii)). -/
theorem cm_assHSU : AssHSU cmL cmX0 cmU γ0 cmH cmH' 0 1 16 cmdηL cmdηpd where
  toAssHS := cm_assHS
  second_unif := ⟨2, fun e he x hx ω => ⟨fun j => j.elim0, fun j => j.elim0, by
    rw [pd2_cmL]
    have h2 := abs_ceG_le_one (abs_ofLp_le_one he) (ω 0)
    simp only [eBe, mul_one, abs_mul, abs_two]
    linarith⟩⟩
  grad_unif := by
    obtain ⟨C, hC⟩ := nassF₁.grad
    exact ⟨C, fun e _ ω => ⟨by rw [cmL_x0]; exact (hC ω).1, fun j => j.elim0,
      by rw [pd_cmL_x0_eBe]; exact (hC ω).2.2⟩⟩

/-- **`|∂²_η log f| ≤ C w_{γ'}`** (thm:jointbeta's extra hypothesis). -/
theorem cm_assH2S : AssH2S cmL cmU cmH' 1 40 cmdηL cmd2ηL where
  hasDeriv := fun x _ e _ ω => hasFDerivAt_ceGt_eta ((x.2.2 - 2) ^ 2) (ω 0) e
  C2_nonneg := by norm_num
  bd := fun x hx e he ω => by
    unfold cmd2ηL
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have h1 := norm_smul_proj0_le' ((x.2.2 - 2) ^ 2 * ceGtt (e.ofLp 0) (ω 0))
    have h2 := MaternGrid.MaternParams.norm_proj_le
    have h3 := abs_ceGtt_le (e.ofLp 0) (ω 0)
    have h4 := cmU_sq_le hx
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)] at h1
    rw [wEnv_one_one]
    have h5 : 0 ≤ ‖((x.2.2 - 2) ^ 2 * ceGtt (e.ofLp 0) (ω 0)) • proj0‖ := norm_nonneg _
    have h6 : (x.2.2 - 2) ^ 2 * |ceGtt (e.ofLp 0) (ω 0)| ≤ 40 * (1 / (1 + |ω 0|)) := by
      calc (x.2.2 - 2) ^ 2 * |ceGtt (e.ofLp 0) (ω 0)| ≤ 1 * (40 / (1 + |ω 0|)) :=
            mul_le_mul h4 h3 (abs_nonneg _) zero_le_one
        _ = 40 * (1 / (1 + |ω 0|)) := by ring
    calc ‖((x.2.2 - 2) ^ 2 * ceGtt (e.ofLp 0) (ω 0)) • proj0‖ * ‖proj0‖
        ≤ ‖((x.2.2 - 2) ^ 2 * ceGtt (e.ofLp 0) (ω 0)) • proj0‖ * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact h1.trans h6

/-! ### K(i) at every `η`, but not G2 -/

lemma hasDerivAt_cmPhi (e : P3Vec 1) (x : Jet 0) (s : ℝ) :
    HasDerivAt (cmPhi e x) (-x.2.2 * (2 * s / (1 + s ^ 2)) + (x.2.2 - 2) ^ 2 * ceGw (e.ofLp 0) s) s := by
  have hl : HasDerivAt (fun s : ℝ => Real.log (1 + s ^ 2)) (2 * s / (1 + s ^ 2)) s := by
    have := ((hasDerivAt_pow 2 s).const_add 1).log (by positivity)
    convert this using 1; simp
  have := (hl.const_mul x.2.2).const_sub x.1 |>.add ((hasDerivAt_ceG_w (e.ofLp 0) s).const_mul ((x.2.2 - 2) ^ 2))
  have hfun : cmPhi e x = (fun y => x.1 - x.2.2 * Real.log (1 + y ^ 2)) +
      fun y => (x.2.2 - 2) ^ 2 * ceG (e.ofLp 0) y := by
    funext y; rfl
  rw [hfun]
  convert this using 1
  ring

lemma abs_div_one_add_sq_le (s : ℝ) : |s| / (1 + s ^ 2) ≤ 2 / (1 + |s|) := by
  have h1 : 0 < 1 + s ^ 2 := by positivity
  have h2 : 0 < 1 + |s| := by positivity
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [sq_abs s, abs_nonneg s, sq_nonneg (|s| - 1)]

lemma abs_base_grad_le {β : ℝ} (hβ : |β| ≤ 3) (s : ℝ) :
    |-β * (2 * s / (1 + s ^ 2))| ≤ 12 / (1 + |s|) := by
  have h1 : 0 < 1 + s ^ 2 := by positivity
  rw [abs_mul, abs_neg, abs_div, abs_mul, abs_two, abs_of_pos h1]
  have h2 := abs_div_one_add_sq_le s
  have h3 : 0 ≤ |s| / (1 + s ^ 2) := by positivity
  calc |β| * (2 * |s| / (1 + s ^ 2)) = |β| * 2 * (|s| / (1 + s ^ 2)) := by ring
    _ ≤ 3 * 2 * (2 / (1 + |s|)) := by gcongr
    _ = 12 / (1 + |s|) := by ring

/-- **Assumption K(i) holds for every `η ∈ H`** (each `f_{·,η}` with its own constants). -/
theorem cm_centAssKi {e : P3Vec 1} (he : e ∈ cmH) : centAssKi (cmL e) cmU γ0 := by
  have ht := abs_ofLp_le_one he
  have base : centAssKi (nL (d := 1) e₁) cmU γ0 :=
    ncentAssKi (by rw [e₁_ofLp]; norm_num) (by norm_num) le_rfl (by norm_num)
  obtain ⟨hβm, ⟨c, C, hc, hb⟩, -, -⟩ := base
  refine ⟨hβm, ⟨c * exp (-1), C * exp 1, by positivity, fun x hx ω => ?_⟩, fun x hx =>
    ⟨contDiff_cmL_w e x, contDiff_pd_cmL e x eTau, fun j => j.elim0, contDiff_pd_cmL e x eBe⟩, ?_⟩
  · have hp : |(x.2.2 - 2) ^ 2 * ceG (e.ofLp 0) (ω 0)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have := abs_ceG_le_one ht (ω 0)
      nlinarith [cmU_sq_le hx, abs_nonneg (ceG (e.ofLp 0) (ω 0)), sq_nonneg (x.2.2 - 2)]
    have hexp : exp (cmL e x ω) = exp (nL (d := 1) e₁ x ω) * exp ((x.2.2 - 2) ^ 2 * ceG (e.ofLp 0) (ω 0)) := by
      rw [← Real.exp_add]; rfl
    have hlo : exp (-1) ≤ exp ((x.2.2 - 2) ^ 2 * ceG (e.ofLp 0) (ω 0)) :=
      Real.exp_le_exp.2 (by linarith [(abs_le.1 hp).1])
    have hhi : exp ((x.2.2 - 2) ^ 2 * ceG (e.ofLp 0) (ω 0)) ≤ exp 1 :=
      Real.exp_le_exp.2 (by linarith [(abs_le.1 hp).2])
    obtain ⟨hb1, hb2⟩ := hb x hx ω
    rw [hexp]
    constructor
    · calc c * exp (-1) * (1 + Partials19b.eNorm ω) ^ (-2 * x.2.2)
          = c * (1 + Partials19b.eNorm ω) ^ (-2 * x.2.2) * exp (-1) := by ring
        _ ≤ exp (nL (d := 1) e₁ x ω) * exp ((x.2.2 - 2) ^ 2 * ceG (e.ofLp 0) (ω 0)) :=
          mul_le_mul hb1 hlo (exp_pos _).le (exp_pos _).le
    · calc exp (nL (d := 1) e₁ x ω) * exp ((x.2.2 - 2) ^ 2 * ceG (e.ofLp 0) (ω 0))
          ≤ C * (1 + Partials19b.eNorm ω) ^ (-2 * x.2.2) * exp 1 :=
            mul_le_mul hb2 hhi (exp_pos _).le ((exp_pos _).le.trans hb2)
        _ = C * exp 1 * (1 + Partials19b.eNorm ω) ^ (-2 * x.2.2) := by ring
  · obtain ⟨Ct, hCt⟩ := ceGw_bound (e.ofLp 0)
    refine ⟨12 + 2 * |Ct|, fun x hx ω => ⟨?_, fun j => j.elim0, ?_⟩⟩
    · rw [cmL_eq, gradNorm_one (hasDerivAt_cmPhi e x (ω 0)), wEnv_one_one]
      have hβ : |x.2.2| ≤ 3 := by
        obtain ⟨h1, h2⟩ := cmU_beta hx; rw [abs_le]; constructor <;> linarith
      have h1 := abs_base_grad_le hβ (ω 0)
      have h2 := hCt (ω 0)
      have h3 := cmU_sq_le hx
      have hpos : 0 < 1 + |ω 0| := by positivity
      have h4 : (x.2.2 - 2) ^ 2 * |ceGw (e.ofLp 0) (ω 0)| ≤ |Ct| / (1 + |ω 0|) := by
        have : |ceGw (e.ofLp 0) (ω 0)| ≤ |Ct| / (1 + |ω 0|) :=
          h2.trans (div_le_div_of_nonneg_right (le_abs_self Ct) hpos.le)
        calc (x.2.2 - 2) ^ 2 * |ceGw (e.ofLp 0) (ω 0)| ≤ 1 * (|Ct| / (1 + |ω 0|)) :=
              mul_le_mul h3 this (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      calc |-x.2.2 * (2 * ω 0 / (1 + ω 0 ^ 2)) + (x.2.2 - 2) ^ 2 * ceGw (e.ofLp 0) (ω 0)|
          ≤ |-x.2.2 * (2 * ω 0 / (1 + ω 0 ^ 2))| + |(x.2.2 - 2) ^ 2 * ceGw (e.ofLp 0) (ω 0)| := abs_add_le _ _
        _ ≤ 12 / (1 + |ω 0|) + |Ct| / (1 + |ω 0|) := by
            have h4' : |(x.2.2 - 2) ^ 2 * ceGw (e.ofLp 0) (ω 0)| ≤ |Ct| / (1 + |ω 0|) := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact h4
            exact add_le_add h1 h4'
        _ ≤ (12 + 2 * |Ct|) * (1 / (1 + |ω 0|)) := by
            rw [← add_div, mul_one_div]
            exact div_le_div_of_nonneg_right (by linarith [abs_nonneg Ct]) hpos.le
    · have hf : (fun ω => pd (cmL e) x eBe ω + Real.log (1 + nsq ω)) =
          fun ω : Fin 1 → ℝ => (fun s => 2 * (x.2.2 - 2) * ceG (e.ofLp 0) s) (ω 0) := by
        funext ω; exact pd_cmL_eBe e x ω
      rw [hf, gradNorm_one ((hasDerivAt_ceG_w (e.ofLp 0) (ω 0)).const_mul (2 * (x.2.2 - 2))), wEnv_one_one]
      have hpos : 0 < 1 + |ω 0| := by positivity
      have h2 : |ceGw (e.ofLp 0) (ω 0)| ≤ |Ct| / (1 + |ω 0|) :=
        (hCt (ω 0)).trans (div_le_div_of_nonneg_right (le_abs_self Ct) hpos.le)
      have h3 := cmU_abs_le hx
      rw [abs_mul, abs_mul, abs_two]
      have h5 : 0 ≤ |Ct| / (1 + |ω 0|) := by positivity
      calc 2 * |x.2.2 - 2| * |ceGw (e.ofLp 0) (ω 0)| ≤ 2 * 1 * (|Ct| / (1 + |ω 0|)) := by gcongr
        _ ≤ (12 + 2 * |Ct|) * (1 / (1 + |ω 0|)) := by
            rw [mul_one_div, mul_one, mul_div_assoc']
            exact div_le_div_of_nonneg_right (by linarith) hpos.le

/-- **G2 fails**: no `ω`-gradient constant of K(i) is uniform over `η ∈ H`. -/
theorem cm_not_G2 :
    ¬ ∃ Cg : ℝ, ∀ e ∈ cmH, ∀ x ∈ cmU, ∀ ω, Partials19b.gradNorm (cmL e x) ω ≤ Cg * Partials19b.wEnv 1 ω := by
  rintro ⟨Cg, hC⟩
  obtain ⟨s, hsM, hs1, hlow⟩ := ceGw_large (max 60 (12 * |Cg| + 1))
  have hs60 : 60 ≤ s := (le_max_left _ _).trans hsM
  have hsC : 12 * |Cg| + 1 ≤ s := (le_max_right _ _).trans hsM
  have hspos : 0 < s := by linarith
  set x : Jet 0 := ((0 : ℝ), (0 : Fin 0 → ℝ), (5 / 2 : ℝ)) with hxdef
  have hx : x ∈ cmU := ⟨⟨by norm_num [hxdef], by norm_num [hxdef]⟩, trivial, by norm_num [hxdef], by norm_num [hxdef]⟩
  set e : P3Vec 1 := (1 / s) • e₁ with hedef
  have heo : e.ofLp 0 = 1 / s := by simp [hedef, e₁]
  have he : e ∈ cmH := by
    have hn : ‖e₁‖ = 1 := by simp [e₁]
    simp only [cmH, Metric.mem_closedBall, dist_zero_right, hedef, norm_smul, hn, mul_one, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.2 hspos)]
    rw [div_le_one hspos]; linarith
  set ω : Fin 1 → ℝ := fun _ => s with hωdef
  have h := hC e he x hx ω
  rw [cmL_eq, gradNorm_one (hasDerivAt_cmPhi e x (ω 0)), wEnv_one_one, heo] at h
  have hω0 : ω 0 = s := rfl
  rw [hω0] at h
  have hxb : x.2.2 = 5 / 2 := rfl
  rw [hxb] at h
  -- lower bound
  have hA : |-(5 / 2 : ℝ) * (2 * s / (1 + s ^ 2))| ≤ 1 / 12 := by
    have h1 : 0 < 1 + s ^ 2 := by positivity
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2), abs_of_pos (by positivity)]
    rw [show (5 / 2 : ℝ) * (2 * s / (1 + s ^ 2)) = 5 * s / (1 + s ^ 2) by ring, div_le_iff₀ h1]
    nlinarith
  have hB : (1 : ℝ) / 6 ≤ |(5 / 2 - 2 : ℝ) ^ 2 * ceGw (1 / s) s| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), show (5 / 2 - 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    linarith
  have hlow' : (1 : ℝ) / 12 ≤ |-(5 / 2 : ℝ) * (2 * s / (1 + s ^ 2)) + (5 / 2 - 2) ^ 2 * ceGw (1 / s) s| := by
    have := abs_sub (-(5 / 2 : ℝ) * (2 * s / (1 + s ^ 2)) + (5 / 2 - 2) ^ 2 * ceGw (1 / s) s)
      (-(5 / 2 : ℝ) * (2 * s / (1 + s ^ 2)))
    rw [add_sub_cancel_left] at this
    linarith
  have hup : Cg * (1 / (1 + |s|)) < 1 / 12 := by
    rw [abs_of_pos hspos, mul_one_div, div_lt_iff₀ (by linarith)]
    have := le_abs_self Cg
    nlinarith
  linarith

/-- The model at `η₀ = 0` is the Matérn model `τ - β log(1+|ω|²)` (the perturbation vanishes), so the hypotheses of
thm:jointbeta that concern `f_{·,η₀}` only (Assumption G, K(ii), K(iii)) are those of the Matérn model. -/
theorem cmL_eta0 : cmL 0 = nL (d := 1) e₁ := by
  funext x ω; simp [cmL, ceG, ceA]

/-- **G2 is not implied by the other uniformity hypotheses of thm:jointbeta** (supp/part3.tex l.775): a model
satisfying Assumption H with constants independent of `η` (`AssHSU`), `|∂²_η log f| ≤ Cw_{γ'}` (`AssH2S`), `H`
compact convex with nonempty interior, Assumption K(i) for every `η ∈ H`, equal to the Matérn model at `η₀`, for
which `hKunifEta` (G2) fails. -/
theorem cm_counterexample :
    AssHSU cmL cmX0 cmU γ0 cmH cmH' 0 1 16 cmdηL cmdηpd ∧ AssH2S cmL cmU cmH' 1 40 cmdηL cmd2ηL ∧
    Convex ℝ cmH ∧ (interior cmH).Nonempty ∧ IsOpen cmU ∧ Convex ℝ cmU ∧ cmX0 ∈ cmU ∧
    (∀ e ∈ cmH, centAssKi (cmL e) cmU γ0) ∧ cmL 0 = nL (d := 1) e₁ ∧
    ¬ ∃ Cg : ℝ, ∀ e ∈ cmH, ∀ x ∈ cmU, ∀ ω, Partials19b.gradNorm (cmL e x) ω ≤ Cg * Partials19b.wEnv 1 ω :=
  ⟨cm_assHSU, cm_assH2S, convex_closedBall _ _, ⟨0, by
    rw [cmH, interior_closedBall _ one_ne_zero]; exact Metric.mem_ball_self one_pos⟩,
    nUb_isOpen _ _ _ _, nUb_convex _ _ _ _, nX0_mem_nUb one_pos one_pos, fun e he => cm_centAssKi he,
    cmL_eta0, cm_not_G2⟩

end MLEJets.Bridge.KunifCounter

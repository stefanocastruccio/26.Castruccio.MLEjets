import MLEJets.Bridge.MaternAllTruth_55i
import MLEJets.Bridge.MaternTBAux_55i
import MLEJets.NlBetaAffLinkWide

/-!
# `ass:nlbeta`, `ass:F` for the Matérn family with the range as nuisance, `d ≤ 3`, every truth

`ℓ_{(τ,β),a}(ω) = τ − β log(a + |ω|²)`: jet `(τ, β)`, nuisance `a` (squared inverse range), `γ' = 2` (`Example
ex:materndle3`). `2γ' = 4 > d` holds exactly when `d ≤ 3`; for `d ≥ 4` the range is a jet coordinate
(`MaternAllTruth_55i`). Any box `Θ = [θlo, θhi]`, `θlo_β > d/2`, any truth in its interior, any `H = {a ∈ [αlo, αhi]}`,
`αlo > 0`, any true `a₀ ∈ H`.

* `MaternTB_55i`: `P` is this family on `Θ' × H'`; `Dℓ_eq_55i`, `DηM_55i` (nuisance score), its bounds;
* `pkg_tb_55i`: `NlBetaAss_52m`, `pkg2_tb_55i`: `NlBetaAssH2_53o`, `quNearF3w_tb_55i`;
* `famD3_55i`, **`matern_pkg_d3_55i`**.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R55i

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1 MLEJets.NlBeta GaussianLean.Skeleton
open MLEJets.Bridge.MaternNlBetaR52t MLEJets.Bridge.MaternNlBetaR53c

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `((τ,β), a) ↦ (τ, a, β)`. -/
def emb_55i (θ : Fin 2 → ℝ) (η : P2Vec 1) : Fin 3 → ℝ := ![θ 0, η 0, θ 1]

lemma emb0_55i (θ : Fin 2 → ℝ) (η : P2Vec 1) : emb_55i θ η 0 = θ 0 := rfl
lemma emb1_55i (θ : Fin 2 → ℝ) (η : P2Vec 1) : emb_55i θ η 1 = η 0 := rfl
lemma emb2_55i (θ : Fin 2 → ℝ) (η : P2Vec 1) : emb_55i θ η 2 = θ 1 := rfl

lemma mEll_emb_55i (θ : Fin 2 → ℝ) (η : P2Vec 1) (ω : E) :
    mEll (emb_55i θ η) ω = θ 0 - θ 1 * Real.log (η 0 + ‖ω‖ ^ 2) := rfl

/-- **`P` is the Matérn family with jet `(τ, β)` and nuisance `a` on `Θ' × H'`.** -/
structure MaternTB_55i (P : NlBetaFamily 2 1 d) (Θ' : Set (Fin 2 → ℝ)) (H' : Set (P2Vec 1)) : Prop where
  iτ : P.iτ = 0
  iβ : P.iβ = 1
  openΘ : IsOpen Θ'
  openH : IsOpen H'
  memΘ : P.ϑ0 ∈ Θ'
  memH : P.η0 ∈ H'
  a_pos : ∀ η ∈ H', 0 < η 0
  ell : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω, P.ℓ θ η ω = mEll (emb_55i θ η) ω

/-- The coordinate form on `ℝ¹`. -/
def π0_55i : P2Vec 1 →L[ℝ] ℝ := EuclideanSpace.proj 0

@[simp] lemma π0_apply_55i (v : P2Vec 1) : π0_55i v = v 0 := rfl

lemma norm_p2vec1_55i (v : P2Vec 1) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

lemma norm_π0_le_55i : ‖π0_55i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [π0_apply_55i, Real.norm_eq_abs, norm_p2vec1_55i, one_mul]

/-- The nuisance score `∂_aℓ = −β/(a + |ω|²)`. -/
def DηM_55i (θ : Fin 2 → ℝ) (η : P2Vec 1) (ω : E) : P2Vec 1 →L[ℝ] ℝ := (-(θ 1 / (η 0 + ‖ω‖ ^ 2))) • π0_55i

/-- The jet score. -/
def DθM_55i (η : P2Vec 1) (ω : E) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 -
    Real.log (η 0 + ‖ω‖ ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1

lemma DθM_apply_55i (η : P2Vec 1) (ω : E) (v : Fin 2 → ℝ) :
    DθM_55i η ω v = v 0 - Real.log (η 0 + ‖ω‖ ^ 2) * v 1 := by simp [DθM_55i]

lemma jointD_55i (θ : Fin 2 → ℝ) (η : P2Vec 1) (ω : E) (hη : 0 < η 0) :
    HasFDerivAt (fun z : (Fin 2 → ℝ) × P2Vec 1 => mEll (emb_55i z.1 z.2) ω)
      ((DθM_55i η ω).coprod (DηM_55i θ η ω)) (θ, η) := by
  have hX : 0 < η 0 + ‖ω‖ ^ 2 := by positivity
  have h0 : HasFDerivAt (fun z : (Fin 2 → ℝ) × P2Vec 1 => z.1 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp (ContinuousLinearMap.fst ℝ _ _)) (θ, η) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (P2Vec 1))).hasFDerivAt
  have h1 : HasFDerivAt (fun z : (Fin 2 → ℝ) × P2Vec 1 => z.1 1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp (ContinuousLinearMap.fst ℝ _ _)) (θ, η) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (P2Vec 1))).hasFDerivAt
  have h2 : HasFDerivAt (fun z : (Fin 2 → ℝ) × P2Vec 1 => z.2 0 + ‖ω‖ ^ 2)
      (π0_55i.comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (P2Vec 1))) (θ, η) :=
    (π0_55i.comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (P2Vec 1))).hasFDerivAt.add_const _
  have h := h0.sub (h1.mul (h2.log hX.ne'))
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [DθM_apply_55i, DηM_55i]
  field_simp
  ring

namespace MaternTB_55i

variable {P : NlBetaFamily 2 1 d} {Θ' : Set (Fin 2 → ℝ)} {H' : Set (P2Vec 1)}

lemma β0_eq_55i (h : MaternTB_55i P Θ' H') : P.β0 = P.ϑ0 1 := by rw [← P.β0_eq, h.iβ]

lemma ev_55i (h : MaternTB_55i P Θ' H') {θ : Fin 2 → ℝ} (hθ : θ ∈ Θ') {η : P2Vec 1} (hη : η ∈ H') (ω : E) :
    (fun z : (Fin 2 → ℝ) × P2Vec 1 => P.ℓ z.1 z.2 ω) =ᶠ[𝓝 (θ, η)] fun z => mEll (emb_55i z.1 z.2) ω :=
  Filter.eventually_of_mem ((h.openΘ.prod h.openH).mem_nhds ⟨hθ, hη⟩) fun z hz => h.ell z.1 hz.1 z.2 hz.2 ω

/-- The score of `P` on `Θ' × H'`. -/
theorem Dℓ_eq_55i (h : MaternTB_55i P Θ' H') {θ : Fin 2 → ℝ} (hθ : θ ∈ Θ') {η : P2Vec 1} (hη : η ∈ H') (ω : E) :
    P.Dℓ θ η ω = DθM_55i η ω := by
  have h1 := P.d1 θ η ω
  have h2 := ((jointD_55i θ η ω (h.a_pos η hη)).congr_of_eventuallyEq (h.ev_55i hθ hη ω)).comp θ
    ((hasFDerivAt_id θ).prodMk (hasFDerivAt_const η θ))
  refine h1.unique (h2.congr_fderiv ?_)
  ext v; simp

lemma Dℓτ_55i (h : MaternTB_55i P Θ' H') {θ : Fin 2 → ℝ} (hθ : θ ∈ Θ') {η : P2Vec 1} (hη : η ∈ H') (ω : E) :
    P.Dℓ θ η ω (Pi.single 0 1) = 1 := by rw [h.Dℓ_eq_55i hθ hη, DθM_apply_55i]; simp

lemma Dℓβ_55i (h : MaternTB_55i P Θ' H') {θ : Fin 2 → ℝ} (hθ : θ ∈ Θ') {η : P2Vec 1} (hη : η ∈ H') (ω : E) :
    P.Dℓ θ η ω (Pi.single 1 1) = -Real.log (η 0 + ‖ω‖ ^ 2) := by rw [h.Dℓ_eq_55i hθ hη, DθM_apply_55i]; simp

theorem jointD_P_55i (h : MaternTB_55i P Θ' H') {θ : Fin 2 → ℝ} (hθ : θ ∈ Θ') {η : P2Vec 1} (hη : η ∈ H') (ω : E) :
    HasFDerivAt (fun z : (Fin 2 → ℝ) × P2Vec 1 => P.ℓ z.1 z.2 ω)
      ((P.Dℓ θ η ω).coprod (DηM_55i θ η ω)) (θ, η) := by
  rw [h.Dℓ_eq_55i hθ hη]
  exact (jointD_55i θ η ω (h.a_pos η hη)).congr_of_eventuallyEq (h.ev_55i hθ hη ω)

end MaternTB_55i

lemma norm_smul_π0_le_55i {c B : ℝ} (h : |c| ≤ B) : ‖c • π0_55i‖ ≤ B := by
  rw [norm_smul, Real.norm_eq_abs]
  calc |c| * ‖π0_55i‖ ≤ |c| * 1 := mul_le_mul_of_nonneg_left norm_π0_le_55i (abs_nonneg _)
    _ ≤ B := by rw [mul_one]; exact h

lemma wP_nn_55i (g : ℝ) (ω : E) : 0 ≤ GaussianLean.R1.wP g ω := by unfold GaussianLean.R1.wP; positivity

lemma DηM_le_55i {al B : ℝ} (hal : 0 < al) {θ : Fin 2 → ℝ} {η : P2Vec 1} (ha : al ≤ η 0) (hB : |θ 1| ≤ B) (ω : E) :
    ‖DηM_55i θ η ω‖ ≤ B * (2 * (1 + 1 / al)) * GaussianLean.R1.wP 2 ω := by
  have hX : 0 < η 0 + ‖ω‖ ^ 2 := by have := hal.trans_le ha; positivity
  refine norm_smul_π0_le_55i ?_
  rw [abs_neg, abs_div, abs_of_pos hX, div_eq_mul_one_div, mul_assoc]
  exact mul_le_mul hB (inv_le_wP2 hal ha ω) (by positivity) ((abs_nonneg _).trans hB)

/-- `∂_a∂_β`. -/
lemma mixed_55i {al : ℝ} (hal : 0 < al) {η : P2Vec 1} (ha : al ≤ η 0) (ω : E) :
    HasFDerivAt (fun e : P2Vec 1 => -Real.log (e 0 + ‖ω‖ ^ 2)) ((-(1 / (η 0 + ‖ω‖ ^ 2))) • π0_55i) η ∧
      ‖(-(1 / (η 0 + ‖ω‖ ^ 2))) • π0_55i‖ ≤ 2 * (1 + 1 / al) * GaussianLean.R1.wP 2 ω := by
  have hX : 0 < η 0 + ‖ω‖ ^ 2 := by have := hal.trans_le ha; positivity
  constructor
  · have h : HasFDerivAt (fun e : P2Vec 1 => e 0 + ‖ω‖ ^ 2) π0_55i η := π0_55i.hasFDerivAt.add_const _
    refine (h.log hX.ne').neg.congr_fderiv ?_
    rw [one_div]; ext v; simp
  · refine norm_smul_π0_le_55i ?_
    rw [abs_neg, abs_of_pos (by positivity)]
    exact inv_le_wP2 hal ha ω

/-- `∂²_a`. -/
lemma etaEta_55i {al B : ℝ} (hal : 0 < al) {θ : Fin 2 → ℝ} {η : P2Vec 1} (ha : al ≤ η 0) (hB : |θ 1| ≤ B) (ω : E) :
    ∃ G : P2Vec 1 →L[ℝ] (P2Vec 1 →L[ℝ] ℝ), HasFDerivAt (fun e => DηM_55i θ e ω) G η ∧
      ‖G‖ ≤ B * (1 / al) * (2 * (1 + 1 / al)) * GaussianLean.R1.wP 2 ω := by
  have ha0 := hal.trans_le ha
  have hX : 0 < η 0 + ‖ω‖ ^ 2 := by positivity
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have h : HasFDerivAt (fun e : P2Vec 1 => e 0 + ‖ω‖ ^ 2) π0_55i η := π0_55i.hasFDerivAt.add_const _
  have hinv := (hasDerivAt_inv hX.ne').comp_hasFDerivAt η h
  have hc := (hinv.const_mul (-(θ 1))).smul_const π0_55i
  refine ⟨_, hc.congr_of_eventuallyEq (Eventually.of_forall fun e => ?_), ?_⟩
  · simp only [DηM_55i, Function.comp]; congr 1; rw [div_eq_mul_inv]; ring
  · refine (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans ?_
    have h1 : ‖(-(θ 1)) • ((-((η 0 + ‖ω‖ ^ 2) ^ 2)⁻¹) • π0_55i)‖ ≤
        B * (1 / al) * (2 * (1 + 1 / al)) * GaussianLean.R1.wP 2 ω := by
      rw [smul_smul]
      refine norm_smul_π0_le_55i ?_
      have hi := inv_le_wP2 hal ha ω
      have hi2 : 1 / (η 0 + ‖ω‖ ^ 2) ≤ 1 / al := one_div_le_one_div_of_le hal (by nlinarith [sq_nonneg ‖ω‖])
      have e : |-(θ 1) * -((η 0 + ‖ω‖ ^ 2) ^ 2)⁻¹| =
          |θ 1| * ((1 / (η 0 + ‖ω‖ ^ 2)) * (1 / (η 0 + ‖ω‖ ^ 2))) := by
        rw [neg_mul_neg, abs_mul, abs_of_pos (by positivity : 0 < ((η 0 + ‖ω‖ ^ 2) ^ 2)⁻¹)]
        congr 1; field_simp
      rw [e]
      calc _ ≤ B * ((1 / al) * (2 * (1 + 1 / al) * GaussianLean.R1.wP 2 ω)) :=
            mul_le_mul hB (mul_le_mul hi2 hi (by positivity) (by positivity)) (by positivity) hB0
        _ = _ := by ring
    calc _ ≤ B * (1 / al) * (2 * (1 + 1 / al)) * GaussianLean.R1.wP 2 ω * 1 :=
          mul_le_mul h1 norm_π0_le_55i (norm_nonneg _) (by have := wP_nn_55i 2 ω; positivity)
      _ = _ := mul_one _

/-- The nuisance sets. -/
def HI_55i (lo hi : ℝ) : Set (P2Vec 1) := {η | η 0 ∈ Icc lo hi}
def HO_55i (lo hi : ℝ) : Set (P2Vec 1) := {η | η 0 ∈ Ioo lo hi}

lemma HI_compact_55i (lo hi : ℝ) : IsCompact (HI_55i lo hi) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage π0_55i.continuous) ?_
  refine isBounded_iff_forall_norm_le.2 ⟨|lo| + |hi|, fun η hη => ?_⟩
  rw [norm_p2vec1_55i, abs_le]
  have h1 := neg_abs_le lo
  have h2 := le_abs_self hi
  have h3 := abs_nonneg lo
  have h4 := abs_nonneg hi
  exact ⟨by linarith [hη.1], by linarith [hη.2]⟩

lemma HO_open_55i (lo hi : ℝ) : IsOpen (HO_55i lo hi) := isOpen_Ioo.preimage π0_55i.continuous
lemma HI_convex_55i (lo hi : ℝ) : Convex ℝ (HI_55i lo hi) := (convex_Icc lo hi).linear_preimage π0_55i.toLinearMap
lemma HO_convex_55i (lo hi : ℝ) : Convex ℝ (HO_55i lo hi) := (convex_Ioo lo hi).linear_preimage π0_55i.toLinearMap

set_option maxHeartbeats 8000000 in
/-- **The full package for the Matérn family with the range as nuisance** (`d ≤ 3`). -/
theorem pkg_tb_55i {P : NlBetaFamily 2 1 d} {lo hi lo' hi' : Fin 2 → ℝ} {αlo αhi al au : ℝ}
    (hM : MaternTB_55i P (obox_55i lo' hi') (HO_55i al au))
    (hd : 1 ≤ d) (hd3 : d ≤ 3) (hlo : ∀ i, lo' i < lo i) (hhi : ∀ i, hi i < hi' i)
    (hϑ : ∀ i, lo i < P.ϑ0 i ∧ P.ϑ0 i < hi i) (hη : P.η0 ∈ HI_55i αlo αhi)
    (hal : 0 < al) (hal' : al < αlo) (hau' : αhi < au) (hb : (d : ℝ) < 2 * lo' 1) :
    ∃ c C : ℝ, P.NlBetaAssH2_53o (Icc lo hi) (obox_55i lo' hi') (HI_55i αlo αhi) (HO_55i al au) (lo' 1) (hi' 1)
      (fun _ => 0) 2 (fun _ _ _ _ => 0) DηM_55i c C := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd3' : (d : ℝ) ≤ 3 := by exact_mod_cast hd3
  have hlohi : ∀ i, lo' i < hi' i := fun i => by linarith [hlo i, hhi i, (hϑ i).1, (hϑ i).2]
  have hbl : 0 < lo' 1 := by linarith
  have hbu : 0 < hi' 1 := hbl.trans (hlohi 1)
  have ha00 : 0 < P.η0 0 := hM.a_pos _ hM.memH
  have hau : 0 < au := by linarith [hη.1, hη.2]
  have hβ0e : P.β0 = P.ϑ0 1 := hM.β0_eq_55i
  have hβ0 : 0 < P.ϑ0 1 := by linarith [hlo 1, (hϑ 1).1]
  have hsub : Icc lo hi ⊆ obox_55i lo' hi' := fun θ hθ => mem_obox_55i.2 fun i =>
    ⟨(hlo i).trans_le (hθ.1 i), (hθ.2 i).trans_lt (hhi i)⟩
  have hsubH : HI_55i αlo αhi ⊆ HO_55i al au := fun η h => ⟨hal'.trans_le h.1, h.2.trans_lt hau'⟩
  have hA : ∀ θ ∈ obox_55i lo' hi', 0 ≤ θ 1 ∧ θ 1 ≤ hi' 1 ∧ lo' 0 ≤ θ 0 ∧ θ 0 ≤ hi' 0 ∧
      |θ 1| ≤ hi' 1 := fun θ hθ => by
    have h := mem_obox_55i.1 hθ
    have h2 : 0 ≤ θ 1 := hbl.le.trans (h 1).1.le
    exact ⟨h2, (h 1).2.le, (h 0).1.le, (h 0).2.le, by rw [abs_of_nonneg h2]; exact (h 1).2.le⟩
  have hη0a : P.η0 0 ≤ au := hM.memH.2.le
  obtain ⟨cs, hcs, hsep⟩ := matern_sep_52t (d := d) (θ0 := emb_55i P.ϑ0 P.η0)
    (Θ := {t | 0 < t 1 ∧ t 1 ≤ au ∧ |t 2| ≤ hi' 1}) (au := au) (B := hi' 1) hd
    ⟨ha00, hη0a⟩ hβ0 (fun θ h => h)
  obtain ⟨CQ, hCQ, hquad⟩ := quad_tb_55i (d := d) hd ha00
  obtain ⟨Ce, hCe⟩ : ∃ Ce : ℝ, Ce = 2 + Real.log 4 + Real.log (1 + P.η0 0) := ⟨_, rfl⟩
  have hCe1 : 1 ≤ Ce := by
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    have := Real.log_nonneg (by linarith : (1:ℝ) ≤ 1 + P.η0 0)
    linarith
  set cT := Real.exp (lo' 0) * max au 1 ^ (-(hi' 1)) with hcTdef
  have hcT : 0 < cT := by
    have : 0 < max au 1 := lt_max_of_lt_right one_pos
    positivity
  set cg := 1 / (Ce ^ 2 * CQ) with hcg
  have hcg0 : 0 < cg := by positivity
  set c : ℝ := min (min cT cs) cg
  have hc0 : 0 < c := lt_min (lt_min hcT hcs) hcg0
  have hc1 : c ≤ cT := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ cs := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ cg := min_le_right _ _
  have hmin : 0 < min 1 al := lt_min one_pos hal
  have hmin' : 0 < min al 1 := lt_min hal one_pos
  set C1 := Real.exp (hi' 0) * (2 / min al 1) ^ (hi' 1)
  set C2 := (1 + au) / min 1 al
  set C3 := hi' 1 * (2 * (1 + 1 / al))
  set C4 := hi' 1 * (1 / al) * (2 * (1 + 1 / al))
  set C5 := 2 * (1 + 1 / al)
  set C6 := 2 * hi' 1 * (2 + 1 / al)
  have h1 : 0 ≤ C1 := by positivity
  have h2 : 0 ≤ C2 := by positivity
  have h3 : 0 ≤ C3 := by positivity
  have h4 : 0 ≤ C4 := by positivity
  have h5 : 0 ≤ C5 := by positivity
  have h6 : 0 ≤ C6 := by positivity
  refine ⟨c, C1 + C2 + C3 + C4 + C5 + C6, ?_⟩
  set C := C1 + C2 + C3 + C4 + C5 + C6 with hC
  have hC0 : 0 ≤ C := by positivity
  have hw : ∀ (g : ℝ) (ω : E), 0 ≤ GaussianLean.R1.wP g ω := wP_nn_55i
  have h2c : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
  have hvac : ∀ j : Fin 2, j ≠ P.iτ → j ≠ P.iβ → False := fun j hj1 hj2 => by
    rw [hM.iτ] at hj1; rw [hM.iβ] at hj2; exact (h2c j).elim hj1 hj2
  have hmix : ∀ θ ∈ obox_55i lo' hi', ∀ η ∈ HO_55i al au, ∀ (ω : E) (a : Fin 2), ∃ G : P2Vec 1 →L[ℝ] ℝ,
      HasFDerivAt (fun e => P.Dℓ θ e ω (Pi.single a 1)) G η ∧ ‖G‖ ≤ C * GaussianLean.R1.wP 2 ω := by
    intro θ hθ η hη' ω a
    have hev := hM.openH.mem_nhds hη'
    rcases h2c a with rfl | rfl
    · exact ⟨0, (hasFDerivAt_const (1 : ℝ) η).congr_of_eventuallyEq
        (Filter.eventually_of_mem hev fun e he => hM.Dℓτ_55i hθ he ω), by
          rw [norm_zero]; exact mul_nonneg hC0 (hw _ _)⟩
    · obtain ⟨hd', hn⟩ := mixed_55i (d := d) hal hη'.1.le ω
      exact ⟨_, hd'.congr_of_eventuallyEq (Filter.eventually_of_mem hev fun e he => hM.Dℓβ_55i hθ he ω),
        hn.trans (mul_le_mul_of_nonneg_right (by linarith) (hw _ _))⟩
  have hDηC : ∀ θ ∈ obox_55i lo' hi', ∀ η ∈ HO_55i al au, ∀ ω : E,
      ‖DηM_55i θ η ω‖ ≤ C * GaussianLean.R1.wP 2 ω := fun θ hθ η hη' ω =>
    (DηM_le_55i hal hη'.1.le (hA θ hθ).2.2.2.2 ω).trans (mul_le_mul_of_nonneg_right (by linarith) (hw _ _))
  have hbase : P.NlBetaAss_52m (Icc lo hi) (obox_55i lo' hi') (HI_55i αlo αhi) (HO_55i al au) (lo' 1) (hi' 1)
      (fun _ => 0) 2 (fun _ _ _ _ => 0) c C := {
    box := ⟨_, _, rfl⟩
    mem_int := mem_int_Icc_55i hϑ
    sub := hsub
    isOpen' := obox_open_55i _ _
    convex' := obox_convex_55i _ _
    bdd' := obox_bdd_55i _ _
    βrange := fun θ hθ => by
      rw [hM.iβ]; have h := mem_obox_55i.1 hθ 1; exact ⟨h.1.le, h.2.le⟩
    βlo_gt := hb
    Hcpt := HI_compact_55i _ _
    Hconv := HI_convex_55i _ _
    η0mem := hη
    c_pos := hc0
    twoSided := fun θ hθ η hη' ω => by
      obtain ⟨hb0, hb1, ht0, ht1, -⟩ := hA θ hθ
      have h := matern_twoSided_52t (d := d) (θ := emb_55i θ η) hal hη'.1.le hη'.2.le hb0 hb1 ht0 ht1 ω
      rw [hM.iβ, hM.ell θ hθ η hη']
      have hm : 0 ≤ (1 + ‖ω‖) ^ (-(2 * θ 1)) := by positivity
      exact ⟨(mul_le_mul_of_nonneg_right hc1 hm).trans h.1,
        h.2.trans (mul_le_mul_of_nonneg_right (by linarith) hm)⟩
    γ_nonneg := fun _ => le_rfl
    γ_le := fun _ => by have : (0:ℝ) ≤ d := Nat.cast_nonneg d; show (0:ℝ) ≤ (d:ℝ) / 2; linarith
    Fβ := fun θ hθ η hη' ω => by
      obtain ⟨-, -, -, -, hB⟩ := hA θ hθ
      have h := (matern_F1_52t (d := d) (θ := emb_55i θ η) hal hη'.1.le hB ω).1
      rw [mDℓ_beta] at h
      rw [hM.iβ, hM.Dℓβ_55i hθ hη']
      refine h.trans ?_
      have h1' : |1 - η 0| ≤ 1 + au := by
        rw [abs_le]; constructor <;> linarith [hη'.1, hη'.2]
      have : |1 - η 0| / min 1 al ≤ C2 := div_le_div_of_nonneg_right h1' hmin.le
      exact this.trans (by linarith)
    Fj := fun θ hθ η _ j hj1 hj2 ω => (hvac j hj1 hj2).elim
    D2 := fun θ hθ η hη' ω a => by
      have hev := hM.openΘ.mem_nhds hθ
      rcases h2c a with rfl | rfl
      · exact (hasFDerivAt_const (1 : ℝ) θ).congr_of_eventuallyEq
          (Filter.eventually_of_mem hev fun t ht => hM.Dℓτ_55i ht hη' ω)
      · exact (hasFDerivAt_const (-Real.log (η 0 + ‖ω‖ ^ 2)) θ).congr_of_eventuallyEq
          (Filter.eventually_of_mem hev fun t ht => hM.Dℓβ_55i ht hη' ω)
    F2jk := fun θ hθ η _ ω j k hj1 hj2 hk1 hk2 => (hvac j hj1 hj2).elim
    F2jβ := fun θ hθ η _ ω j hj1 hj2 => (hvac j hj1 hj2).elim
    F2ββ := fun θ hθ η _ ω => by simpa using hC0
    D2cont := fun η _ ω a => continuousOn_const
    nuis := ⟨C, 2 * au, { gt := by linarith
                          convex := HO_convex_55i _ _
                          sub := hsubH
                          mem := hM.memH
                          bd := fun η hη' => by
                            rw [norm_p2vec1_55i]
                            show |η 0 - P.η0 0| ≤ _
                            rw [abs_le]; constructor <;> linarith [hη'.1, hη'.2]
                          deriv := fun η hη' ω => ⟨DηM_55i P.ϑ0 η ω, by
                            have h := (hM.jointD_P_55i hM.memΘ hη' ω).comp η
                              ((hasFDerivAt_const P.ϑ0 η).prodMk (hasFDerivAt_id η))
                            refine HasFDerivAt.hasFDerivWithinAt (h.congr_fderiv ?_)
                            ext v; simp, hDηC _ hM.memΘ η hη' ω⟩ }⟩
    nuisMixed := fun η hη' ω a => by
      obtain ⟨G, hG, hGn⟩ := hmix P.ϑ0 hM.memΘ η hη' ω a
      exact ⟨G, hG.hasFDerivWithinAt, hGn⟩
    gradω := fun θ hθ η hη' ω => by
      obtain ⟨hb0, hb1, -, -, -⟩ := hA θ hθ
      obtain ⟨G, hG, hGn⟩ := matern_gradω_52t (d := d) (θ := emb_55i θ η) hal hη'.1.le ω
      have e : P.ℓ θ η = mEll (emb_55i θ η) := funext fun ω => hM.ell θ hθ η hη' ω
      refine ⟨G, e ▸ hG, hGn.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
      rw [emb2_55i, abs_of_nonneg hb0]
      have : 2 * θ 1 * (2 + 1 / al) ≤ C6 := by
        have : 0 ≤ 2 + 1 / al := by positivity
        exact mul_le_mul_of_nonneg_right (by linarith) this
      linarith
    nondeg_b := Eventually.of_forall fun K j hj1 hj2 => (hvac j hj1 hj2).elim
    gram := by
      filter_upwards [hquad, eventually_ge_atTop 1] with K hK hK1 v
      have hK0 : 0 < K := by linarith
      have e0 : ∀ ω : E, P.gramSys_52m K 0 ω = 1 := fun ω => by simp [NlBetaFamily.gramSys_52m, hM.iτ]
      have e1 : ∀ ω : E, P.gramSys_52m K 1 ω = 2 * Real.log K - Real.log (P.η0 0 + ‖ω‖ ^ 2) := fun ω => by
        simp only [NlBetaFamily.gramSys_52m, NlBetaFamily.sβK_52m, hM.iτ, hM.iβ]
        rw [hM.Dℓβ_55i hM.memΘ hM.memH]; simp; ring
      simp only [Fin.sum_univ_two, e0, e1]
      have hband : (NlBetaFamily.bandK_52m (d := d) K) = closedAnnulus 1 K := rfl
      rw [hband]
      have hsubB := closedAnnulus_sub_ball (d := d) (r1 := 1) (le_refl K)
      have i1 : ∫ ω in (closedAnnulus 1 K : Set E), (1 : ℝ) ^ 2 ≤ volume.real {ω : E | ‖ω‖ ≤ K} := by
        simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one]
        exact measureReal_mono hsubB (isCompact_setBall K).measure_lt_top.ne
      have hLc : Continuous fun ω : E => 2 * Real.log K - Real.log (P.η0 0 + ‖ω‖ ^ 2) :=
        continuous_const.sub (continuous_log_add_sq ha00)
      have hEc := continuous_env_55i (d := d) hK0
      have i2 : ∫ ω in (closedAnnulus 1 K : Set E), (2 * Real.log K - Real.log (P.η0 0 + ‖ω‖ ^ 2)) ^ 2 ≤
          Ce ^ 2 * ∫ ω in {ω : E | ‖ω‖ ≤ K}, (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2 := by
        rw [← integral_const_mul]
        refine (setIntegral_mono_on (integrableOn_cont_annulus (hLc.pow 2) _ _)
          (integrableOn_cont_annulus (continuous_const.mul hEc) _ _) (closedAnnulus_measurableSet _ _)
          fun ω hω => ?_).trans (setIntegral_mono_set (integrableOn_cont_ball (continuous_const.mul hEc) K)
            (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Eventually.of_forall fun x hx => hsubB hx))
        have := pow_le_pow_left₀ (abs_nonneg _) (abs_LK_le_env ha00.le hK0 hω.1) 2
        rw [sq_abs, mul_pow, ← hCe] at this
        exact this
      have hq := hK (v 0) (v 1)
      have hvB : 0 ≤ volume.real {ω : E | ‖ω‖ ≤ K} := measureReal_nonneg
      have hsum : v 0 ^ 2 * ∫ ω in (closedAnnulus 1 K : Set E), (1 : ℝ) ^ 2 ≤
          Ce ^ 2 * (v 0 ^ 2 * volume.real {ω : E | ‖ω‖ ≤ K}) := by
        have h' := mul_le_mul_of_nonneg_left i1 (sq_nonneg (v 0))
        have : 1 ≤ Ce ^ 2 := one_le_pow₀ hCe1
        nlinarith [mul_nonneg (sq_nonneg (v 0)) hvB]
      have hsum2 := mul_le_mul_of_nonneg_left i2 (sq_nonneg (v 1))
      set S := v 0 ^ 2 * ∫ ω in (closedAnnulus 1 K : Set E), (1 : ℝ) ^ 2
      set T := v 1 ^ 2 * ∫ ω in (closedAnnulus 1 K : Set E), (2 * Real.log K - Real.log (P.η0 0 + ‖ω‖ ^ 2)) ^ 2
      have hS0 : 0 ≤ S := mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => by positivity)
      have hT0 : 0 ≤ T := mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => by positivity)
      have hG : ∫ ω in (closedAnnulus 1 K : Set E),
          (v 0 * 1 + v 1 * (2 * Real.log K - Real.log (P.η0 0 + ‖ω‖ ^ 2))) ^ 2 =
          ∫ ω in (closedAnnulus 1 K : Set E),
          (v 0 + v 1 * (2 * Real.log K - Real.log (P.η0 0 + ‖ω‖ ^ 2))) ^ 2 := by simp only [mul_one]
      rw [hG]
      set I := ∫ ω in (closedAnnulus 1 K : Set E),
          (v 0 + v 1 * (2 * Real.log K - Real.log (P.η0 0 + ‖ω‖ ^ 2))) ^ 2
      have hST : S + T ≤ Ce ^ 2 * CQ * I := by
        have := mul_le_mul_of_nonneg_left hq (sq_nonneg Ce)
        linarith
      calc c * (S + T) ≤ cg * (S + T) := mul_le_mul_of_nonneg_right hc3 (by linarith)
        _ ≤ cg * (Ce ^ 2 * CQ * I) := mul_le_mul_of_nonneg_left hST hcg0.le
        _ = I := by rw [hcg]; field_simp
    sep := hsep.mono fun K hK θ hθ η hη' hβ a => by
      have hO := hsubH hη'
      rw [hM.iβ, hβ0e] at hβ ⊢
      have h := hK (emb_55i θ η) ⟨hM.a_pos η hO, hO.2.le, (hA θ (hsub hθ)).2.2.2.2⟩ hβ a
      have e : ∀ ω : E, P.ℓ θ η ω - P.ℓ P.ϑ0 P.η0 ω - a = mEll (emb_55i θ η) ω - mEll (emb_55i P.ϑ0 P.η0) ω - a :=
        fun ω => by rw [hM.ell θ (hsub hθ) η hO, hM.ell P.ϑ0 hM.memΘ P.η0 hM.memH]
      simp only [e]
      exact (mul_le_mul_of_nonneg_right hc2 (by positivity)).trans h
    nearID := fun C0 => by
      set M := (hi' 0 - lo' 0) + |C0| * (|Real.log (P.η0 0)| + Real.log 2 + 2) +
        P.ϑ0 1 * ((P.η0 0 - P.η0 0) / P.η0 0)
      refine ⟨Real.exp (-2 * M) / CQ, 1, by positivity, one_pos, ?_⟩
      filter_upwards [hquad, eventually_ge_atTop (max 3 (1 + P.η0 0))] with K hK hKm θ hθ hβ
      have hK3 : 3 ≤ K := (le_max_left _ _).trans hKm
      have hKa : 1 + P.η0 0 ≤ K := (le_max_right _ _).trans hKm
      have hK0 : 0 < K := by linarith
      have hlogK : 1 ≤ Real.log K := by
        rw [Real.le_log_iff_exp_le hK0]
        have := Real.exp_one_lt_d9; linarith
      have hKa2 : P.η0 0 ≤ K ^ 2 := by nlinarith
      rw [hM.iβ, hβ0e] at hβ
      have hbd := fun ω hω => ell_bound_52t (d := d) (θ := emb_55i θ P.η0) (θ0 := emb_55i P.ϑ0 P.η0)
        (al := P.η0 0) (au := P.η0 0) (T := hi' 0 - lo' 0) ha00 le_rfl le_rfl le_rfl le_rfl hβ0 (by
          have h := hA θ (hsub hθ)
          rw [emb0_55i, emb0_55i, abs_le]
          constructor <;> linarith [h.2.2.1, h.2.2.2.1, hlo 0, hhi 0, (hϑ 0).1, (hϑ 0).2]) hK0 hlogK hKa2 hβ ω hω
      have hlow := exp_int_lower_52t (d := d) (θ := emb_55i θ P.η0) (θ0 := emb_55i P.ϑ0 P.η0) ha00 ha00 (K := K)
        (M := M) hbd
      have e : ∀ ω : E, P.ℓ θ P.η0 ω - P.ℓ P.ϑ0 P.η0 ω = mEll (emb_55i θ P.η0) ω - mEll (emb_55i P.ϑ0 P.η0) ω :=
        fun ω => by rw [hM.ell θ (hsub hθ) P.η0 hM.memH, hM.ell P.ϑ0 hM.memΘ P.η0 hM.memH]
      simp only [e]
      set x := θ 0 - P.ϑ0 0 - 2 * (θ 1 - P.ϑ0 1) * Real.log K
      set y := θ 1 - P.ϑ0 1
      have hℓ : ∀ ω : E, mEll (emb_55i θ P.η0) ω - mEll (emb_55i P.ϑ0 P.η0) ω =
          x + y * (2 * Real.log K - Real.log (P.η0 0 + ‖ω‖ ^ 2)) := fun ω => by
        rw [mEll_emb_55i, mEll_emb_55i]; simp only [x, y]; ring
      have hq := hK x y
      have hQK : P.QK_52m (fun _ => 0) K θ = x ^ 2 * volume.real {ω : E | ‖ω‖ ≤ K} +
          y ^ 2 * ∫ ω in {ω : E | ‖ω‖ ≤ K}, (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2 := by
        simp only [NlBetaFamily.QK_52m, NlBetaFamily.centK_52m, NlBetaFamily.envK_52m, hM.iτ, hM.iβ, hβ0e,
          Fin.sum_univ_two]
        simp only [Fin.isValue, ↓reduceIte, one_ne_zero, one_pow, setIntegral_const, smul_eq_mul, mul_one, sub_self,
          mul_zero, zero_mul, sub_zero]
        have ex : θ 0 - 2 * (θ 1 - P.ϑ0 1) * Real.log K - P.ϑ0 0 = x := by simp only [x]; ring
        rw [ex]
      rw [hQK]
      have hcts : Continuous fun ω : E => (mEll (emb_55i θ P.η0) ω - mEll (emb_55i P.ϑ0 P.η0) ω) ^ 2 :=
        ((continuous_mEll ha00).sub (continuous_mEll ha00)).pow 2
      have hmono : ∫ ω in (closedAnnulus 1 K : Set E), (mEll (emb_55i θ P.η0) ω - mEll (emb_55i P.ϑ0 P.η0) ω) ^ 2 ≤
          ∫ ω in {ω : E | ‖ω‖ ≤ K}, (mEll (emb_55i θ P.η0) ω - mEll (emb_55i P.ϑ0 P.η0) ω) ^ 2 :=
        setIntegral_mono_set (integrableOn_cont_ball hcts K) (Eventually.of_forall fun ω => sq_nonneg _)
          (Eventually.of_forall fun ω hω => closedAnnulus_sub_ball (d := d) (le_refl K) hω)
      have hq' : x ^ 2 * volume.real {ω : E | ‖ω‖ ≤ K} +
          y ^ 2 * ∫ ω in {ω : E | ‖ω‖ ≤ K}, (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2 ≤
          CQ * ∫ ω in {ω : E | ‖ω‖ ≤ K}, (mEll (emb_55i θ P.η0) ω - mEll (emb_55i P.ϑ0 P.η0) ω) ^ 2 := by
        refine hq.trans (mul_le_mul_of_nonneg_left ?_ hCQ.le)
        simp only [← hℓ]; exact hmono
      have hex : 0 < Real.exp (-2 * M) / CQ := by positivity
      have h7 := mul_le_mul_of_nonneg_left hq' hex.le
      have e8 : ∀ I : ℝ, Real.exp (-2 * M) / CQ * (CQ * I) = Real.exp (-2 * M) * I := fun I => by field_simp
      rw [e8] at h7
      linarith }
  exact {
    base := hbase
    isOpenH := HO_open_55i _ _
    jointD := fun θ hθ η hη' ω => hM.jointD_P_55i hθ hη' ω
    etaD_le := hDηC
    etaMixed := hmix
    etaEta := fun θ hθ η hη' ω => by
      obtain ⟨G, hG, hGn⟩ := etaEta_55i (d := d) hal hη'.1.le (hA θ hθ).2.2.2.2 ω
      exact ⟨G, hG, hGn.trans (mul_le_mul_of_nonneg_right (by linarith) (hw _ _))⟩
    contD := fun ω => by
      have hcl : ContinuousOn (fun z : (Fin 2 → ℝ) × P2Vec 1 => Real.log (z.2 0 + ‖ω‖ ^ 2))
          (obox_55i lo' hi' ×ˢ HO_55i al au) :=
        ((π0_55i.continuous.comp continuous_snd).add continuous_const).continuousOn.log fun z hz => by
          have : 0 < z.2 0 := hM.a_pos _ hz.2
          exact (by positivity : 0 < z.2 0 + ‖ω‖ ^ 2).ne'
      have : ContinuousOn (fun z : (Fin 2 → ℝ) × P2Vec 1 => DθM_55i z.2 ω) (obox_55i lo' hi' ×ˢ HO_55i al au) :=
        continuousOn_const.sub (hcl.smul continuousOn_const)
      exact this.congr fun z hz => hM.Dℓ_eq_55i hz.1 hz.2 ω
    contDη := fun ω => by
      have h1 : Continuous fun z : (Fin 2 → ℝ) × P2Vec 1 => z.1 1 := (continuous_apply 1).comp continuous_fst
      have h2 : Continuous fun z : (Fin 2 → ℝ) × P2Vec 1 => z.2 0 + ‖ω‖ ^ 2 :=
        (π0_55i.continuous.comp continuous_snd).add continuous_const
      exact ((h1.continuousOn.div h2.continuousOn fun z hz => by
        have : 0 < z.2 0 := hM.a_pos _ hz.2
        exact (by positivity : 0 < z.2 0 + ‖ω‖ ^ 2).ne').neg).smul continuousOn_const }

/-- **`ass:F`(iii)** for this family. -/
theorem quNearF3w_tb_55i {P : NlBetaFamily 2 1 d} {Θ' : Set (Fin 2 → ℝ)} {H' : Set (P2Vec 1)}
    (hM : MaternTB_55i P Θ' H') : P.QuNearF3w Θ' (fun _ => 0) (2 * (2 + 1 / P.η0 0)) := by
  have ha := hM.a_pos _ hM.memH
  have h0f : ∀ θ ∈ Θ', (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single 0 1)) = fun _ => (1 : ℝ) := fun θ hθ =>
    funext fun ω' => hM.Dℓτ_55i hθ hM.memH ω'
  have h1f : ∀ θ ∈ Θ', (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single 1 1)) =
      fun ω' => -Real.log (P.η0 0 + ‖ω'‖ ^ 2) := fun θ hθ => funext fun ω' => hM.Dℓβ_55i hθ hM.memH ω'
  refine ⟨by positivity, fun θ hθ a ω _ => ?_, fun θ hθ ω _ => ?_, fun θ hθ j hjτ hjβ ω _ => ?_⟩
  · rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl
    · rw [h0f θ hθ]; exact differentiableAt_const _
    · rw [h1f θ hθ]
      obtain ⟨G, hG, -⟩ := grad_neglog_53c (d := d) ha le_rfl ω
      exact hG.differentiableAt
  · rw [hM.iβ, h1f θ hθ]
    obtain ⟨G, hG, hGn⟩ := grad_neglog_53c (d := d) ha le_rfl ω
    rw [hG.fderiv]; exact hGn
  · rw [hM.iτ] at hjτ; rw [hM.iβ] at hjβ
    exact absurd (show j = 0 ∨ j = 1 by fin_cases j <;> simp) (by tauto)

/-! ### The family -/

section Fam
variable {θlo θhi ϑ : Fin 2 → ℝ} {αlo αhi : ℝ}

lemma h_55i (h2 : (d : ℝ) < 2 * θlo 1) (hϑ : θlo 1 < ϑ 1) : 0 ≤ ϑ 1 - (3 * θlo 1 + d / 2) / 4 := by linarith
lemma hm_55i (h2 : (d : ℝ) < 2 * θlo 1) :
    (θlo 1 + d / 2) / 2 < ϑ 1 - (ϑ 1 - (3 * θlo 1 + d / 2) / 4) := by linarith

/-- **The Matérn family with jet `(τ, β)`, nuisance the squared inverse range `a`**, truth `(ϑ, η₀)`. The links are the
identity on `{β ≥ (6θlo_β + d)/8}` and `{a ≥ ¾αlo}`. -/
def famD3_55i (hα : 0 < αlo) (h2 : (d : ℝ) < 2 * θlo 1) (hϑ : θlo 1 < ϑ 1) (η0 : P2Vec 1) : NlBetaFamily 2 1 d :=
  linkNlBeta (d := d) (fun η : P2Vec 1 => (affLinkData (show αlo / 2 < αlo by linarith)).b (η 0))
    (affLinkDataW (h_55i (d := d) (ϑ := ϑ) h2 hϑ) (hm_55i (d := d) (ϑ := ϑ) h2))
    (fun η => lt_trans (by linarith) ((affLinkData (show αlo / 2 < αlo by linarith)).lt (η 0)))
    (by linarith : (d : ℝ) < 2 * ((θlo 1 + d / 2) / 2)) (by linarith) (ϑ 0) η0

lemma famD3_ϑ0_55i (hα : 0 < αlo) (h2 : (d : ℝ) < 2 * θlo 1) (hϑ : θlo 1 < ϑ 1) (η0 : P2Vec 1) :
    (famD3_55i (d := d) (ϑ := ϑ) hα h2 hϑ η0).ϑ0 = ϑ := by
  show ![ϑ 0, ϑ 1] = ϑ
  ext i; fin_cases i <;> rfl

lemma famD3_η0_55i (hα : 0 < αlo) (h2 : (d : ℝ) < 2 * θlo 1) (hϑ : θlo 1 < ϑ 1) (η0 : P2Vec 1) :
    (famD3_55i (d := d) (ϑ := ϑ) hα h2 hϑ η0).η0 = η0 := rfl

def loD3_55i (d : ℕ) (θlo : Fin 2 → ℝ) : Fin 2 → ℝ := ![θlo 0 - 1, (7 * θlo 1 + d / 2) / 8]

/-- On `Θ' × H'` the family **is** `τ − β log(a + |ω|²)`. -/
theorem famD3_maternTB_55i {ε : ℝ} (hε : 0 < ε) (hα : 0 < αlo) (h2 : (d : ℝ) < 2 * θlo 1) (hϑ : ∀ i, θlo i < ϑ i ∧ ϑ i < θhi i)
    {η0 : P2Vec 1} (hη : η0 ∈ HI_55i αlo αhi) :
    MaternTB_55i (famD3_55i (d := d) (ϑ := ϑ) hα h2 (hϑ 1).1 η0) (obox_55i (loD3_55i d θlo) (hiD_55i ε θhi))
      (HO_55i (7 / 8 * αlo) (αhi + 1)) where
  iτ := rfl
  iβ := rfl
  openΘ := obox_open_55i _ _
  openH := HO_open_55i _ _
  memΘ := by
    rw [famD3_ϑ0_55i, mem_obox_55i]
    intro i
    refine ⟨?_, by unfold hiD_55i; linarith [(hϑ i).2]⟩
    fin_cases i
    · show θlo 0 - 1 < ϑ 0; linarith [(hϑ 0).1]
    · show (7 * θlo 1 + d / 2) / 8 < ϑ 1; linarith [(hϑ 1).1]
  memH := ⟨by show 7 / 8 * αlo < η0 0; linarith [hη.1], by show η0 0 < _; linarith [hη.2]⟩
  a_pos := fun η h => by have := h.1; linarith
  ell := fun θ hθ η hη' ω => by
    have h' : (7 * θlo 1 + d / 2) / 8 < θ 1 := (mem_obox_55i.1 hθ 1).1
    have h3 : 7 / 8 * αlo < η 0 := hη'.1
    show θ 0 - (affLinkDataW _ _).b (θ 1) * Real.log (affLink ((αlo - αlo / 2) / 2) αlo (η 0) + ‖ω‖ ^ 2) = _
    rw [affLinkDataW_b_of_le _ _ (by linarith), affLink_of_le (by linarith)]
    rfl

/-- **`ass:nlbeta`, `ass:F` and `ass:scorebounds` for the Matérn family with the range as nuisance, `d ≤ 3`, every
truth**: every box `[θlo, θhi]` with `θlo_β > d/2`, every `ϑ` in its interior, every `H = {a ∈ [αlo, αhi]}` with `αlo > 0`,
every true `a₀ ∈ H`. -/
theorem matern_pkg_d3_55i {ε : ℝ} (hε : 0 < ε) (hd : 1 ≤ d) (hd3 : d ≤ 3) (hα : 0 < αlo) (h2 : (d : ℝ) < 2 * θlo 1)
    (hϑ : ∀ i, θlo i < ϑ i ∧ ϑ i < θhi i) {η0 : P2Vec 1} (hη : η0 ∈ HI_55i αlo αhi) :
    (∃ c C : ℝ, (famD3_55i (d := d) (ϑ := ϑ) hα h2 (hϑ 1).1 η0).NlBetaAssH2_53o (Icc θlo θhi)
      (obox_55i (loD3_55i d θlo) (hiD_55i ε θhi)) (HI_55i αlo αhi) (HO_55i (7 / 8 * αlo) (αhi + 1))
      (loD3_55i d θlo 1) (hiD_55i ε θhi 1) (fun _ => 0) 2 (fun _ _ _ _ => 0) DηM_55i c C) ∧
    ∃ CG, (famD3_55i (d := d) (ϑ := ϑ) hα h2 (hϑ 1).1 η0).QuNearF3w (obox_55i (loD3_55i d θlo) (hiD_55i ε θhi))
      (fun _ => 0) CG := by
  have hM := famD3_maternTB_55i (d := d) hε hα h2 hϑ hη
  refine ⟨pkg_tb_55i hM hd hd3 (fun i => ?_) (fun i => by unfold hiD_55i; linarith)
    (by rw [famD3_ϑ0_55i]; exact hϑ) hη (by linarith) (by linarith) (by linarith)
    (by show (d : ℝ) < 2 * ((7 * θlo 1 + d / 2) / 8); linarith), _, quNearF3w_tb_55i hM⟩
  fin_cases i
  · show θlo 0 - 1 < θlo 0; linarith
  · show (7 * θlo 1 + d / 2) / 8 < θlo 1; linarith

end Fam

end MLEJets.Bridge.R55i

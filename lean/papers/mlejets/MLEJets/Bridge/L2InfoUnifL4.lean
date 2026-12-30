import MLEJets.Bridge.L2InfoUnif
import MLEJets.Bridge.L2LogEnvelope

/-!
# The information part of `thm:lk-main`(b) at `η*` with unbounded envelopes

`L2Rep.infoField_unif` (`MLEJets.Bridge.L2InfoUnif`) needs `L2Rep.Reg`, whose per-`n` bound `Mₐ ≤ B` fails for the
log envelope of the smoothness score (`sec:lk-hyp`, (V3)). Here the same statement under `L2Rep.RegL4`
(`Mₐ²Π`, `Mₐ⁴Π ∈ L¹`, no sup bound):

* `hasFDerivAt_l2Mat_apply_int`, `integrable_smul_der_int`, `l2MatDer_apply_int` (general): differentiation and
  entries of compressions with an envelope `Mb` such that only `|Mb|Π ∈ L¹`;
* `L2Rep.hasFDerivAt_E_entry_L4`, `L2Rep.dirMat_l2MatDer_Dr_L4`, `L2Rep.infoField_eq_rep_L4`;
* `L2Rep.tendsto_hs2_Bu_sub_D_L4`: `‖Bₐ(uₙ) - Dₐ‖²_HS → 0` (Bessel for square-integrable symbols);
* **`L2Rep.infoField_sub_info_unif_L4`**, **`L2Rep.infoField_unif_L4`**.

No `sorry`, no `axiom`.
-/

namespace GaussianLean.L2Compression

open MeasureTheory Filter Topology Matrix

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {k : ℕ} {φ : Fin k → X → ℝ}

/-- `(φᵢφₗ) • F'` is integrable when `‖F'‖ ≤ Mb` with `|Mb|Π ∈ L¹`. -/
lemma integrable_smul_der_int {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (hφ : L2Ortho ν φ)
    {F' : X → P →L[ℝ] ℝ} (hm : AEStronglyMeasurable F' ν) {Mb : X → ℝ}
    (hMi : Integrable (fun x => |Mb x| * chrW φ x) ν) (hb : ∀ᵐ x ∂ν, ‖F' x‖ ≤ Mb x) (i l : Fin k) :
    Integrable (fun x => (φ i x * φ l x) • F' x) ν := by
  have hp : AEStronglyMeasurable (fun x => φ i x * φ l x) ν :=
    (hφ.memLp i).aestronglyMeasurable.mul (hφ.memLp l).aestronglyMeasurable
  refine hMi.mono' (hp.smul hm) ?_
  filter_upwards [hb] with x hx
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul (hx.trans (le_abs_self _)) (abs_mul_le_chrW φ i l x) (abs_nonneg _) (abs_nonneg _)

/-- `(∫ φᵢφₗ F' dν) v = (l2Mat ν φ (F' · v))ᵢₗ` when `‖F'‖ ≤ Mb` with `|Mb|Π ∈ L¹`. -/
lemma l2MatDer_apply_int {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (hφ : L2Ortho ν φ)
    {F' : X → P →L[ℝ] ℝ} (hm : AEStronglyMeasurable F' ν) {Mb : X → ℝ}
    (hMi : Integrable (fun x => |Mb x| * chrW φ x) ν) (hb : ∀ᵐ x ∂ν, ‖F' x‖ ≤ Mb x) (i l : Fin k) (v : P) :
    l2MatDer ν φ F' i l v = l2Mat ν φ (fun x => F' x v) i l := by
  rw [l2MatDer, ContinuousLinearMap.integral_apply (integrable_smul_der_int hφ hm hMi hb i l)]
  simp only [l2Mat, of_apply]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only; rw [_root_.smul_apply, smul_eq_mul]; ring)

/-- **Differentiation of compression entries, integrable envelopes** (`hasFDerivAt_l2Mat_apply` with `|F u₀|Π`,
`|Mb|Π ∈ L¹` in place of bounds). -/
theorem hasFDerivAt_l2Mat_apply_int (hφ : L2Ortho ν φ) {q : ℕ} {F : (Fin q → ℝ) → X → ℝ}
    {F' : (Fin q → ℝ) → X → ((Fin q → ℝ) →L[ℝ] ℝ)} {u₀ : Fin q → ℝ} {s : Set (Fin q → ℝ)} (hs : s ∈ 𝓝 u₀)
    (hFm : ∀ u ∈ s, AEStronglyMeasurable (F u) ν) (hF0 : Integrable (fun x => |F u₀ x| * chrW φ x) ν)
    (hF'm : AEStronglyMeasurable (F' u₀) ν) {Mb : X → ℝ} (hMbm : AEStronglyMeasurable Mb ν)
    (hMi : Integrable (fun x => |Mb x| * chrW φ x) ν)
    (hbound : ∀ x, ∀ u ∈ s, ‖F' u x‖ ≤ Mb x) (hdiff : ∀ x, ∀ u ∈ s, HasFDerivAt (F · x) (F' u x) u)
    (i l : Fin k) :
    HasFDerivAt (fun u => l2Mat ν φ (F u) i l) (∫ x, (φ i x * φ l x) • F' u₀ x ∂ν) u₀ := by
  have hp : AEStronglyMeasurable (fun x => φ i x * φ l x) ν :=
    (hφ.memLp i).aestronglyMeasurable.mul (hφ.memLp l).aestronglyMeasurable
  simp only [l2Mat, of_apply]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun u x => F u x * (φ i x * φ l x))
    (F' := fun u x => (φ i x * φ l x) • F' u x) (bound := fun x : X => ‖Mb x * (φ i x * φ l x)‖) hs
    (Filter.eventually_of_mem hs fun u hu => (hFm u hu).mul hp)
    (integrable_symb_mul_basis hφ (hFm u₀ (mem_of_mem_nhds hs)) hF0 i l)
    (hp.smul hF'm) (ae_of_all _ fun x u hu => ?_) (integrable_symb_mul_basis hφ hMbm hMi i l).norm
    (ae_of_all _ fun x u hu => (hdiff x u hu).mul_const _)
  calc ‖(φ i x * φ l x) • F' u x‖ = ‖F' u x‖ * ‖φ i x * φ l x‖ := by rw [norm_smul, mul_comm]
    _ ≤ ‖Mb x‖ * ‖φ i x * φ l x‖ :=
        mul_le_mul_of_nonneg_right ((hbound x u hu).trans (Real.le_norm_self _)) (norm_nonneg _)
    _ = _ := (norm_mul _ _).symm

end GaussianLean.L2Compression

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix AsymptoticStats GaussianLean GaussianLean.L2Compression
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X]

namespace L2Rep

variable {R : L2Rep q N m X}

/-- Integrability data of the envelopes at one `n` (the `n`-th clause of `RegL4`). -/
def EnvInt (R : L2Rep q N m X) (n : ℕ) : Prop :=
  (∀ a, AEStronglyMeasurable (R.M n a) (R.ν n)) ∧
  ∀ a, Integrable (fun x => R.M n a x ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
    Integrable (fun x => R.M n a x ^ 4 * chrW (R.φ n) x) (R.ν n)

lemma envInt_of_regL4 (hR : R.RegL4) : ∀ᶠ n in atTop, R.EnvInt n :=
  hR.2.2.2.mono fun n hn => ⟨hR.2.2.1 n, hn⟩

/-- `|∑_b M_b|Π ∈ L¹`. -/
lemma int_sumM (n : ℕ) (hI : R.EnvInt n) :
    Integrable (fun x => |∑ b, R.M n b x| * chrW (R.φ n) x) (R.ν n) := by
  have hm : AEStronglyMeasurable (fun x => ∑ b, R.M n b x) (R.ν n) :=
    Finset.aestronglyMeasurable_fun_sum _ fun b _ => hI.1 b
  refine integrable_abs_mul_chrW_of_sq (R.ortho n) hm ?_
  have hb : ∀ b, Integrable (fun x => R.M n b x ^ 2 * chrW (R.φ n) x) (R.ν n) := fun b => (hI.2 b).1
  refine ((integrable_finsetSum (Finset.univ : Finset (Fin q)) fun b _ => hb b).const_mul (q : ℝ)).mono'
    ((hm.pow 2).mul (integrable_chrW (R.ortho n)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  have hc := chrW_nonneg (R.φ n) x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hc)]
  have hcs : (∑ b, R.M n b x) ^ 2 ≤ (q : ℝ) * ∑ b, R.M n b x ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q))) (f := fun b => R.M n b x)
    simpa using h
  calc (∑ b, R.M n b x) ^ 2 * chrW (R.φ n) x ≤ ((q : ℝ) * ∑ b, R.M n b x ^ 2) * chrW (R.φ n) x :=
        mul_le_mul_of_nonneg_right hcs hc
    _ = (q : ℝ) * ∑ b, R.M n b x ^ 2 * chrW (R.φ n) x := by rw [mul_assoc, Finset.sum_mul]

/-- A symbol dominated by a multiple of one envelope is square integrable against `Π`. -/
lemma int_sq_of_le_M {n : ℕ} (hI : R.EnvInt n) {g : X → ℝ} (hgm : AEStronglyMeasurable g (R.ν n)) (a : Fin q)
    {c : ℝ} (hg : ∀ x, |g x| ≤ c * R.M n a x) :
    Integrable (fun x => g x ^ 2 * chrW (R.φ n) x) (R.ν n) := by
  refine ((hI.2 a).1.const_mul (c ^ 2)).mono' ((hgm.pow 2).mul (integrable_chrW (R.ortho n)).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  have hc := chrW_nonneg (R.φ n) x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hc)]
  have h0 : 0 ≤ |g x| := abs_nonneg _
  have h2 : g x ^ 2 ≤ (c * R.M n a x) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ h0 (hg x) 2
  calc g x ^ 2 * chrW (R.φ n) x ≤ (c * R.M n a x) ^ 2 * chrW (R.φ n) x := mul_le_mul_of_nonneg_right h2 hc
    _ = c ^ 2 * (R.M n a x ^ 2 * chrW (R.φ n) x) := by ring

/-- **Entries of `Eₙ(u)` are differentiable, unbounded envelopes.** -/
theorem hasFDerivAt_E_entry_L4 {n : ℕ} {u : Fin q → ℝ} (hrm : ∀ v, AEStronglyMeasurable (R.r n v R.η₀) (R.ν n))
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀) (hnb : ∀ v ∈ Metric.ball u 1, R.Ept n v R.η₀)
    (hI : R.EnvInt n) (i l : Fin (m n)) :
    HasFDerivAt (fun v => R.E n v i l) (l2MatDer (R.ν n) (R.φ n) (R.Dr n u R.η₀) i l) u := by
  have hEu : R.Ept n u R.η₀ := hnb u (Metric.mem_ball_self one_pos)
  have hS := R.int_sumM n hI
  have hr0 : Integrable (fun x => |R.r n u R.η₀ x| * chrW (R.φ n) x) (R.ν n) := by
    refine (hS.const_mul ‖u‖).mono' ((continuous_abs.comp_aestronglyMeasurable (hrm u)).mul
      (integrable_chrW (R.ortho n)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have hc := chrW_nonneg (R.φ n) x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hc), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((R.abs_r_le n u hseg x).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _))) hc
  exact hasFDerivAt_l2Mat_apply_int (R.ortho n) (F := fun v => R.r n v R.η₀) (F' := fun v => R.Dr n v R.η₀)
    (Metric.ball_mem_nhds u one_pos) (fun v _ => hrm v) hr0 (aesm_Dr hrm hEu)
    (Finset.aestronglyMeasurable_fun_sum _ fun b _ => hI.1 b) hS
    (fun x v hv => R.norm_Dr_le (hnb v hv) x) (fun x v hv => (hnb v hv x).1) i l

/-- `dirMat (∫φᵢφₗ∂_ur_u) eₖ = Bₖ(u)`, unbounded envelopes. -/
lemma dirMat_l2MatDer_Dr_L4 {n : ℕ} {u : Fin q → ℝ} (hrm : ∀ v, AEStronglyMeasurable (R.r n v R.η₀) (R.ν n))
    (hEu : R.Ept n u R.η₀) (hI : R.EnvInt n) (k : Fin q) :
    dirMat (l2MatDer (R.ν n) (R.φ n) (R.Dr n u R.η₀)) (Pi.single k 1) = R.Bu n k u := by
  ext i l
  exact l2MatDer_apply_int (R.ortho n) (aesm_Dr hrm hEu) (R.int_sumM n hI)
    (ae_of_all _ fun x => R.norm_Dr_le hEu x) i l _

/-- **The information field in the coordinates of the `L²` representation at `η*`, unbounded envelopes.** -/
theorem infoField_eq_rep_L4 {C : CovData m q N} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensAt C.Sig V) {n : ℕ} {u : Fin q → ℝ}
    (hrm : ∀ v, AEStronglyMeasurable (R.r n v R.η₀) (R.ν n))
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀) (hnb : ∀ v ∈ Metric.ball u 1, R.Ept n v R.η₀)
    (hI : R.EnvInt n) (a b : Fin q) :
    C.infoField n u R.η₀ a b = ((1 + R.E n u)⁻¹ * R.Bu n a u * (1 + R.E n u)⁻¹ * R.Bu n b u).trace / 2 := by
  have hd : ∀ a, HasDerivAt (fun t : ℝ => C.Sig n (u + t • Pi.single a 1) R.η₀) (V n * R.Bu n a u * (V n)ᵀ) 0 :=
    fun a => by
      have h1 := hasDerivAt_cj_dir (V n) (fun v => C.Sig n v R.η₀) (R.E n) _ u a
        (fun v => sig_eq_of_whitensAt hW n v) (fun i l => hasFDerivAt_E_entry_L4 hrm hseg hnb hI i l)
      rwa [dirMat_l2MatDer_Dr_L4 hrm (hnb u (Metric.mem_ball_self one_pos)) hI] at h1
  rw [C.infoField_eq n u R.η₀ _ hd, of_apply, sig_eq_of_whitensAt hW n u, DeriveSup.trace_congr_inv (hW n).1]

/-- **(2), unbounded envelopes**: `‖Bₐ(uₙ) - Dₐ‖²_HS → 0` for bounded `uₙ`. -/
theorem tendsto_hs2_Bu_sub_D_L4 (hL : R.LocalM) (hR : R.RegL4) (u : ℕ → Fin q → ℝ) {T : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ T) (a : Fin q) : Tendsto (fun n => hs2 (R.Bu n a (u n) - R.D n a)) atTop (𝓝 0) := by
  have hT : 0 ≤ T := (norm_nonneg _).trans (hu 0)
  have h4 := hL.2.1
  have hb : Tendsto (fun n => T ^ 2 * q * ∑ b, ((∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n) / 2 +
      (∫ x, R.M n b x ^ 4 * chrW (R.φ n) x ∂R.ν n) / 2)) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun b _ => R.tendsto_int_M4 h4 a b).const_mul (T ^ 2 * q)
  refine squeeze_zero' (Eventually.of_forall fun n => hs2_nonneg _) ?_ hb
  filter_upwards [envInt_of_regL4 hR, hL.2.2 (T + 1)] with n hI hEn
  obtain ⟨hseg, hnb⟩ := R.ept_seg hEn (hu n)
  have hE0 : R.Ept n 0 R.η₀ := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hEu : R.Ept n (u n) R.η₀ := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
  have hM0 : ∀ b x, 0 ≤ R.M n b x := fun b x => h4.1 n b x
  have hint1 : ∀ v, R.Ept n v R.η₀ → Integrable (fun x => |R.dr n a v R.η₀ x| * chrW (R.φ n) x) (R.ν n) :=
    fun v hv => integrable_abs_mul_chrW_of_sq (R.ortho n) (R.aesm_dr (hR.1 n) hv a)
      (R.int_sq_of_le_M hI (R.aesm_dr (hR.1 n) hv a) a (c := 1) fun x => by
        rw [one_mul]; exact (hv x).2.2.1 a)
  have e : R.Bu n a (u n) - R.D n a = l2Mat (R.ν n) (R.φ n)
      (fun x => R.dr n a (u n) R.η₀ x - R.dr n a 0 R.η₀ x) := by
    ext i l
    simp only [L2Rep.Bu, L2Rep.D, l2Mat, sub_apply, of_apply, sub_mul]
    exact (integral_sub (integrable_symb_mul_basis (R.ortho n) (R.aesm_dr (hR.1 n) hEu a) (hint1 _ hEu) i l)
      (integrable_symb_mul_basis (R.ortho n) (R.aesm_dr (hR.1 n) hE0 a) (hint1 _ hE0) i l)).symm
  have hgm : AEStronglyMeasurable (fun x => R.dr n a (u n) R.η₀ x - R.dr n a 0 R.η₀ x) (R.ν n) :=
    (R.aesm_dr (hR.1 n) hEu a).sub (R.aesm_dr (hR.1 n) hE0 a)
  have hg2 : Integrable (fun x => (R.dr n a (u n) R.η₀ x - R.dr n a 0 R.η₀ x) ^ 2 * chrW (R.φ n) x) (R.ν n) :=
    R.int_sq_of_le_M hI hgm a (c := 2) fun x => by
      have h1 := abs_le.1 ((hEu x).2.2.1 a); have h2 := abs_le.1 ((hE0 x).2.2.1 a)
      rw [abs_le]; constructor <;> simp only [L2Rep.dr] at h1 h2 ⊢ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [e, hs2_of_symm (l2Mat_transpose _ _)]
  refine (trace_sq_l2Mat_le_of_sq (R.ortho n) hgm hg2).trans ?_
  have hint : ∀ b, Integrable (fun x => (R.M n a x ^ 4 + R.M n b x ^ 4) / 2 * chrW (R.φ n) x) (R.ν n) := fun b => by
    have := ((hI.2 a).2.add (hI.2 b).2).div_const 2
    exact this.congr (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)
  calc ∫ x, (R.dr n a (u n) R.η₀ x - R.dr n a 0 R.η₀ x) ^ 2 * chrW (R.φ n) x ∂R.ν n
      ≤ ∫ x, T ^ 2 * q * ∑ b, (R.M n a x ^ 4 + R.M n b x ^ 4) / 2 * chrW (R.φ n) x ∂R.ν n := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ x))
          ((integrable_finsetSum _ fun b _ => hint b).const_mul _) (ae_of_all _ fun x => ?_)
        have h1 := sq_le_env_sum (fun b => hM0 b x) (hM0 a x) (norm_nonneg _) (hu n)
          (R.abs_dr_sub_le n (u n) hseg a x)
        have h2 := mul_le_mul_of_nonneg_right h1 (chrW_nonneg (R.φ n) x)
        refine h2.trans (le_of_eq ?_)
        simp only [Finset.sum_mul, mul_assoc]
    _ = T ^ 2 * q * ∑ b, ((∫ x, R.M n a x ^ 4 * chrW (R.φ n) x ∂R.ν n) / 2 +
          (∫ x, R.M n b x ^ 4 * chrW (R.φ n) x ∂R.ν n) / 2) := by
        rw [integral_const_mul, integral_finsetSum _ fun b _ => hint b]
        congr 1
        exact Finset.sum_congr rfl fun b _ => R.int_M4_eq (hI.2 a).2 (hI.2 b).2

/-- **(b) at `η*`, information part, uniformly on balls, unbounded envelopes.** -/
theorem infoField_sub_info_unif_L4 {C : CovData m q N} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hd : C.IsDeriv) (hW : R.WhitensAt C.Sig V) (hL : R.LocalM) (hR : R.RegL4)
    (T ε : ℝ) (hε : 0 < ε) (i j : Fin q) :
    ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → |C.infoField n u R.η₀ i j - C.info n R.η₀ i j| ≤ ε := by
  obtain ⟨CB, hCB⟩ := R.trace_D_sq_le_C_L4 hR hL.2.1 (hL.2.2 0)
  refine DeriveSup.unif_of_seq (P := fun u : Fin q → ℝ => ‖u‖ ≤ T)
    (f := fun n u => C.infoField n u R.η₀ i j - C.info n R.η₀ i j) (fun u hu => ?_) ε hε
  have hBB : ∀ a, Tendsto (fun n => ((R.Bu n a (u n) - R.D n a) * (R.Bu n a (u n) - R.D n a)).trace) atTop
      (𝓝 0) := fun a => (R.tendsto_hs2_Bu_sub_D_L4 hL hR u hu a).congr fun n => hs2_of_symm (by
        rw [Matrix.transpose_sub, R.Bu_symm, R.D_symm])
  have hcore := DeriveSup.info_core (fun n => R.E n (u n)) (fun n a => R.Bu n a (u n)) R.D
    (fun n => R.E_symm n (u n)) (fun n a => R.Bu_symm n a (u n)) R.D_symm (R.H1_L4 hL hR u ⟨T, hu⟩) hCB hBB i j
  refine hcore.congr' ?_
  filter_upwards [hL.2.2 (T + 1), envInt_of_regL4 hR] with n hEn hI
  obtain ⟨hseg, hnb⟩ := R.ept_seg hEn (hu n)
  have hT : 0 ≤ T := (norm_nonneg _).trans (hu 0)
  obtain ⟨hseg0, hnb0⟩ := R.ept_seg hEn (u := 0) (by simpa using hT)
  rw [← DeriveSup.infoField_zero C hd, infoField_eq_rep_L4 hW (hR.1 n) hseg hnb hI,
    infoField_eq_rep_L4 hW (hR.1 n) hseg0 hnb0 hI, R.E_zero]
  simp [Bu_zero]

/-- **The uniform information approximation at `η*`, unbounded envelopes** (`infoField_unif` with `RegL4`). -/
theorem infoField_unif_L4 {C : CovData m q N} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hd : C.IsDeriv) (hW : R.WhitensAt C.Sig V) (hL : R.LocalM) (hR : R.RegL4)
    (hc1 : ∀ i j, Tendsto (fun n => C.info n R.η₀ i j - C.info n C.η₀ i j) atTop (𝓝 0)) (T ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ∀ i j, |C.infoField n u R.η₀ i j - C.info n C.η₀ i j| ≤ ε := by
  have h1 : ∀ᶠ n in atTop, ∀ i j, ∀ u : Fin q → ℝ, ‖u‖ ≤ T →
      |C.infoField n u R.η₀ i j - C.info n R.η₀ i j| ≤ ε / 2 :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      infoField_sub_info_unif_L4 hd hW hL hR T (ε / 2) (by linarith) i j
  have h2 : ∀ᶠ n in atTop, ∀ i j, |C.info n R.η₀ i j - C.info n C.η₀ i j| ≤ ε / 2 :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      have := (hc1 i j).abs
      rw [abs_zero] at this
      exact this.eventually (ge_mem_nhds (by linarith))
  filter_upwards [h1, h2] with n hn1 hn2 u hu i j
  calc |C.infoField n u R.η₀ i j - C.info n C.η₀ i j|
      = |(C.infoField n u R.η₀ i j - C.info n R.η₀ i j) + (C.info n R.η₀ i j - C.info n C.η₀ i j)| := by ring_nf
    _ ≤ ε / 2 + ε / 2 := (abs_add_le _ _).trans (add_le_add (hn1 i j u hu) (hn2 i j))
    _ = ε := by ring

end L2Rep

end MLEJets.Bridge

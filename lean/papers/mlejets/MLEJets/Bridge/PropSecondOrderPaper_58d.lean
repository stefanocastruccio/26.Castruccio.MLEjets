import MLEJets.Bridge.LemPcFactsPaper_57g
import MLEJets.Bridge.PcSymbAB_56a
import MLEJets.Bridge.PcSymbEF_56a
import MLEJets.Bridge.ScaledTaper_56e
import MLEJets.SecondOrderGrid
import GaussianLean.Lattice.FoldRatioBound
import GaussianLean.Traces.SpecCovDeriv

/-!
# `prop:secondorder`, paper form

Paper: `supp/part2.tex`, Proposition `prop:secondorder`: under Assumptions A-B, for `D` with a Lipschitz boundary and `θ_J` of
order `d/2`, `I_{h,JJ} ≤ Ĩ_{h,JJ} + O(1)` on grids.

* `fisherJJ_58d`: `I_{h,JJ}(θ) = E_θ[(∂_Jℓ)²]`, `ℓ` the log-density of `N(0,Σ_θ)`, `Σ_θ` the covariance matrix at the grid points
  `h m_i`;
* `whittleJJ_58d`: `Ĩ_{h,JJ}(θ) = |D|/{2(2π)^d}∫_{C_h}s_{θ,J}²`, `s_{θ,J} = (∂_Jf_θ)_h/f_{θ,h}`;
* `hasDerivAt_SigG_58d`: `∂_jΣ_θ = Σ[∂_jf_θ]`; `score_le_58d`: `|s_{θ,j}| ≤ Cm_j` on `C_h` and `|s_{θ,j}| ≤ C`;
* **`prop_secondorder_paper_58d`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.SecondR58d

open MeasureTheory Matrix GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel MLEJets.TraceR56g
open GaussianLean.FoldRatioBound MLEJets.TrR57g MLEJets.Bridge GaussianLean.Skeleton MLEJets.Partials19b
open scoped InnerProductSpace ComplexConjugate ENNReal Real

variable {d q n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `∂_jf_θ(ω)`. -/
def dJ_58d (f : P3Vec q → (Fin d → ℝ) → ℝ) (θ : P3Vec q) (j : Fin q) (ω : Fin d → ℝ) : ℝ :=
  dirD_56a (fun θ => f θ ω) θ (EuclideanSpace.single j 1)

/-- The score symbol `s_{θ,j} = (∂_jf_θ)_h/f_{θ,h}`. -/
def scoreS_58d (h : ℝ) (f : P3Vec q → (Fin d → ℝ) → ℝ) (θ : P3Vec q) (j : Fin q) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  foldE h (dJ_58d f θ j) ω / foldE h (f θ) ω

/-- The Fisher information `I_{h,jj}(θ) = E_θ[(∂_jℓ)²]` about `θ_j` from the Gaussian vector `(Y(h m_i))_i` with spectral
density `f_θ`. -/
def fisherJJ_58d (h : ℝ) (m : Fin n → Fin d → ℤ) (f : P3Vec q → (Fin d → ℝ) → ℝ) (θ : P3Vec q) (j : Fin q) : ℝ :=
  ∫ y, (deriv (fun t : ℝ => Real.log (GaussianLean.Density.mvGaussianPDFReal
      (SigG_56g h m (f (θ + t • EuclideanSpace.single j 1))) y)) 0) ^ 2
    ∂ProbabilityTheory.multivariateGaussian 0 (SigG_56g h m (f θ))

/-- The Whittle information `Ĩ_{h,jj}(θ) = |D|/{2(2π)^d}∫_{C_h}s_{θ,j}²`. -/
def whittleJJ_58d (D : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ) (f : P3Vec q → (Fin d → ℝ) → ℝ) (θ : P3Vec q) (j : Fin q) : ℝ :=
  volume.real D / (2 * (2 * π) ^ d) * ∫ ω in Ch h, scoreS_58d h f θ j ω ^ 2

section AB

variable {Θ' : Set (P3Vec q)} {f : P3Vec q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {c C β : ℝ}
  (H : AssAB_56a Θ' f γ c C β)
include H

lemma pos_58d {θ : P3Vec q} (hθ : θ ∈ Θ') (ω : Fin d → ℝ) : 0 < f θ ω :=
  (mul_pos H.c_pos (Real.rpow_pos_of_pos (by linarith [eNorm_nonneg ω]) _)).trans_le (H.bounds θ hθ ω).1

lemma sup_58d {θ : P3Vec q} (hθ : θ ∈ Θ') (ω : Fin d → ℝ) :
    c * (√d + 1) ^ (-(2 * β)) * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f θ ω ∧ f θ ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β)) :=
  sup_bounds_56a H.c_pos (H.C_pos hθ).le ((Nat.cast_nonneg d).trans H.decay.le) (H.bounds θ hθ) ω

lemma dJ_le_58d {θ : P3Vec q} (hθ : θ ∈ Θ') (j : Fin q) (ω : Fin d → ℝ) :
    |dJ_58d f θ j ω| ≤ C * GaussianLean.wEnv (γ j) ω * f θ ω := by
  refine (H.b1 θ hθ ω j).trans ?_
  have := (pos_58d H hθ ω).le
  have hC := (H.C_pos hθ).le
  have := wEnvE_le_wEnv (d := d) (H.order j).1 ω
  gcongr

lemma dJ_dom_58d {θ : P3Vec q} (hθ : θ ∈ Θ') (j : Fin q) (ω : Fin d → ℝ) :
    |dJ_58d f θ j ω| ≤ C * C * (1 + ‖ω‖) ^ (-(2 * β)) := by
  have hC := (H.C_pos hθ).le
  have h1 := dJ_le_58d H hθ j ω
  have h2 := GaussianLean.wEnv_le_one (d := d) (H.order j).1 ω
  have h3 := (pos_58d H hθ ω).le
  calc _ ≤ C * GaussianLean.wEnv (γ j) ω * f θ ω := h1
    _ ≤ C * 1 * (C * (1 + ‖ω‖) ^ (-(2 * β))) := by
        have h4 := GaussianLean.wEnv_nonneg (γ j) ω
        have h5 := (sup_58d H hθ ω).2
        gcongr
    _ = _ := by ring

lemma gridSymb_58d {θ : P3Vec q} (hθ : θ ∈ Θ') {h : ℝ} (hh : 0 < h) : GridSymb_56g h (f θ) :=
  gridSymb_of_le_56g hh H.decay (H.c1 θ hθ).1.continuous.measurable (H.even θ hθ) (C := C)
    fun ω => by rw [abs_of_pos (pos_58d H hθ ω)]; exact (sup_58d H hθ ω).2

lemma line_mem_58d (hΘ : IsOpen Θ') {θ : P3Vec q} (hθ : θ ∈ Θ') (j : Fin q) :
    ∃ ε > 0, ∀ t ∈ Metric.ball (0 : ℝ) ε, θ + t • EuclideanSpace.single j (1 : ℝ) ∈ Θ' := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hΘ θ hθ
  refine ⟨ε, hε, fun t ht => hb ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, show ‖(EuclideanSpace.single j (1 : ℝ) : P3Vec q)‖ = 1 by simp, mul_one]
  rwa [mem_ball_zero_iff] at ht

/-- `t ↦ f_{θ+te_j}(ω)` is differentiable on the line, with derivative `∂_jf`. -/
lemma line_deriv_58d (hΘ : IsOpen Θ') {θ : P3Vec q} (j : Fin q) {t : ℝ}
    (ht : θ + t • EuclideanSpace.single j (1 : ℝ) ∈ Θ') (ω : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ => f (θ + s • EuclideanSpace.single j (1 : ℝ)) ω)
      (dJ_58d f (θ + t • EuclideanSpace.single j (1 : ℝ)) j ω) t := by
  have hd : DifferentiableAt ℝ (fun θ => f θ ω) (θ + t • EuclideanSpace.single j (1 : ℝ)) :=
    ((H.smooth ω).differentiableOn (by norm_num)).differentiableAt (hΘ.mem_nhds ht)
  have h1 := dirD_hasDerivAt_56a hd (EuclideanSpace.single j (1 : ℝ))
  have h2 : HasDerivAt (fun s : ℝ => s - t) 1 t := by simpa using (hasDerivAt_id t).sub_const t
  have h3 := h1.comp_of_eq t h2 (sub_self t).symm
  rw [mul_one] at h3
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply]
  rw [add_assoc, ← add_smul]; congr 2; ring_nf

lemma dJ_even_58d {θ : P3Vec q} (hΘ : IsOpen Θ') (hθ : θ ∈ Θ') (j : Fin q) (ω : Fin d → ℝ) :
    dJ_58d f θ j (-ω) = dJ_58d f θ j ω := by
  obtain ⟨ε, hε, hb⟩ := line_mem_58d H hΘ hθ j
  unfold dJ_58d dirD_56a
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  exact H.even _ (hb t ht) ω

lemma gridSymb_dJ_58d (hΘ : IsOpen Θ') {θ : P3Vec q} (hθ : θ ∈ Θ') (j : Fin q) {h : ℝ} (hh : 0 < h) :
    GridSymb_56g h (dJ_58d f θ j) :=
  gridSymb_of_le_56g hh H.decay ((H.c1 θ hθ).2 j).continuous.measurable (dJ_even_58d H hΘ hθ j) (C := C * C)
    (dJ_dom_58d H hθ j)

/-- **`∂_jΣ_θ = Σ[∂_jf_θ]`.** -/
theorem hasDerivAt_SigG_58d (hΘ : IsOpen Θ') {θ : P3Vec q} (hθ : θ ∈ Θ') (j : Fin q) (h : ℝ) (m : Fin n → Fin d → ℤ) :
    HasDerivAt (fun t : ℝ => SigG_56g h m (f (θ + t • EuclideanSpace.single j 1))) (SigG_56g h m (dJ_58d f θ j)) 0 := by
  obtain ⟨ε, hε, hb⟩ := line_mem_58d H hΘ hθ j
  have hint : Integrable (fun ω : Fin d → ℝ => C * C * (1 + ‖ω‖) ^ (-(2 * β))) :=
    (integrable_one_add_norm (μ := (volume : Measure (Fin d → ℝ))) (r := 2 * β) (by simpa using H.decay)).const_mul _
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => ?_
  simp only [SigG_56g, Matrix.of_apply]
  have hcos : Continuous fun ω : Fin d → ℝ => Real.cos (∑ l, ω l * (h * m a l - h * m b l)) := by fun_prop
  have h0 : θ + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ) = θ := by simp
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (Fin d → ℝ)))
    (F := fun t ω => f (θ + t • EuclideanSpace.single j 1) ω * Real.cos (∑ l, ω l * (h * m a l - h * m b l)))
    (F' := fun t ω => dJ_58d f (θ + t • EuclideanSpace.single j 1) j ω * Real.cos (∑ l, ω l * (h * m a l - h * m b l)))
    (x₀ := (0 : ℝ)) (s := Metric.ball 0 ε) (bound := fun ω => C * C * (1 + ‖ω‖) ^ (-(2 * β))) (Metric.ball_mem_nhds 0 hε)
    ?_ ?_ ?_ ?_ hint ?_).2
  · simpa only [h0] using key
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    exact ((H.c1 _ (hb t ht)).1.continuous.mul hcos).aestronglyMeasurable
  · rw [h0]
    refine (gridSymb_58d H hθ one_pos).integrable.mul_bdd (c := 1) hcos.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  · rw [h0]; exact (((H.c1 θ hθ).2 j).continuous.mul hcos).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ω t ht => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (dJ_dom_58d H (hb t ht) j ω)
  · exact Filter.Eventually.of_forall fun ω t ht => (line_deriv_58d H hΘ j (hb t ht) ω).mul_const _

/-- **`lem:fold`(3), values**: `|s_{θ,j}| ≤ C` everywhere and `|s_{θ,j}(ω)| ≤ C'(1+|ω|)^{-γ_j}` on `C_h`. -/
theorem score_le_58d {θ : P3Vec q} (hθ : θ ∈ Θ') (j : Fin q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → (∀ ω, |scoreS_58d h f θ j ω| ≤ C) ∧
      ∀ ω ∈ (Ch h : Set (EuclideanSpace ℝ (Fin d))), |scoreS_58d h f θ j ω| ≤ K * (1 + ‖ω‖) ^ (-(γ j)) := by
  have hC := (H.C_pos hθ).le
  have hc' : 0 < c * (√(d : ℝ) + 1) ^ (-(2 * β)) := mul_pos H.c_pos (Real.rpow_pos_of_pos (by positivity) _)
  set K := foldGenConst (c * (√(d : ℝ) + 1) ^ (-(2 * β))) C (2 * β) 0 1 d * C * (1 + √d) ^ (γ j)
  refine ⟨|K|, abs_nonneg _, fun h hh hh1 => ?_⟩
  have hsf := (gridSymb_58d H hθ hh).summable
  have hsum : ∀ ω, Summable fun q : Fin d → ℤ => dJ_58d f θ j (ω + (2 * π / h) • intVec q) := fun ω =>
    (summable_fold_of_le hh H.decay (g := fun ω => |dJ_58d f θ j ω|) (fun _ => abs_nonneg _) (dJ_dom_58d H hθ j) ω).of_abs
  have hF0 : ∀ ω : E, 0 < foldE h (f θ) ω := fun ω =>
    (hsf _).tsum_pos (fun q => (pos_58d H hθ _).le) 0 (pos_58d H hθ _)
  constructor
  · intro ω
    rw [scoreS_58d, abs_div, abs_of_pos (hF0 ω), div_le_iff₀ (hF0 ω)]
    unfold foldE foldSum
    rw [← tsum_mul_left]
    refine (norm_tsum_le_tsum_norm (hsum _).norm).trans ((hsum _).norm.tsum_le_tsum (fun q => ?_) ((hsf _).mul_left C))
    rw [Real.norm_eq_abs]
    refine (dJ_le_58d H hθ j _).trans (mul_le_mul_of_nonneg_right ?_ (pos_58d H hθ _).le)
    exact mul_le_of_le_one_right hC (GaussianLean.wEnv_le_one (H.order j).1 _)
  · intro ω hω
    have h1 := foldE_ratio_sub_one_le (f := f θ) (g := fun η => f θ η + dJ_58d f θ j η) hc' (fun η => (sup_58d H hθ η).1)
      (fun η => (sup_58d H hθ η).2) H.decay (H.order j).1 hC hh hh1
      (fun η => by rw [add_sub_cancel_left]; exact dJ_le_58d H hθ j η) hω
    have e : foldE h (fun η => f θ η + dJ_58d f θ j η) ω = foldE h (f θ) ω + foldE h (dJ_58d f θ j) ω :=
      (hsf _).tsum_add (hsum _)
    rw [e, add_div, div_self (hF0 ω).ne', add_sub_cancel_left] at h1
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_right (le_abs_self K) ?_
    exact Real.rpow_nonneg (by positivity) _

end AB

/-- The reproducing diagonal of `lem:trace` is that of `lem:pc-facts` with `F = f_{θ,h}`. -/
lemma diag_eq_58d {h : ℝ} (hh : 0 < h) {m : Fin n → Fin d → ℤ} {g : (Fin d → ℝ) → ℝ} (hg : GridSymb_56g h g)
    (hpos : ∀ ω, 0 < g ω) : diagPi_56g h m g = diagG_57g h m (foldE h g) := by
  have hFm : Measurable (foldE (d := d) h g) := (measurable_foldSum hg.measurable h).comp (WithLp.measurable_ofLp ..)
  have hFi := (foldDens_of_56g hh hg fun ω => (hpos ω).le).integrableOn_foldE
  have hFe : ∀ ω : E, foldE h g (-ω) = foldE h g ω := fun ω => foldE_neg_of_even hg.even ω
  have hF0 : ∀ ω : E, 0 < foldE h g ω := fun ω => (hg.summable _).tsum_pos (fun q => (hpos _).le) 0 (hpos _)
  have hS : SigG_56g h m g = SigF_57g h m (foldE h g) := by
    ext k l
    have h1 := gram_56g (m := m) hh hg hpos k l
    have h2 := gramG_57g (m := m) hh hFm hFi hFe hF0 k l
    have h3 : ∀ k, vF_56g h m g k = vG_57g h m (foldE h g) k := fun k => rfl
    rw [h3, h3, h2] at h1
    exact_mod_cast h1.symm
  funext ω
  simp only [diagPi_56g, kerPi_56g, diagG_57g, kerG_57g, hS]
  rfl

lemma smul_zE_inj_58d {h : ℝ} (hh : 0 < h) {m : Fin n → Fin d → ℤ} (hm : Function.Injective m) :
    Function.Injective fun k => h • (zE (m k) : EuclideanSpace ℝ (Fin d)) := by
  intro a b hab
  refine hm (funext fun i => ?_)
  have h1 := congrFun (congrArg WithLp.ofLp hab) i
  have h2 : h * (m a i : ℝ) = h * (m b i : ℝ) := by simpa [zE, zvec] using h1
  exact_mod_cast mul_left_cancel₀ hh.ne' h2

/-- `lem:trace`: `2I_{h,jj} ≤ ∫_{C_h}s_{θ,j}²Π(ω,ω)dω`. -/
theorem trace_ineq_58d {Θ' : Set (P3Vec q)} {f : P3Vec q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {c C β : ℝ}
    (H : AssAB_56a Θ' f γ c C β) (hΘ : IsOpen Θ') {θ : P3Vec q} (hθ : θ ∈ Θ') (j : Fin q) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    {m : Fin n → Fin d → ℤ} (hm : Function.Injective m) :
    2 * fisherJJ_58d h m f θ j ≤ ∫ ω in Ch h, scoreS_58d h f θ j ω ^ 2 * diagG_57g h m (foldE h (f θ)) ω := by
  have hg := gridSymb_58d H hθ hh
  have hpos := pos_58d H hθ
  obtain ⟨K, -, hK⟩ := score_le_58d H hθ j
  have hB := (hK h hh hh1).1
  have hF0 : ∀ ω : E, 0 < foldE h (f θ) ω := fun ω =>
    (hg.summable _).tsum_pos (fun q => (hpos _).le) 0 (hpos _)
  obtain ⟨-, -, -, -, -, h6, h7⟩ := lem_trace_paper_56g hh hm hg hpos
  obtain ⟨T, hT1, -, -, hT2⟩ := h6 (dJ_58d f θ j) (scoreS_58d h f θ j) C (gridSymb_dJ_58d H hΘ hθ j hh) hB
    fun ω => (div_mul_cancel₀ _ (hF0 ω).ne').symm
  have e : ∀ (k : Fin q) (t : ℝ), (WithLp.toLp 2 (WithLp.ofLp θ + t • Pi.single k (1 : ℝ)) : P3Vec q) =
      θ + t • EuclideanSpace.single k 1 := fun k t => by
    ext i; simp [Pi.single_apply]
  obtain ⟨T', hT1', hT2'⟩ := h7 q (fun x => f (WithLp.toLp 2 x)) (WithLp.ofLp θ) (fun k => dJ_58d f θ k) C rfl
    (fun k ω => by
      simp only [e]
      have h0 : θ + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ) = θ := by simp
      have := line_deriv_58d H hΘ (θ := θ) k (t := 0) (by rw [h0]; exact hθ) ω
      rwa [h0] at this)
    (fun k => gridSymb_dJ_58d H hΘ hθ k hh)
    (fun k ω => ((score_le_58d H hθ k).choose_spec.2 h hh hh1).1 ω)
    (fun k => by simp only [e]; exact hasDerivAt_SigG_58d H hΘ hθ k h m) j j
  simp only [e, ← sq] at hT2'
  have hTT : (T : ℂ) = (T' : ℂ) := hasTr_unique_56g hT1 hT1'
  have : T = T' := by exact_mod_cast hTT
  have h8 : fisherJJ_58d h m f θ j = 1 / 2 * T' := hT2'
  rw [← diag_eq_58d hh hg hpos, h8, ← this]
  linarith

set_option maxHeartbeats 1000000 in
/-- `prop:secondorder` along one family of designs (`n h` distinct points of `hℤ^d ∩ D` for each `h`). -/
theorem secondorder_family_58d {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hD0 : 0 < volume.real D)
    (hL : LipBoundary_56e D) {Θ' : Set (P3Vec q)} (hΘ : IsOpen Θ') {f : P3Vec q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ}
    {c C β : ℝ} (H : AssAB_56a Θ' f γ c C β) {θ : P3Vec q} (hθ : θ ∈ Θ') (J : Fin q) (hJ : γ J = d / 2)
    (N : ℝ → ℕ) (m : ∀ h, Fin (N h) → Fin d → ℤ) (hm : ∀ h, 0 < h → Function.Injective (m h))
    (hmD : ∀ h, 0 < h → ∀ k, h • zE (m h k) ∈ D) :
    ∃ B h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → fisherJJ_58d h (m h) f θ J ≤ whittleJJ_58d D h f θ J + B := by
  classical
  have hcl : (volume (closure D)).toReal = volume.real D := by
    rw [Measure.real]; congr 1
    refine le_antisymm ?_ (measure_mono subset_closure)
    calc volume (closure D) ≤ volume (D ∪ frontier D) := measure_mono (by rw [closure_eq_self_union_frontier])
      _ ≤ volume D + volume (frontier D) := measure_union_le _ _
      _ = volume D := by rw [volume_frontier_56e hD hL, add_zero]
  have hC := (H.C_pos hθ).le
  have hs0 : 0 ≤ 2 * β := (Nat.cast_nonneg d).trans H.decay.le
  have hc' : 0 < c * (√(d : ℝ) + 1) ^ (-(2 * β)) := mul_pos H.c_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hgrad : ∀ η, ‖fderiv ℝ (f θ) η‖ ≤ √d * C * GaussianLean.wEnv 1 η * f θ η := fun η => by
    refine (norm_fderiv_le_sqrt_mul_gradNorm (((H.c1 θ hθ).1.differentiable one_ne_zero) η)).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((H.b2 θ hθ η).trans ?_) (Real.sqrt_nonneg _)
    rw [← mul_assoc]
    have := (pos_58d H hθ η).le
    have := wEnvE_le_wEnv (d := d) zero_le_one η
    gcongr
  have hPF := p3PcFactsHyp_foldE hc' (fun η => (sup_58d H hθ η).1) (fun η => (sup_58d H hθ η).2) H.decay
    (by positivity : 0 ≤ √(d : ℝ) * C) (H.c1 θ hθ).1.continuous.measurable
    (fun η => (((H.c1 θ hθ).1.differentiable one_ne_zero) η).hasFDerivAt) hgrad
  obtain ⟨K, hK0, hK⟩ := score_le_58d H hθ J
  set Nk : ℝ := 2 * β + ((d : ℝ) + 1) + (d : ℝ) + 5 / 2
  obtain ⟨CD, Cdec, hCD, hker⟩ := scaledKernels_56e hD hL Nk
  have hgm : ∀ h, Measurable (foldE (d := d) h (f θ)) := fun h =>
    (measurable_foldSum (H.c1 θ hθ).1.continuous.measurable h).comp (WithLp.measurable_ofLp ..)
  have hdm : ∀ h, Measurable (foldE (d := d) h (dJ_58d f θ J)) := fun h =>
    (measurable_foldSum ((H.c1 θ hθ).2 J).continuous.measurable h).comp (WithLp.measurable_ofLp ..)
  set T : ℝ → Finset E := fun h => if 0 < h then Finset.univ.image fun k => h • (zE (m h k) : E) else ∅
  have hTr : P2SecondOrderTrace D (fun h => foldE h (f θ)) T (fun h => scoreS_58d h f θ J)
      (fun h => diagG_57g h (m h) (foldE h (f θ))) (fun h => fisherJJ_58d h (m h) f θ J)
      (fun h => whittleJJ_58d D h f θ J) (K ^ 2) := by
    have basics : ∀ h, 0 < h → IntegrableOn (foldE (d := d) h (f θ)) (Ch h) ∧ (∀ ω : E, foldE h (f θ) (-ω) = foldE h (f θ) ω) ∧
        ∀ ω : E, 0 < foldE h (f θ) ω := fun h hh =>
      ⟨(foldDens_of_56g hh (gridSymb_58d H hθ hh) fun ω => (pos_58d H hθ ω).le).integrableOn_foldE,
        fun ω => foldE_neg_of_even (H.even θ hθ) ω, hPF.pos h hh⟩
    refine
      { sub := fun h t ht => ?_
        grid := fun h hh t ht => ?_
        pi_le := fun h hh hh1 ω B hB => ?_
        pi_nonneg := fun h hh hh1 ω => (diagG_le_57g hh (hgm h) (basics h hh).1 (basics h hh).2.1 (basics h hh).2.2 (hm h hh) ω).1
        pi_meas := fun h => ?_
        score := fun h hh hh1 ω hω => ?_
        score_meas := fun h => (hdm h).div (hgm h)
        trace := fun h hh hh1 => trace_ineq_58d H hΘ hθ J hh hh1 (hm h hh)
        whittle := fun h hh hh1 => ?_ }
    · by_cases hh : 0 < h
      · simp only [T, if_pos hh] at ht
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ht
        exact hmD h hh k
      · simp [T, if_neg hh] at ht
    · simp only [T, if_pos hh] at ht
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ht
      exact ⟨m h k, (latticePt_eq_smul_zE h (m h k)).symm⟩
    · have hB0 : 0 ≤ B := by
        have := hB 0 1 zero_le_one (by
          have : trigPoly (T h) (0 : E → ℂ) = fun _ => 0 := by funext x; simp [trigPoly]
          rw [this]; simp [gridNorm])
        rw [mul_one] at this
        exact le_trans (mul_nonneg ((basics h hh).2.2 ω).le (sq_nonneg _)) this
      refine (diagG_le_57g hh (hgm h) (basics h hh).1 (basics h hh).2.1 (basics h hh).2.2 (hm h hh) ω).2 B hB0
        fun a N₀ hN hle => ?_
      simp only [sum_wave_57g (smul_zE_inj_58d hh (hm h hh))] at hle ⊢
      have hTh : T h = Finset.univ.image fun k => h • (zE (m h k) : E) := by simp only [T, if_pos hh]
      rw [← hTh] at hle ⊢
      exact hB _ N₀ hN hle
    · unfold diagG_57g kerG_57g
      have hv : ∀ k, Measurable (vGf_57g h (m h) (foldE h (f θ)) k) := fun k =>
        (Complex.measurable_ofReal.comp (hgm h).sqrt).mul (continuous_gwave h (m h k)).measurable
      exact Complex.measurable_re.comp (Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ =>
        measurable_const.mul ((hv k).mul (Complex.continuous_conj.measurable.comp (hv l))))
    · have h1 := (hK h hh hh1).2 ω hω
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow, ← Real.rpow_natCast ((1 + ‖ω‖) ^ (-(γ J))) 2, ← Real.rpow_mul (by positivity), hJ] at h2
      refine h2.trans (le_of_eq ?_)
      congr 2; push_cast; ring
    · simp only [whittleJJ_58d, hcl]
      have : (0 : ℝ) < (2 * π) ^ d := by positivity
      field_simp
  exact P2_prop_secondorder_grid hD (by rw [hcl]; exact hD0) (sq_nonneg K) hCD hs0 (by simp only [Nk]; linarith) hker hPF
    (fun h _ => foldE_add_dual h (f θ)) hTr

/-- **`prop:secondorder`** (second-order upper bound). `D` is bounded, `|D| > 0`, with a Lipschitz boundary (`LipBoundary_56e`:
locally the region on one side of a Lipschitz graph); Assumptions A-B hold on the open set `Θ'` (`AssAB_56a`); `θ ∈ Θ'` (the
truth); `θ_J` has order `γ_J = d/2`. Then there are `B` and `h₀ > 0` with
`I_{h,JJ} ≤ Ĩ_{h,JJ} + B` for all `0 < h ≤ h₀` and **every** set of distinct grid points `h m_1, …, h m_n ∈ hℤ^d ∩ D`, in
particular for the full grid `G_h = hℤ^d ∩ D`. `I_{h,JJ}` is the Fisher information (`fisherJJ_58d`), `Ĩ_{h,JJ}` the Whittle
information (`whittleJJ_58d`); `B`, `h₀` do not depend on the design. -/
theorem prop_secondorder_paper_58d {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hD0 : 0 < volume.real D)
    (hL : LipBoundary_56e D) {Θ' : Set (P3Vec q)} (hΘ : IsOpen Θ') {f : P3Vec q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ}
    {c C β : ℝ} (H : AssAB_56a Θ' f γ c C β) {θ : P3Vec q} (hθ : θ ∈ Θ') (J : Fin q) (hJ : γ J = d / 2) :
    ∃ B h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ (n : ℕ) (m : Fin n → Fin d → ℤ), Function.Injective m →
      (∀ k, h • zE (m k) ∈ D) → fisherJJ_58d h m f θ J ≤ whittleJJ_58d D h f θ J + B := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : ∀ k : ℕ, ∃ h : ℝ, 0 < h ∧ h ≤ 1 / ((k : ℝ) + 1) ∧ ∃ (n : ℕ) (m : Fin n → Fin d → ℤ), Function.Injective m ∧
      (∀ i, h • zE (m i) ∈ D) ∧ whittleJJ_58d D h f θ J + k < fisherJJ_58d h m f θ J := fun k => by
    obtain ⟨h, a, b, n, m, c, e, g⟩ := hcon k (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨h, a, b, n, m, c, e, g⟩
  choose hs hs0 hsle nn mm hinj hmem hbad using h1
  -- the last index with mesh `h`
  have hfin : ∀ h : ℝ, 0 < h → {k : ℕ | hs k = h}.Finite := fun h hh => by
    refine (Set.finite_Iic ⌈1 / h⌉₊).subset fun k hk => ?_
    have h2 := hsle k
    rw [show hs k = h from hk, le_div_iff₀ (by positivity)] at h2
    have h3 : (k : ℝ) ≤ 1 / h := by rw [le_div_iff₀ hh]; nlinarith
    exact_mod_cast h3.trans (Nat.le_ceil _)
  set P : ℝ → Prop := fun h => 0 < h ∧ {k : ℕ | hs k = h}.Nonempty
  have hmax : ∀ h, P h → ∃ k, hs k = h ∧ ∀ k', hs k' = h → k' ≤ k := fun h hP => by
    obtain ⟨k, hk, hk'⟩ := (hfin h hP.1).exists_maximalFor id _ hP.2
    exact ⟨k, hk, fun k' h' => (le_total k' k).elim id fun hle => hk' h' hle⟩
  have hdes : ∀ h : ℝ, ∃ x : Σ n : ℕ, Fin n → Fin d → ℤ, (0 < h → Function.Injective x.2 ∧ ∀ i, h • zE (x.2 i) ∈ D) ∧
      (∀ k, hs k = h → whittleJJ_58d D h f θ J + k < fisherJJ_58d h x.2 f θ J) := fun h => by
    by_cases hP : P h
    · obtain ⟨k, rfl, hk⟩ := hmax h hP
      refine ⟨⟨nn k, mm k⟩, fun _ => ⟨hinj k, hmem k⟩, fun k' hk' => lt_of_le_of_lt ?_ (hbad k)⟩
      have : (k' : ℝ) ≤ k := by exact_mod_cast hk k' hk'
      linarith
    · refine ⟨⟨0, Fin.elim0⟩, fun _ => ⟨fun a => a.elim0, fun a => a.elim0⟩, fun k hk => absurd ⟨hk ▸ hs0 k, k, hk⟩ hP⟩
  choose x hx1 hx2 using hdes
  obtain ⟨B, h₀, hh₀, hfam⟩ := secondorder_family_58d hD hD0 hL hΘ H hθ J hJ (fun h => (x h).1) (fun h => (x h).2)
    (fun h hh => (hx1 h hh).1) fun h hh => (hx1 h hh).2
  obtain ⟨k, hk⟩ := exists_nat_ge (max B (1 / h₀))
  have h2 : hs k ≤ h₀ := by
    refine (hsle k).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have := (le_max_right B (1 / h₀)).trans hk
    rw [div_le_iff₀ hh₀] at this
    nlinarith
  have h3 := hfam (hs k) (hs0 k) h2
  have h4 := hx2 (hs k) k rfl
  linarith [(le_max_left B (1 / h₀)).trans hk]

end MLEJets.SecondR58d

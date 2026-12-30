import MLEJets.Bridge.Part3ElemInputs
import GaussianLean.Elementary.LinearFormsPi
import GaussianLean.Lattice.TsumDerivSymb

/-!
# E4: differentiation of the folded symbols under the lattice sum (`P3PcSymbDiff`, `P3PcUnifDiff`)

For the concrete model of Assumptions A–B (`P3AssABEuclid`, bounds on `Θ' ⊆ ℝ^q × N`) with the smoothness clause of
Assumption B ("`θ ↦ f_θ(ω)` is `C²`", `P3AssBDiff`: on each open slice `{t | (t,η) ∈ Θ'}`, `∂_af_θ = dθ`,
`∂_b∂_af_θ = d2θ`, the second derivatives continuous), along the local parametrization `θ₀ + Δₙu` (`p3Loc`):

* `hasFDerivAt_foldSum_loc`: `∂_{u_a}(G_{θ₀+Δu})_h = Δ_a (∂_aG)_h`, termwise (`hasFDerivAt_foldSum_param`; dominating
  function `max 1 A·|C|(1+|ω|)^{-s}`, from (B1) and Assumption A);
* `p3PcSymbDiff_ofFold`: **`P3PcSymbDiff`** for the folded representation `FinRep.ofFold`;
* `p3PcUnifDiff_of_assAB`: **`P3PcUnifDiff`** with `Df`, `D2f` the explicit termwise derivatives.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix

variable {d q : ℕ} {N : Type*}

/-- **Assumption B, smoothness clause** ("`θ ↦ f_θ(ω)` is `C²`" on the open set `Θ'`), with the nuisance held fixed:
the slices of `Θ'` are open, `dθ`, `d2θ` are the first and second partial derivatives in the jet coordinates, and
the second derivatives are continuous. -/
structure P3AssBDiff (Θ' : Set ((Fin q → ℝ) × N)) (fθ : (Fin q → ℝ) × N → (Fin d → ℝ) → ℝ)
    (dθ : (Fin q → ℝ) × N → Fin q → (Fin d → ℝ) → ℝ) (d2θ : (Fin q → ℝ) × N → Fin q → Fin q → (Fin d → ℝ) → ℝ) :
    Prop where
  open_slice : ∀ e, IsOpen {t | (t, e) ∈ Θ'}
  d1 : ∀ p ∈ Θ', ∀ ω, HasFDerivAt (fun t => fθ (t, p.2) ω)
    (∑ a, dθ p a ω • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a) p.1
  d2 : ∀ p ∈ Θ', ∀ a ω, HasFDerivAt (fun t => dθ (t, p.2) a ω)
    (∑ b, d2θ p a b ω • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) b) p.1
  cont2 : ∀ e a b ω, ContinuousOn (fun t => d2θ (t, e) a b ω) {t | (t, e) ∈ Θ'}

/-- The local parametrization `θ₀ + Δu` (`Δ = diag(δ)`). -/
def p3Loc (θ₀ δ u : Fin q → ℝ) : Fin q → ℝ := θ₀ + fun a => δ a * u a

/-- `diag(δ)` as a continuous linear map. -/
noncomputable def diagCLM (δ : Fin q → ℝ) : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) :=
  ContinuousLinearMap.pi fun a => δ a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a

lemma hasFDerivAt_p3Loc (θ₀ δ u : Fin q → ℝ) : HasFDerivAt (p3Loc θ₀ δ) (diagCLM δ) u := by
  have e : p3Loc θ₀ δ = fun u => θ₀ + diagCLM δ u := by
    funext u; ext a; simp [p3Loc, diagCLM]
  rw [e]; exact (diagCLM δ).hasFDerivAt.const_add θ₀

lemma continuous_p3Loc (θ₀ δ : Fin q → ℝ) : Continuous (p3Loc θ₀ δ) := by
  unfold p3Loc; fun_prop

/-- **The folded symbol differentiated in `u` along `θ₀ + Δu`** (termwise; a generic level `G` with partial
derivatives `G1`, bounded together by `B(1+|ω|)^{-s}` on `Θ'`). -/
theorem hasFDerivAt_foldSum_loc {Θ' : Set ((Fin q → ℝ) × N)} {G : (Fin q → ℝ) × N → (Fin d → ℝ) → ℝ}
    {G1 : (Fin q → ℝ) × N → Fin q → (Fin d → ℝ) → ℝ} {B s h : ℝ} (hs : (d : ℝ) < s) (hh : 0 < h) (hB : 0 ≤ B)
    {e : N} (hS : IsOpen {t | (t, e) ∈ Θ'})
    (hG : ∀ p ∈ Θ', ∀ ω, HasFDerivAt (fun t => G (t, p.2) ω)
      (∑ a, G1 p a ω • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a) p.1)
    (hb : ∀ p ∈ Θ', ∀ ω, |G p ω| ≤ B * (1 + ‖ω‖) ^ (-s) ∧ ∀ a, |G1 p a ω| ≤ B * (1 + ‖ω‖) ^ (-s))
    (θ₀ δ u : Fin q → ℝ) (hu : (p3Loc θ₀ δ u, e) ∈ Θ') (ω : Fin d → ℝ) :
    HasFDerivAt (fun v => foldSum h (G (p3Loc θ₀ δ v, e)) ω)
      (∑ a, (δ a * foldSum h (G1 (p3Loc θ₀ δ u, e) a) ω) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a) u := by
  obtain ⟨L, hL, hLw⟩ := hasFDerivAt_foldSum_param (G := fun t => G (t, e))
    (G' := fun t η => ∑ a, G1 (t, e) a η • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a)
    (B := (1 + q) * B) hS hs hh (fun t ht η => hG (t, e) ht η)
    (fun t ht η => (hb (t, e) ht η).1.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hB (by linarith [(Nat.cast_nonneg q : (0:ℝ) ≤ q)])) (by positivity)))
    (fun t ht η => (norm_sum_smul_proj_le (hb (t, e) ht η).2).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hB)
        (by positivity))) hu ω
  refine (hL.comp u (hasFDerivAt_p3Loc θ₀ δ u)).congr_fderiv (clm_ext_single fun a => ?_)
  rw [ContinuousLinearMap.comp_apply, hLw, MLEJets.Bridge.FinRep.sum_smul_proj_single]
  have e1 : diagCLM δ (Pi.single a 1) = δ a • Pi.single a 1 := by
    ext b; by_cases hb : b = a <;> simp [diagCLM, hb]
  rw [e1]
  have e2 : (fun η => (∑ b, G1 (p3Loc θ₀ δ u, e) b η •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) b) (δ a • Pi.single a 1)) =
      fun η => δ a * G1 (p3Loc θ₀ δ u, e) a η := by
    funext η; rw [map_smul, MLEJets.Bridge.FinRep.sum_smul_proj_single, smul_eq_mul]
  rw [e2]
  unfold foldSum
  exact tsum_mul_left

/-- The pointwise dominating bounds from Assumptions A, (B1) on `Θ'`, with `B = max 1 A·|C|`. -/
lemma assAB_dom {Θ' : Set ((Fin q → ℝ) × N)} {fθ : (Fin q → ℝ) × N → (Fin d → ℝ) → ℝ}
    {dθ : (Fin q → ℝ) × N → Fin q → (Fin d → ℝ) → ℝ} {d2θ : (Fin q → ℝ) × N → Fin q → Fin q → (Fin d → ℝ) → ℝ}
    {γ : Fin q → ℝ} {c C A s : ℝ} (hAB : P3AssABEuclid Θ' fθ dθ d2θ γ c C A s) {p} (hp : p ∈ Θ')
    (ω : Fin d → ℝ) :
    |fθ p ω| ≤ max 1 A * |C| * (1 + ‖ω‖) ^ (-s) ∧ (∀ a, |dθ p a ω| ≤ max 1 A * |C| * (1 + ‖ω‖) ^ (-s)) ∧
      ∀ a b, |d2θ p a b ω| ≤ max 1 A * |C| * (1 + ‖ω‖) ^ (-s) := by
  set E := (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖)
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hAB.s_gt.le
  have hE : E ^ (-s) ≤ (1 + ‖ω‖) ^ (-s) := by
    have : ‖ω‖ ≤ ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖ := by
      simpa using MLEJets.PcLower.norm_ofLp_le (WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))
    exact rpow_le_rpow_of_nonpos (by positivity) (by simp only [E]; linarith) (by linarith)
  have hf0 : 0 ≤ fθ p ω := le_trans (by have := hAB.c_pos; positivity) (hAB.lo p hp ω)
  have hW0 : 0 ≤ (1 + ‖ω‖) ^ (-s) := by positivity
  have hf : fθ p ω ≤ |C| * (1 + ‖ω‖) ^ (-s) :=
    (hAB.hi p hp ω).trans (mul_le_mul (le_abs_self C) hE (by positivity) (abs_nonneg C))
  have hw : ∀ g : ℝ, 0 ≤ g → E ^ (-g) ≤ 1 := fun g hg =>
    rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))])
      (by linarith)
  have hA := hAB.A_nonneg
  have hAf : A * fθ p ω ≤ max 1 A * |C| * (1 + ‖ω‖) ^ (-s) := by
    rw [mul_assoc]; exact mul_le_mul (le_max_right _ _) hf hf0 (by positivity)
  refine ⟨?_, fun a => ?_, fun a b => ?_⟩
  · rw [abs_of_nonneg hf0, mul_assoc]
    exact hf.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · refine (hAB.d1 p hp a ω).trans (le_trans ?_ hAf)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA (hw _ (hAB.γ_nonneg a))) hf0
  · refine (hAB.d2 p hp a b ω).trans (le_trans ?_ hAf)
    refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA ?_) hf0
    exact (mul_le_mul (hw _ (hAB.γ_nonneg a)) (hw _ (hAB.γ_nonneg b)) (by positivity) zero_le_one).trans_eq (one_mul 1)

variable {Θ' : Set ((Fin q → ℝ) × N)} {fθ : (Fin q → ℝ) × N → (Fin d → ℝ) → ℝ}
  {dθ : (Fin q → ℝ) × N → Fin q → (Fin d → ℝ) → ℝ} {d2θ : (Fin q → ℝ) × N → Fin q → Fin q → (Fin d → ℝ) → ℝ}
  {γ : Fin q → ℝ} {c C A s : ℝ}

/-- First level: `∂_{u_a}(f_{θ₀+Δu,e})_h = Δ_a(∂_af)_h` under Assumptions A–B. -/
theorem hasFDerivAt_foldSum_loc_f (hAB : P3AssABEuclid Θ' fθ dθ d2θ γ c C A s) (hB : P3AssBDiff Θ' fθ dθ d2θ)
    {h : ℝ} (hh : 0 < h) (e : N) (θ₀ δ u : Fin q → ℝ) (hu : (p3Loc θ₀ δ u, e) ∈ Θ') (ω : Fin d → ℝ) :
    HasFDerivAt (fun v => foldSum h (fθ (p3Loc θ₀ δ v, e)) ω)
      (∑ a, (δ a * foldSum h (dθ (p3Loc θ₀ δ u, e) a) ω) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a) u :=
  hasFDerivAt_foldSum_loc hAB.s_gt hh (by positivity) (hB.open_slice e) hB.d1
    (fun _ hp ω => ⟨(assAB_dom hAB hp ω).1, (assAB_dom hAB hp ω).2.1⟩) θ₀ δ u hu ω

/-- Second level: `∂_{u_b}((∂_af)_{θ₀+Δu,e})_h = Δ_b(∂_a∂_bf)_h` under Assumptions A–B. -/
theorem hasFDerivAt_foldSum_loc_d (hAB : P3AssABEuclid Θ' fθ dθ d2θ γ c C A s) (hB : P3AssBDiff Θ' fθ dθ d2θ)
    {h : ℝ} (hh : 0 < h) (e : N) (a : Fin q) (θ₀ δ u : Fin q → ℝ) (hu : (p3Loc θ₀ δ u, e) ∈ Θ')
    (ω : Fin d → ℝ) :
    HasFDerivAt (fun v => foldSum h (dθ (p3Loc θ₀ δ v, e) a) ω)
      (∑ b, (δ b * foldSum h (d2θ (p3Loc θ₀ δ u, e) a b) ω) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) b) u :=
  hasFDerivAt_foldSum_loc (G := fun p => dθ p a) (G1 := fun p b => d2θ p a b) hAB.s_gt hh (by positivity)
    (hB.open_slice e) (fun p hp ω => hB.d2 p hp a ω)
    (fun _ hp ω => ⟨(assAB_dom hAB hp ω).2.1 a, (assAB_dom hAB hp ω).2.2 a⟩) θ₀ δ u hu ω

/-- **E4: `P3PcUnifDiff` from Assumptions A–B** (with the `C²` clause `P3AssBDiff`), for the parametrization
`θ₀ + Δₙu` with nuisance `η*`, `θ₀ + Δₙu ∈ Θ'` for `|u| ≤ T` and large `n`, and `Df`, `D2f` the termwise derivatives
`∑_a Δ_a(∂_af)_h e_a^*`, `∑_b Δ_b(∂_a∂_bf)_h e_b^*`. -/
theorem p3PcUnifDiff_of_assAB {r : ℕ} {Θ' : Set ((Fin q → ℝ) × P3Vec r)} {fθ : (Fin q → ℝ) × P3Vec r → (Fin d → ℝ) → ℝ}
    {dθ : (Fin q → ℝ) × P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
    {d2θ : (Fin q → ℝ) × P3Vec r → Fin q → Fin q → (Fin d → ℝ) → ℝ}
    (hAB : P3AssABEuclid Θ' fθ dθ d2θ γ c C A s) (hB : P3AssBDiff Θ' fθ dθ d2θ)
    (M : P3Model q r) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (θ₀ : Fin q → ℝ) (ηs : P3Vec r)
    (hθ : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u ∈ Metric.closedBall (0 : Fin q → ℝ) T, (p3Loc θ₀ (M.Δ n) u, ηs) ∈ Θ') :
    P3PcUnifDiff M h (fun n u e => fθ (p3Loc θ₀ (M.Δ n) u, e)) (fun n u e a => dθ (p3Loc θ₀ (M.Δ n) u, e) a)
      (fun n u e a b => d2θ (p3Loc θ₀ (M.Δ n) u, e) a b)
      (fun n v ω => ∑ a, (M.Δ n a * foldSum (h n) (dθ (p3Loc θ₀ (M.Δ n) v, ηs) a) ω) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a)
      (fun n a v ω => ∑ b, (M.Δ n b * foldSum (h n) (d2θ (p3Loc θ₀ (M.Δ n) v, ηs) a b) ω) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) b) ηs := by
  intro T
  filter_upwards [hθ T] with n hn ω _ v hv
  exact ⟨hasFDerivAt_foldSum_loc_f hAB hB (hh n) ηs θ₀ (M.Δ n) v (hn v hv) ω,
    fun a => FinRep.sum_smul_proj_single _ a,
    fun a => ⟨hasFDerivAt_foldSum_loc_d hAB hB (hh n) ηs a θ₀ (M.Δ n) v (hn v hv) ω,
      fun b => FinRep.sum_smul_proj_single _ b⟩⟩

/-- **E4: `P3PcSymbDiff` from Assumptions A–B** for the folded representation `FinRep.ofFold` of the concrete model
`f_{u,η} = f_{(θ₀+Δₙu, η)}`: `θ₀ + Δₙu ∈ Θ'` on `𝒰ₙ × H`, and on `|u| ≤ T` at `η₀` for large `n`. -/
theorem p3PcSymbDiff_ofFold (hAB : P3AssABEuclid Θ' fθ dθ d2θ γ c C A s) (hB : P3AssBDiff Θ' fθ dθ d2θ)
    {m : ℕ → ℕ} (K : ℕ → ℕ) (Φ : ∀ n, Matrix (Fin (K n)) (Fin (m n)) ℝ) (Φ_iso : ∀ n, (Φ n)ᵀ * Φ n = 1) (η₀ : N)
    (Δ : ℕ → Fin q → ℝ) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (node : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (θ₀ : Fin q → ℝ) (f0 : ℕ → (Fin d → ℝ) → ℝ) (hf0 : ∀ n, fθ (p3Loc θ₀ (Δ n) 0, η₀) = f0 n)
    (hpos : ∀ n j, foldSum (h n) (f0 n) (WithLp.ofLp (node n j)) ≠ 0) (γ' : Fin q → ℝ) (Cs : ℝ)
    (ρ : ∀ n, Fin (K n) → ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N)
    (hθ : ∀ n, ∀ u ∈ 𝒰 n, ∀ e ∈ H, (p3Loc θ₀ (Δ n) u, e) ∈ Θ')
    (hθ₀ : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u ∈ Metric.closedBall (0 : Fin q → ℝ) T, (p3Loc θ₀ (Δ n) u, η₀) ∈ Θ') :
    P3PcSymbDiff (FinRep.ofFold K Φ Φ_iso η₀ Δ h node (fun n u e => fθ (p3Loc θ₀ (Δ n) u, e))
      (fun n u e a => dθ (p3Loc θ₀ (Δ n) u, e) a) (fun n u e a b => d2θ (p3Loc θ₀ (Δ n) u, e) a b) f0 hf0 hpos
      γ' Cs ρ) 𝒰 H := by
  refine ⟨Filter.Eventually.of_forall fun n u hu η hη j => ⟨?_, fun a => ?_⟩, fun T => ?_⟩
  · set Z := foldSum (h n) (f0 n) (WithLp.ofLp (node n j))
    have core := ((hasFDerivAt_foldSum_loc_f hAB hB (hh n) η θ₀ (Δ n) u (hθ n u hu η hη)
      (WithLp.ofLp (node n j))).mul_const Z⁻¹).sub_const 1
    simp only [← div_eq_mul_inv] at core
    refine core.congr_fderiv (clm_ext_single fun a => ?_)
    change Z⁻¹ * (∑ b, _ : (Fin q → ℝ) →L[ℝ] ℝ) (Pi.single a 1) = (∑ b, _ : (Fin q → ℝ) →L[ℝ] ℝ) (Pi.single a 1)
    rw [FinRep.sum_smul_proj_single, FinRep.sum_smul_proj_single]; ring
  · set Z := foldSum (h n) (f0 n) (WithLp.ofLp (node n j))
    have core := ((hasFDerivAt_foldSum_loc_d hAB hB (hh n) η a θ₀ (Δ n) u (hθ n u hu η hη)
      (WithLp.ofLp (node n j))).mul_const Z⁻¹).const_mul (Δ n a)
    have efun : (fun v => (FinRep.ofFold K Φ Φ_iso η₀ Δ h node (fun n u e => fθ (p3Loc θ₀ (Δ n) u, e))
        (fun n u e a => dθ (p3Loc θ₀ (Δ n) u, e) a) (fun n u e a b => d2θ (p3Loc θ₀ (Δ n) u, e) a b) f0 hf0 hpos
        γ' Cs ρ).Dr n v η j (Pi.single a 1)) =
        fun v => Δ n a * (foldSum (h n) (dθ (p3Loc θ₀ (Δ n) v, η) a) (WithLp.ofLp (node n j)) * Z⁻¹) := by
      funext v
      change (∑ b, _ : (Fin q → ℝ) →L[ℝ] ℝ) (Pi.single a 1) = _
      rw [FinRep.sum_smul_proj_single, div_eq_mul_inv]
    rw [efun]
    refine core.congr_fderiv (clm_ext_single fun b => ?_)
    change Δ n a * (Z⁻¹ * (∑ c, _ : (Fin q → ℝ) →L[ℝ] ℝ) (Pi.single b 1)) = (∑ c, _ : (Fin q → ℝ) →L[ℝ] ℝ) (Pi.single b 1)
    rw [FinRep.sum_smul_proj_single, FinRep.sum_smul_proj_single]; ring
  · filter_upwards [hθ₀ T] with n hn a j
    have hc : ∀ b, ContinuousOn (fun u => foldSum (h n) (d2θ (p3Loc θ₀ (Δ n) u, η₀) a b)
        (WithLp.ofLp (node n j))) (Metric.closedBall 0 T) := fun b =>
      continuousOn_foldSum_param (G := fun u => d2θ (p3Loc θ₀ (Δ n) u, η₀) a b) hAB.s_gt (hh n)
        (fun ω => (hB.cont2 η₀ a b ω).comp (continuous_p3Loc _ _).continuousOn (fun u hu => hn u hu))
        (fun u hu ω => (assAB_dom hAB (hn u hu) ω).2.2 a b) _
    change ContinuousOn (fun u => ∑ b, (Δ n a * Δ n b * (foldSum (h n) (d2θ (p3Loc θ₀ (Δ n) u, η₀) a b)
      (WithLp.ofLp (node n j)) / foldSum (h n) (f0 n) (WithLp.ofLp (node n j)))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) b) (Metric.closedBall 0 T)
    exact continuousOn_finsetSum _ fun b _ =>
      (continuousOn_const.mul ((hc b).div_const _)).smul
        continuousOn_const

lemma p3Loc_zero (θ₀ δ : Fin q → ℝ) : p3Loc θ₀ δ 0 = θ₀ := by
  funext a; simp [p3Loc]

/-- **`P3PcFoldInput` from Assumptions A–B** for the folded representation of the concrete model with base density
`f_{(θ₀,η₀)}`: E3 (`p3DensU_of_assAB`) and E4 (`p3PcSymbDiff_ofFold`), given balls in `𝒰ₙ`, `η₀ ∈ H`,
`θ₀ + Δₙu ∈ Θ'` on `𝒰ₙ × H` and `C₁ = Cs ≥ A·foldOneConst C s d/c'` ("for a suitable `C₁`"). -/
theorem p3PcFoldInput_ofFold (hAB : P3AssABEuclid Θ' fθ dθ d2θ γ c C A s) (hB : P3AssBDiff Θ' fθ dθ d2θ)
    {m : ℕ → ℕ} (K : ℕ → ℕ) (Φ : ∀ n, Matrix (Fin (K n)) (Fin (m n)) ℝ) (Φ_iso : ∀ n, (Φ n)ᵀ * Φ n = 1) (η₀ : N)
    (Δ : ℕ → Fin q → ℝ) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (node : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (θ₀ : Fin q → ℝ) (hθ₀ : (θ₀, η₀) ∈ Θ')
    (hpos : ∀ n j, foldSum (h n) (fθ (θ₀, η₀)) (WithLp.ofLp (node n j)) ≠ 0) (Cs : ℝ)
    (ρ : ∀ n, Fin (K n) → ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N)
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) (hη₀ : η₀ ∈ H)
    (hθ : ∀ n, ∀ u ∈ 𝒰 n, ∀ e ∈ H, (p3Loc θ₀ (Δ n) u, e) ∈ Θ')
    (hCs : A * (foldOneConst C s d / (c * (max 1 √d) ^ (-s))) ≤ Cs) :
    P3PcFoldInput (FinRep.ofFold K Φ Φ_iso η₀ Δ h node (fun n u e => fθ (p3Loc θ₀ (Δ n) u, e))
      (fun n u e a => dθ (p3Loc θ₀ (Δ n) u, e) a) (fun n u e a b => d2θ (p3Loc θ₀ (Δ n) u, e) a b)
      (fun _ => fθ (θ₀, η₀)) (fun n => by rw [p3Loc_zero]) hpos γ Cs ρ) Δ h γ node Cs 𝒰 H
      (fun n u e => fθ (p3Loc θ₀ (Δ n) u, e)) (fun n u e a => dθ (p3Loc θ₀ (Δ n) u, e) a)
      (fun n u e a b => d2θ (p3Loc θ₀ (Δ n) u, e) a b) (fun _ => fθ (θ₀, η₀)) := by
  refine ⟨hball, p3PcSymbDiff_ofFold hAB hB K Φ Φ_iso η₀ Δ h hh node θ₀ _ _ hpos γ Cs ρ 𝒰 H hθ
    (fun T => (hball T).mono fun n hn u hu => hθ n u (hn hu) η₀ hη₀), c * (max 1 √d) ^ (-s), C, A, s, ?_, hCs⟩
  exact p3DensU_of_assAB hAB (fun n u e => (p3Loc θ₀ (Δ n) u, e)) (θ₀, η₀) hθ₀ 𝒰 H hθ

/-- **`lem:pc-symb`(a) at the nodes, from Assumptions A–B** (bounded case of (V2) on `𝒰ₙ × H`, symbol bounds with
the differentiation under the lattice sum discharged): `pcSymbOn_of_fold` with `p3PcFoldInput_ofFold`. -/
theorem p3PcSymbOn_ofFold_assAB (hAB : P3AssABEuclid Θ' fθ dθ d2θ γ c C A s) (hB : P3AssBDiff Θ' fθ dθ d2θ)
    {m : ℕ → ℕ} (K : ℕ → ℕ) (Φ : ∀ n, Matrix (Fin (K n)) (Fin (m n)) ℝ) (Φ_iso : ∀ n, (Φ n)ᵀ * Φ n = 1) (η₀ : N)
    (Δ : ℕ → Fin q → ℝ) (hΔ : ∀ n a, 0 ≤ Δ n a) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (node : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (θ₀ : Fin q → ℝ) (hθ₀ : (θ₀, η₀) ∈ Θ')
    (hpos : ∀ n j, foldSum (h n) (fθ (θ₀, η₀)) (WithLp.ofLp (node n j)) ≠ 0) (Cs : ℝ)
    (ρ : ∀ n, Fin (K n) → ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N)
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) (hη₀ : η₀ ∈ H)
    (hθ : ∀ n, ∀ u ∈ 𝒰 n, ∀ e ∈ H, (p3Loc θ₀ (Δ n) u, e) ∈ Θ')
    (hCs : A * (foldOneConst C s d / (c * (max 1 √d) ^ (-s))) ≤ Cs) :
    P3PcSymbOn (FinRep.ofFold K Φ Φ_iso η₀ Δ h node (fun n u e => fθ (p3Loc θ₀ (Δ n) u, e))
      (fun n u e a => dθ (p3Loc θ₀ (Δ n) u, e) a) (fun n u e a b => d2θ (p3Loc θ₀ (Δ n) u, e) a b)
      (fun _ => fθ (θ₀, η₀)) (fun n => by rw [p3Loc_zero]) hpos γ Cs ρ) Δ h γ node Cs 𝒰 H :=
  pcSymbOn_of_fold FinRep.symbFoldLink_ofFold
    (p3PcFoldInput_ofFold hAB hB K Φ Φ_iso η₀ Δ h hh node θ₀ hθ₀ hpos Cs ρ 𝒰 H hball hη₀ hθ hCs) hh hh1 hΔ

end MLEJets.Bridge

import MLEJets.Bridge.HilbTest_57b

/-!
# Symbols on `H = L²(ν) ⊕ ℂ^β`

`ν` any measure (`f₀dω` for general designs, `dω` on `C_h` for grids), `β` the index set of the noise part (`T_n`; empty, or
zero second components, without noise), `V ⊂ H` finite-dimensional.
* `Adm_57b V g`: `gw₁ ∈ L²(ν)` for `w = (w₁,w₂) ∈ V`; `symOp_57b V g c : V → H`, `w ↦ (gw₁, cw₂)`, the restriction to `V` of
  `G = g ⊕ cI`;
* `specMeas_57b V`: the spectral measure `dμ = ∑_i|φ_{i,1}|²dν`; `trC_eq_int_57b`: `tr(ΠgΠ) = ∫g dμ`;
  `hs_eq_int_57b`: `‖(g⊕0)Π‖²_HS = ∫g²dμ` in any orthonormal basis.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.TV57b

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {β : Type*} [Fintype β]

/-- `H = L²(ν;ℂ) ⊕ ℂ^β`. -/
abbrev HS_57b (ν : Measure Ω) (β : Type*) [Fintype β] : Type _ := WithLp 2 (Lp ℂ 2 ν × EuclideanSpace ℂ β)

/-- `gφ` as a function. -/
def mulF_57b (g : Ω → ℝ) (φ : Ω → ℂ) : Ω → ℂ := fun ω => (g ω : ℂ) * φ ω

/-- `gφ ∈ L²` for `φ ∈ L²` (zero if not square integrable). -/
def mulL_57b (g : Ω → ℝ) (φ : Lp ℂ 2 ν) : Lp ℂ 2 ν :=
  open Classical in if h : MemLp (mulF_57b g φ) 2 ν then h.toLp _ else 0

lemma mulL_coe_57b {g : Ω → ℝ} {φ : Lp ℂ 2 ν} (h : MemLp (mulF_57b g φ) 2 ν) :
    mulL_57b g φ =ᵐ[ν] mulF_57b g φ := by
  rw [mulL_57b, dite_eq_left h]; exact h.coeFn_toLp

/-- `gw₁ ∈ L²(ν)` for `w ∈ V`. -/
def Adm_57b (V : Submodule ℂ (HS_57b ν β)) (g : Ω → ℝ) : Prop := ∀ w ∈ V, MemLp (mulF_57b g w.fst) 2 ν

variable {V : Submodule ℂ (HS_57b ν β)}

/-- `G = g ⊕ cI` restricted to `V` (zero if `g` is not admissible). -/
def symOp_57b (V : Submodule ℂ (HS_57b ν β)) (g : Ω → ℝ) (c : ℝ) : V →ₗ[ℂ] HS_57b ν β :=
  open Classical in
  if h : Adm_57b V g then
    { toFun := fun w => WithLp.toLp 2 (mulL_57b g (w : HS_57b ν β).fst, (c : ℂ) • (w : HS_57b ν β).snd)
      map_add' := fun x y => by
        have e : mulL_57b g ((x + y : V) : HS_57b ν β).fst = mulL_57b g (x : HS_57b ν β).fst + mulL_57b g (y : HS_57b ν β).fst := by
          refine Lp.ext ?_
          filter_upwards [mulL_coe_57b (h _ (x + y).2), mulL_coe_57b (h _ x.2), mulL_coe_57b (h _ y.2),
            Lp.coeFn_add (mulL_57b g (x : HS_57b ν β).fst) (mulL_57b g (y : HS_57b ν β).fst),
            Lp.coeFn_add (x : HS_57b ν β).fst (y : HS_57b ν β).fst] with ω h1 h2 h3 h4 h5
          rw [h1, h4, Pi.add_apply, h2, h3]
          simp only [mulF_57b]
          have : ((x + y : V) : HS_57b ν β).fst = (x : HS_57b ν β).fst + (y : HS_57b ν β).fst := rfl
          rw [this, h5, Pi.add_apply]; ring
        rw [e]
        have : ((x + y : V) : HS_57b ν β).snd = (x : HS_57b ν β).snd + (y : HS_57b ν β).snd := rfl
        rw [this, smul_add]; rfl
      map_smul' := fun a x => by
        have e : mulL_57b g ((a • x : V) : HS_57b ν β).fst = a • mulL_57b g (x : HS_57b ν β).fst := by
          refine Lp.ext ?_
          filter_upwards [mulL_coe_57b (h _ (a • x).2), mulL_coe_57b (h _ x.2),
            Lp.coeFn_smul a (mulL_57b g (x : HS_57b ν β).fst), Lp.coeFn_smul a (x : HS_57b ν β).fst] with ω h1 h2 h4 h5
          rw [h1, h4, Pi.smul_apply, h2]
          simp only [mulF_57b]
          have : ((a • x : V) : HS_57b ν β).fst = a • (x : HS_57b ν β).fst := rfl
          rw [this, h5, Pi.smul_apply]; simp only [smul_eq_mul]; ring
        rw [e]
        have : ((a • x : V) : HS_57b ν β).snd = a • (x : HS_57b ν β).snd := rfl
        rw [this, smul_comm]; rfl }
  else 0

lemma symOp_apply_57b {g : Ω → ℝ} (h : Adm_57b V g) (c : ℝ) (w : V) :
    symOp_57b V g c w = WithLp.toLp 2 (mulL_57b g (w : HS_57b ν β).fst, (c : ℂ) • (w : HS_57b ν β).snd) := by
  rw [symOp_57b, dite_eq_left h]; rfl

lemma adm_const_57b (c : ℝ) : Adm_57b V fun _ => c := fun w _ => (Lp.memLp w.fst).const_mul (c : ℂ)

lemma Adm_57b.add {g h : Ω → ℝ} (hg : Adm_57b V g) (hh : Adm_57b V h) : Adm_57b V fun ω => g ω + h ω := fun w hw => by
  refine ((hg w hw).add (hh w hw)).ae_eq (Filter.Eventually.of_forall fun ω => ?_)
  simp only [mulF_57b, Pi.add_apply]; push_cast; ring

lemma Adm_57b.sub {g h : Ω → ℝ} (hg : Adm_57b V g) (hh : Adm_57b V h) : Adm_57b V fun ω => g ω - h ω := fun w hw => by
  refine ((hg w hw).sub (hh w hw)).ae_eq (Filter.Eventually.of_forall fun ω => ?_)
  simp only [mulF_57b, Pi.sub_apply]; push_cast; ring

/-- `⟨x, Gy⟩ = ∫g conj(x₁)y₁dν + c⟨x₂,y₂⟩`. -/
lemma inner_symOp_57b {g : Ω → ℝ} (h : Adm_57b V g) (c : ℝ) (x : HS_57b ν β) (y : V) :
    ⟪x, symOp_57b V g c y⟫_ℂ = (∫ ω, (g ω : ℂ) * (conj (x.fst ω) * (y : HS_57b ν β).fst ω) ∂ν) +
      (c : ℂ) * ⟪x.snd, (y : HS_57b ν β).snd⟫_ℂ := by
  rw [symOp_apply_57b h, WithLp.prod_inner_apply, inner_smul_right, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [mulL_coe_57b (h _ y.2)] with ω hω
  show ⟪x.fst ω, mulL_57b g (y : HS_57b ν β).fst ω⟫_ℂ = _
  rw [hω, RCLike.inner_apply, mulF_57b]; ring

lemma symm_symOp_57b {g : Ω → ℝ} (h : Adm_57b V g) (c : ℝ) : Symm_57b (symOp_57b V g c) := fun x y => by
  rw [← inner_conj_symm, inner_symOp_57b h, inner_symOp_57b h, map_add, map_mul, Complex.conj_ofReal, inner_conj_symm,
    ← integral_conj]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring

/-- `⟨Gw,w⟩ = ∫g|w₁|²dν + c|w₂|²`. -/
lemma quad_symOp_57b {g : Ω → ℝ} (h : Adm_57b V g) (c : ℝ) (w : V) :
    ⟪(w : HS_57b ν β), symOp_57b V g c w⟫_ℂ =
      (((∫ ω, g ω * ‖(w : HS_57b ν β).fst ω‖ ^ 2 ∂ν) + c * ‖(w : HS_57b ν β).snd‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_symOp_57b h, inner_self_eq_norm_sq_to_K]
  push_cast
  rw [← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring

lemma Adm_57b.int_sq {g : Ω → ℝ} (h : Adm_57b V g) {w : HS_57b ν β} (hw : w ∈ V) :
    Integrable (fun ω => g ω ^ 2 * ‖w.fst ω‖ ^ 2) ν := by
  refine (h w hw).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0) |>.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [mulF_57b, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

lemma Adm_57b.int_one {g : Ω → ℝ} (h : Adm_57b V g) {w : HS_57b ν β} (hw : w ∈ V) :
    Integrable (fun ω => g ω * ‖w.fst ω‖ ^ 2) ν := by
  have h1 := ((h w hw).integrable_mul (Lp.memLp w.fst).star).re
  refine h1.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [mulF_57b, Pi.mul_apply, Pi.star_apply, RCLike.star_def]
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
  exact Complex.ofReal_re _

/-- `‖(g ⊕ 0)w‖² = ∫g²|w₁|²dν`. -/
lemma norm_symOp_57b {g : Ω → ℝ} (h : Adm_57b V g) (w : V) :
    ‖symOp_57b V g 0 w‖ ^ 2 = ∫ ω, g ω ^ 2 * ‖(w : HS_57b ν β).fst ω‖ ^ 2 ∂ν := by
  have h1 : ((‖symOp_57b V g 0 w‖ ^ 2 : ℝ) : ℂ) = ⟪symOp_57b V g 0 w, symOp_57b V g 0 w⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : ((‖symOp_57b V g 0 w‖ ^ 2 : ℝ) : ℂ) = ((∫ ω, g ω ^ 2 * ‖(w : HS_57b ν β).fst ω‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    rw [h1, inner_symOp_57b h, Complex.ofReal_zero, zero_mul, add_zero, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    have e : (symOp_57b V g 0 w).fst = mulL_57b g (w : HS_57b ν β).fst := by rw [symOp_apply_57b h]; rfl
    rw [e]
    filter_upwards [mulL_coe_57b (h _ w.2)] with ω hω
    rw [hω, mulF_57b, map_mul, Complex.conj_ofReal, mul_assoc, mul_comm (conj _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]; push_cast; ring
  exact_mod_cast h2

lemma norm_sq_57b (w : HS_57b ν β) : ‖w‖ ^ 2 = (∫ ω, ‖w.fst ω‖ ^ 2 ∂ν) + ‖w.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  congr 1
  have h1 : ((‖w.fst‖ ^ 2 : ℝ) : ℂ) = ((∫ ω, ‖w.fst ω‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    have : ((‖w.fst‖ ^ 2 : ℝ) : ℂ) = ⟪w.fst, w.fst⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [this, L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [RCLike.inner_apply]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast h1

/-- The symbol `c + g` (constant part). -/
lemma symOp_add_57b {g h : Ω → ℝ} (hg : Adm_57b V g) (hh : Adm_57b V h) (c c' : ℝ) :
    symOp_57b V (fun ω => g ω + h ω) (c + c') = symOp_57b V g c + symOp_57b V h c' := by
  ext1 w
  rw [LinearMap.add_apply, symOp_apply_57b hg, symOp_apply_57b hh, symOp_apply_57b (hg.add hh)]
  have e : mulL_57b (fun ω => g ω + h ω) (w : HS_57b ν β).fst = mulL_57b g (w : HS_57b ν β).fst +
      mulL_57b h (w : HS_57b ν β).fst := by
    refine Lp.ext ?_
    filter_upwards [mulL_coe_57b (hg _ w.2), mulL_coe_57b (hh _ w.2), mulL_coe_57b ((hg.add hh) _ w.2),
      Lp.coeFn_add (mulL_57b g (w : HS_57b ν β).fst) (mulL_57b h (w : HS_57b ν β).fst)] with ω h1 h2 h3 h4
    rw [h3, h4, Pi.add_apply, h1, h2]; simp only [mulF_57b]; push_cast; ring
  rw [e, Complex.ofReal_add, add_smul]; rfl

lemma symOp_const_57b (c : ℝ) : symOp_57b V (fun _ => c) c = (c : ℂ) • V.subtype := by
  ext1 w
  rw [symOp_apply_57b (adm_const_57b c), LinearMap.smul_apply]
  have e : mulL_57b (fun _ => c) (w : HS_57b ν β).fst = (c : ℂ) • (w : HS_57b ν β).fst := by
    refine Lp.ext ?_
    filter_upwards [mulL_coe_57b (adm_const_57b (V := V) c _ w.2), Lp.coeFn_smul (c : ℂ) (w : HS_57b ν β).fst] with ω h1 h2
    rw [h1, h2]; rfl
  rw [e]; rfl

/-- Without noise the constant `c` in `g ⊕ cI` plays no role. -/
lemma symOp_snd_57b (hV : ∀ w ∈ V, (w : HS_57b ν β).snd = 0) {g : Ω → ℝ} (hg : Adm_57b V g) (c c' : ℝ) :
    symOp_57b V g c = symOp_57b V g c' := by
  ext1 w
  rw [symOp_apply_57b hg, symOp_apply_57b hg, hV _ w.2, smul_zero, smul_zero]

/-! ### The spectral measure -/

variable [FiniteDimensional ℂ V]

/-- `∑_i‖Sφ_i‖²` does not depend on the orthonormal basis. -/
lemma hs_basis_57b {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {W : Submodule ℂ H} {ι ι' : Type*} [Fintype ι]
    [Fintype ι'] (φ : OrthonormalBasis ι ℂ W) (ψ : OrthonormalBasis ι' ℂ W) (S : W →ₗ[ℂ] H) :
    ∑ i, ‖S (φ i)‖ ^ 2 = ∑ j, ‖S (ψ j)‖ ^ 2 := by
  classical
  have h1 : ∀ x : W, ((‖S x‖ ^ 2 : ℝ) : ℂ) = ⟪S x, S x⟫_ℂ := fun x => by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : ∀ i, S (φ i) = ∑ j, ⟪ψ j, φ i⟫_ℂ • S (ψ j) := fun i => by
    conv_lhs => rw [← ψ.sum_repr' (φ i), map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]
  have h3 : ((∑ i, ‖S (φ i)‖ ^ 2 : ℝ) : ℂ) = ((∑ j, ‖S (ψ j)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    simp only [h1]
    calc _ = ∑ i, ∑ j, ∑ k, ⟪ψ k, φ i⟫_ℂ * ⟪φ i, ψ j⟫_ℂ * ⟪S (ψ j), S (ψ k)⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [h2 i]
          simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_conj_symm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ j, ∑ k, ⟪ψ k, ψ j⟫_ℂ * ⟪S (ψ j), S (ψ k)⟫_ℂ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_mul, φ.sum_inner_mul_inner]
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j (fun k _ hk => by rw [ψ.inner_eq_zero hk, zero_mul]) (by simp)]
          rw [inner_self_eq_norm_sq_to_K, ψ.orthonormal.1 j]; simp
  exact_mod_cast h3

/-- The density `∑_i|φ_{i,1}|²` of the spectral measure with respect to `ν`. -/
def chrD_57b (V : Submodule ℂ (HS_57b ν β)) [FiniteDimensional ℂ V] (ω : Ω) : ℝ :=
  ∑ i, ‖((stdOrthonormalBasis ℂ V i : V) : HS_57b ν β).fst ω‖ ^ 2

/-- **The spectral measure** `dμ = ∑_i|φ_{i,1}|²dν`. -/
def specMeas_57b (V : Submodule ℂ (HS_57b ν β)) [FiniteDimensional ℂ V] : Measure Ω :=
  ν.withDensity fun ω => ENNReal.ofReal (chrD_57b V ω)

lemma chrD_nonneg_57b (ω : Ω) : 0 ≤ chrD_57b V ω := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma measurable_chrD_57b : Measurable (chrD_57b V) :=
  Finset.measurable_sum _ fun _ _ => ((Lp.stronglyMeasurable _).norm.measurable).pow_const 2

lemma int_specMeas_57b {h : Ω → ℝ}
    (hi : ∀ w ∈ V, Integrable (fun ω => h ω * ‖(w : HS_57b ν β).fst ω‖ ^ 2) ν) :
    Integrable h (specMeas_57b V) ∧
      ∫ ω, h ω ∂(specMeas_57b V) = ∑ i, ∫ ω, h ω * ‖((stdOrthonormalBasis ℂ V i : V) : HS_57b ν β).fst ω‖ ^ 2 ∂ν := by
  have hm := (measurable_chrD_57b (V := V)).ennreal_ofReal
  have hfin : ∀ᵐ ω ∂ν, ENNReal.ofReal (chrD_57b V ω) < ∞ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have e : ∀ ω, (ENNReal.ofReal (chrD_57b V ω)).toReal • h ω =
      ∑ i, h ω * ‖((stdOrthonormalBasis ℂ V i : V) : HS_57b ν β).fst ω‖ ^ 2 := fun ω => by
    rw [ENNReal.toReal_ofReal (chrD_nonneg_57b ω), smul_eq_mul, mul_comm, chrD_57b, Finset.mul_sum]
  constructor
  · unfold specMeas_57b
    rw [integrable_withDensity_iff_integrable_smul' hm hfin]
    simp only [e]
    exact integrable_finsetSum _ fun i _ => hi _ (stdOrthonormalBasis ℂ V i).2
  · unfold specMeas_57b
    rw [integral_withDensity_eq_integral_toReal_smul hm hfin]
    simp only [e]
    rw [integral_finsetSum _ fun i _ => hi _ (stdOrthonormalBasis ℂ V i).2]

/-- **`tr(ΠgΠ) = ∫g dμ`** (`g ⊕ 0`). -/
theorem trC_eq_int_57b {g : Ω → ℝ} (h : Adm_57b V g) : trC_57b (symOp_57b V g 0) = ∫ ω, g ω ∂(specMeas_57b V) := by
  rw [(int_specMeas_57b fun w hw => h.int_one hw).2, trC_eq_57b (stdOrthonormalBasis ℂ V)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [quad_symOp_57b h, Complex.ofReal_re, zero_mul, add_zero]

/-- **`‖(g⊕0)Π‖²_HS = ∫g²dμ`** in every orthonormal basis. -/
theorem hs_eq_int_57b {ι : Type*} [Fintype ι] (φ : OrthonormalBasis ι ℂ V) {g : Ω → ℝ} (h : Adm_57b V g) :
    ∑ i, ‖symOp_57b V g 0 (φ i)‖ ^ 2 = ∫ ω, g ω ^ 2 ∂(specMeas_57b V) := by
  rw [hs_basis_57b φ (stdOrthonormalBasis ℂ V), (int_specMeas_57b fun w hw => h.int_sq hw).2]
  exact Finset.sum_congr rfl fun i _ => norm_symOp_57b h _

/-- `tr(Π(1⊕0)Π) = μ(Ω)`, finite. -/
theorem mass_57b : (specMeas_57b V) Set.univ < ∞ ∧ trC_57b (symOp_57b V (fun _ => 1) 0) = (specMeas_57b V).real Set.univ := by
  have h := int_specMeas_57b (V := V) (h := fun _ => (1 : ℝ)) fun w hw => (adm_const_57b (V := V) 1).int_one hw
  have h1 : IsFiniteMeasure (specMeas_57b V) := by
    have := h.1; rwa [integrable_const_iff_isFiniteMeasure one_ne_zero] at this
  refine ⟨measure_lt_top _ _, ?_⟩
  rw [trC_eq_int_57b (adm_const_57b 1)]; simp

/-- **`tr((Π(g⊕0)Π)²) ≤ ∫g²dμ`** (`lem:gdhs`(a)). -/
theorem trSq_le_int_57b {g : Ω → ℝ} (h : Adm_57b V g) :
    trSq_57b (symOp_57b V g 0) ≤ ∫ ω, g ω ^ 2 ∂(specMeas_57b V) := by
  rw [← hs_eq_int_57b (stdOrthonormalBasis ℂ V) h]
  exact trSq_le_hs_57b _ (symm_symOp_57b h 0)

end MLEJets.TV57b

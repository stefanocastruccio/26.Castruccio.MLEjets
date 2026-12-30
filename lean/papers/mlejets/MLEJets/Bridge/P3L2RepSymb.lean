import MLEJets.Bridge.P3L2RepLocal
import MLEJets.Bridge.Part3SymbDiff
import MLEJets.Bridge.RepMatConcl

/-!
# The pointwise symbol hypothesis (V2) for the concrete `L²(C_h)` representation (FinRep fix, step 3c)

For the model of Assumptions A–B (`P3FoldModelAB`) with the `C²` clause of Assumption B (`AssBC2`, i.e.
`P3AssBDiff` read in the coordinates `ℝ^q × ℝ^r`):

* `DrC`, `D2rC`: the concrete `u`-derivatives of `r_u = F_u/F_0 - 1`,
  `∂_{u_a}r_u(ω) = Δ_aa (∂_af_{ϑ₀+Δu,η})_h(ω)/(f_{ϑ₀,η₀})_h(ω)`,
  `∂_{u_b}∂_{u_a}r_u(ω) = Δ_aaΔ_bb (∂_a∂_bf_{ϑ₀+Δu,η})_h(ω)/(f_{ϑ₀,η₀})_h(ω)`;
* `l2PcLocalSymb_of_assB`: **`L2PcLocalSymb`** (pointwise in `ω`, on `𝒰ₙ = {u : (ϑ₀+Δₙu,η₀) ∈ Θ'}`) with
  `C_b = A·C₁/c'`: the proof of `pcSymbOn_of_fold`/`p3PcSymbDiff_ofFold` with the node replaced by `ω`;
* `l2RepEnvC_localM`: **`LocalM`** for `l2RepEnv DrC D2rC Δ γ C_s` from the paper's assumptions (no `FinRep`, no
  `P3FoldSample`, no named symbol input).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.TaperGrid GaussianLean.Skeleton GaussianLean.Poisson GaussianLean.Christoffel

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable (M : P3FoldModelAB q r d)

/-- `Θ'` in the coordinates `ℝ^q × ℝ^r`. -/
def Θc : Set ((Fin q → ℝ) × P3Vec r) := {p | (WithLp.toLp 2 p.1, p.2) ∈ M.Θ'}

/-- `f_θ` in the coordinates `ℝ^q × ℝ^r`. -/
def fc (p : (Fin q → ℝ) × P3Vec r) : (Fin d → ℝ) → ℝ := M.fθ (WithLp.toLp 2 p.1, p.2)

/-- `∂_af_θ` in the coordinates `ℝ^q × ℝ^r`. -/
def dc (p : (Fin q → ℝ) × P3Vec r) : Fin q → (Fin d → ℝ) → ℝ := M.dθ (WithLp.toLp 2 p.1, p.2)

/-- `∂_a∂_bf_θ` in the coordinates `ℝ^q × ℝ^r`. -/
def d2c (p : (Fin q → ℝ) × P3Vec r) : Fin q → Fin q → (Fin d → ℝ) → ℝ := M.d2θ (WithLp.toLp 2 p.1, p.2)

/-- **The `C²` clause of Assumption B** ("`θ ↦ f_θ(ω)` is `C²`" on `Θ'`, `dθ`, `d2θ` the partial derivatives). -/
abbrev AssBC2 : Prop := P3AssBDiff M.Θc M.fc M.dc M.d2c

lemma hABc : P3AssABEuclid M.Θc M.fc M.dc M.d2c M.γ M.c M.C M.A M.s where
  c_pos := M.hAB.c_pos
  A_nonneg := M.hAB.A_nonneg
  s_gt := M.hAB.s_gt
  γ_nonneg := M.hAB.γ_nonneg
  lo p hp := M.hAB.lo _ hp
  hi p hp := M.hAB.hi _ hp
  d1 p hp := M.hAB.d1 _ hp
  d2 p hp := M.hAB.d2 _ hp

/-- `ϑ₀` in coordinates. -/
noncomputable def θc : Fin q → ℝ := WithLp.ofLp M.ϑ0

lemma toLp_p3Loc (n : ℕ) (u : Fin q → ℝ) :
    WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u) = M.ϑ0 + WithLp.toLp 2 (fun b => M.Δ n b * u b) := by
  ext b; simp [p3Loc, θc]

lemma pt_toLp (n : ℕ) (u : Fin q → ℝ) (η : P3Vec r) :
    M.pt n (WithLp.toLp 2 u) η = (WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u), η) := by
  rw [toLp_p3Loc]; rfl

/-- `𝒰ₙ = {u : (ϑ₀ + Δₙu, η₀) ∈ Θ'}`. -/
def Uc (n : ℕ) : Set (Fin q → ℝ) := {u | (p3Loc M.θc (M.Δ n) u, M.η0) ∈ M.Θc}

lemma ηs_η0 : M.ηs M.η0 = M.η0 := by unfold P3FoldModelAB.ηs; rw [ite_eq_left M.mem0]

lemma ptS_eq {n : ℕ} {u : Fin q → ℝ} (hu : u ∈ M.Uc n) :
    M.ptS n (WithLp.toLp 2 u) M.η0 = (WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u), M.η0) := by
  unfold ptS; rw [M.ηs_η0, M.pt_toLp]; exact ite_eq_left hu

lemma isOpen_Uc (hB : M.AssBC2) (n : ℕ) : IsOpen (M.Uc n) :=
  (hB.open_slice M.η0).preimage (continuous_p3Loc _ _)

/-- the base level `(f_{ϑ₀,η₀})_h` -/
noncomputable def Zc (n : ℕ) (ω : Fin d → ℝ) : ℝ := foldSum (M.h n) (M.fθ (M.ϑ0, M.η0)) ω

/-- **`∂_u r_u(ω,ε)`** for the `L²(C_h)` representation. -/
noncomputable def DrC (n : ℕ) (u : Fin q → ℝ) (η : P3Vec r) (x : E × Fin 2) : (Fin q → ℝ) →L[ℝ] ℝ :=
  ∑ a, (M.Δ n a * foldSum (M.h n) (M.dθ (M.ptS n (WithLp.toLp 2 u) η) a) (WithLp.ofLp x.1) /
    M.Zc n (WithLp.ofLp x.1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a

/-- **`∂_u∂_{u_a}r_u(ω,ε)`** for the `L²(C_h)` representation. -/
noncomputable def D2rC (n : ℕ) (a : Fin q) (u : Fin q → ℝ) (η : P3Vec r) (x : E × Fin 2) :
    (Fin q → ℝ) →L[ℝ] ℝ :=
  ∑ b, (M.Δ n a * M.Δ n b * foldSum (M.h n) (M.d2θ (M.ptS n (WithLp.toLp 2 u) η) a b) (WithLp.ofLp x.1) /
    M.Zc n (WithLp.ofLp x.1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) b

/-- The constant `C_b = A·C₁/c'` of `lem:pc-symb`(a) (made nonnegative). -/
noncomputable def CbAB : ℝ := max (M.A * (foldOneConst M.C M.s d / (M.c * (max 1 √d) ^ (-M.s)))) 0

lemma CbAB_nonneg : 0 ≤ M.CbAB := le_max_right _ _

variable {M}

/-- the symbols of the concrete representation, read off -/
lemma l2RepEnv_r (Δ : ℕ → Fin q → ℝ) (γ : Fin q → ℝ) (Cs : ℝ) (n : ℕ) (v : Fin q → ℝ) (x : E × Fin 2) :
    (M.l2RepEnv M.DrC M.D2rC Δ γ Cs).r n v M.η0 x =
      foldSum (M.h n) (M.fθ (M.ptS n (WithLp.toLp 2 v) M.η0)) (WithLp.ofLp x.1) / M.Zc n (WithLp.ofLp x.1) - 1 := by
  show M.toFoldCov.F n _ _ x.1 / M.toFoldCov.F n 0 M.toFoldCov.η0 x.1 - 1 = _
  rw [M.F_zero_eq]; rfl

lemma DrC_single (n : ℕ) (u : Fin q → ℝ) (η : P3Vec r) (x : E × Fin 2) (a : Fin q) :
    M.DrC n u η x (Pi.single a 1) = M.Δ n a * foldSum (M.h n) (M.dθ (M.ptS n (WithLp.toLp 2 u) η) a)
      (WithLp.ofLp x.1) / M.Zc n (WithLp.ofLp x.1) := FinRep.sum_smul_proj_single _ a

lemma D2rC_single (n : ℕ) (a : Fin q) (u : Fin q → ℝ) (η : P3Vec r) (x : E × Fin 2) (b : Fin q) :
    M.D2rC n a u η x (Pi.single b 1) = M.Δ n a * M.Δ n b *
      foldSum (M.h n) (M.d2θ (M.ptS n (WithLp.toLp 2 u) η) a b) (WithLp.ofLp x.1) / M.Zc n (WithLp.ofLp x.1) :=
  FinRep.sum_smul_proj_single _ b

/-- `Δₙ → 0` from (e3b) of the grid envelope system (`m_γ(0) = 1`). -/
lemma Δ_small {Δ : ℕ → Fin q → ℝ} {γ : Fin q → ℝ} {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) (fun n => M.h n) (fun n => mEnv (M.h n) (γ a)) (fun n => Δ n a) Aex)
    (a : Fin q) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, Δ n a ≤ ε := by
  filter_upwards [(hES a).e3b ε hε] with n hn
  have h0 : mEnv (M.h n) (γ a) (0 : Fin d → ℝ) = 1 := by
    have hm : (0 : Fin d → ℝ) ∈ dualLattice (M.h n) := ⟨0, by funext i; simp [intVec]⟩
    unfold mEnv; rw [Metric.infDist_zero_of_mem hm]; simp
  simpa [h0] using hn 0

/-- balls eventually inside `𝒰ₙ` (`Θ'` open, `Δₙ → 0`). -/
lemma ball_sub_Uc (hΔ : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, M.Δ n a ≤ ε) (T : ℝ) :
    ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ M.Uc n := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 M.isOpen _ M.mem0
  set δ := ε / ((√q + 1) * (|T| + 1)) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hall : ∀ᶠ n in atTop, ∀ a, M.Δ n a ≤ δ := by rw [eventually_all]; exact fun a => hΔ a δ hδ0
  filter_upwards [hall] with n hn u hu
  show (WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u), M.η0) ∈ M.Θ'
  refine hball ?_
  rw [Metric.mem_ball, M.toLp_p3Loc, dist_prod_same_right, dist_eq_norm, add_sub_cancel_left]
  have hu' : ‖u‖ ≤ |T| := (mem_closedBall_zero_iff.1 hu).trans (le_abs_self T)
  have hw : ‖(fun b => M.Δ n b * u b)‖ ≤ δ * |T| := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (M.Δ_pos n b)]
    exact mul_le_mul (hn b) ((norm_le_pi_norm u b).trans hu') (abs_nonneg _) hδ0.le
  calc ‖(WithLp.toLp 2 (fun b => M.Δ n b * u b) : P3Vec q)‖ ≤ √q * ‖(fun b => M.Δ n b * u b)‖ :=
        norm_toLp_le_sqrt _
    _ ≤ (√q + 1) * (δ * (|T| + 1)) :=
        mul_le_mul (by linarith) (hw.trans (by nlinarith)) (norm_nonneg _) (by positivity)
    _ = ε / 2 := by rw [hδ]; field_simp
    _ < ε := by linarith

variable (M)

/-- **`L2PcLocalSymb` from Assumptions A–B** (with the `C²` clause): (V2) pointwise in `ω` on `𝒰ₙ`, with the
concrete derivative symbols `DrC`, `D2rC` and `C_b = A·C₁/c'`. -/
theorem l2PcLocalSymb_of_assB (hB : M.AssBC2) (hΔ : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, M.Δ n a ≤ ε)
    (Cs : ℝ) :
    M.L2PcLocalSymb (M.l2RepEnv M.DrC M.D2rC M.Δ M.γ Cs) M.Δ M.γ M.CbAB M.Uc := by
  set R := M.l2RepEnv M.DrC M.D2rC M.Δ M.γ Cs
  have hD := p3DensU_of_assAB M.hAB (fun n u e => M.ptS n (WithLp.toLp 2 u) e) (M.ϑ0, M.η0) M.mem0
    (fun _ => Set.univ) Set.univ (fun n u _ e _ => M.ptS_mem n _ e)
  refine ⟨ball_sub_Uc hΔ, fun n a u => ?_, Eventually.of_forall fun n u hu x => ?_⟩
  · have e : R.dr n a u R.η₀ = fun x : E × Fin 2 => M.Δ n a * foldSum (M.h n)
        (M.dθ (M.ptS n (WithLp.toLp 2 u) M.η0) a) (WithLp.ofLp x.1) / M.Zc n (WithLp.ofLp x.1) := by
      funext x; exact DrC_single n u M.η0 x a
    rw [e]
    have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 := (WithLp.measurable_ofLp _ _).comp measurable_fst
    exact (((measurable_foldSum (M.dθ_meas _ (M.ptS_mem n _ _) a) _).comp hof).const_mul _ |>.div
      ((measurable_foldSum (M.fθ_meas _ M.mem0) _).comp hof)).aestronglyMeasurable
  set ω := WithLp.ofLp x.1
  set Z := M.Zc n ω
  have hp := M.ptS_eq hu
  have hnhds : M.Uc n ∈ 𝓝 u := (M.isOpen_Uc hB n).mem_nhds hu
  have hK := fold_ratio_bounds hD.c_pos (hD.lo n u trivial M.η0 trivial) (hD.hi n u trivial M.η0 trivial)
    (hD.base_lo n) (hD.base_hi n) hD.s_gt (M.hh n) (M.hh1 n) ω
  refine ⟨?_, fun a => ?_, fun a => ?_, fun a b => ?_⟩
  · have core := ((hasFDerivAt_foldSum_loc_f M.hABc hB (M.hh n) M.η0 M.θc (M.Δ n) u hu ω).mul_const Z⁻¹).sub_const 1
    refine (core.congr_of_eventuallyEq (Filter.mem_of_superset hnhds fun v hv => ?_)).congr_fderiv
      (clm_ext_single fun a => ?_)
    · show R.r n v M.η0 x = _
      rw [l2RepEnv_r, M.ptS_eq hv, div_eq_mul_inv]; rfl
    · change Z⁻¹ * (∑ b, _ : (Fin q → ℝ) →L[ℝ] ℝ) (Pi.single a 1) = M.DrC n u M.η0 x (Pi.single a 1)
      rw [FinRep.sum_smul_proj_single, DrC_single, hp]; simp only [dc, smul_eq_mul]; ring
  · have core := ((hasFDerivAt_foldSum_loc_d M.hABc hB (M.hh n) M.η0 a M.θc (M.Δ n) u hu ω).mul_const
      Z⁻¹).const_mul (M.Δ n a)
    refine (core.congr_of_eventuallyEq (Filter.mem_of_superset hnhds fun v hv => ?_)).congr_fderiv
      (clm_ext_single fun b => ?_)
    · show M.DrC n v M.η0 x (Pi.single a 1) = _
      rw [DrC_single, M.ptS_eq hv]; simp only [dc]; ring
    · change M.Δ n a * (Z⁻¹ * (∑ c, _ : (Fin q → ℝ) →L[ℝ] ℝ) (Pi.single b 1)) = M.D2rC n a u M.η0 x (Pi.single b 1)
      rw [FinRep.sum_smul_proj_single, D2rC_single, hp]; simp only [d2c, smul_eq_mul]; ring
  · show |M.DrC n u M.η0 x (Pi.single a 1)| ≤ _
    have hv := fold_value_div_le hD.c_pos (hD.lo n u trivial M.η0 trivial) (hD.hi n u trivial M.η0 trivial)
      (hD.base_lo n) (hD.base_hi n) hD.s_gt (hD.γ_nonneg a) (M.hh n) (M.hh1 n) hD.A_nonneg
      (hD.d1 n u trivial M.η0 trivial a) ω
    rw [DrC_single, mul_div_assoc, abs_mul, abs_of_pos (M.Δ_pos n a)]
    have hm := mEnv_nonneg (M.h n) (M.γ a) ω
    show M.Δ n a * |_| ≤ M.CbAB * (M.Δ n a * mEnv (M.h n) (M.γ a) ω)
    calc M.Δ n a * |_| ≤ M.Δ n a * (M.A * (foldOneConst M.C M.s d / (M.c * (max 1 √d) ^ (-M.s))) *
          mEnv (M.h n) (M.γ a) ω) := mul_le_mul_of_nonneg_left hv (M.Δ_pos n a).le
      _ ≤ M.Δ n a * (M.CbAB * mEnv (M.h n) (M.γ a) ω) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hm) (M.Δ_pos n a).le
      _ = _ := by ring
  · show |M.D2rC n a u M.η0 x (Pi.single b 1)| ≤ _
    have hv := fold_value_div_le hD.c_pos (hD.lo n u trivial M.η0 trivial) (hD.hi n u trivial M.η0 trivial)
      (hD.base_lo n) (hD.base_hi n) hD.s_gt (add_nonneg (hD.γ_nonneg a) (hD.γ_nonneg b)) (M.hh n) (M.hh1 n)
      hD.A_nonneg (hD.d2 n u trivial M.η0 trivial a b) ω
    rw [mEnv_add] at hv
    rw [D2rC_single, mul_div_assoc, abs_mul, abs_mul, abs_of_pos (M.Δ_pos n a), abs_of_pos (M.Δ_pos n b)]
    have hm := mul_nonneg (mEnv_nonneg (M.h n) (M.γ a) ω) (mEnv_nonneg (M.h n) (M.γ b) ω)
    have hΔab := mul_nonneg (M.Δ_pos n a).le (M.Δ_pos n b).le
    show M.Δ n a * M.Δ n b * |_| ≤ M.CbAB * ((M.Δ n a * mEnv (M.h n) (M.γ a) ω) *
      (M.Δ n b * mEnv (M.h n) (M.γ b) ω))
    calc M.Δ n a * M.Δ n b * |_| ≤ M.Δ n a * M.Δ n b *
          (M.A * (foldOneConst M.C M.s d / (M.c * (max 1 √d) ^ (-M.s))) *
            (mEnv (M.h n) (M.γ a) ω * mEnv (M.h n) (M.γ b) ω)) := mul_le_mul_of_nonneg_left hv hΔab
      _ ≤ M.Δ n a * M.Δ n b * (M.CbAB * (mEnv (M.h n) (M.γ a) ω * mEnv (M.h n) (M.γ b) ω)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hm) hΔab
      _ = _ := by ring

/-- **`L2Rep.Reg` for the concrete representation** (measurable `r_{u,η₀}`, `∂ₐr_{0,η₀}`; `Mₐ = C_sΔ_aa m_{γ_a}`
bounded by `|C_s|Δ_aa`, hence `Mₐ²Π`, `Mₐ⁴Π` integrable). -/
theorem l2RepEnvC_reg (Cs : ℝ) : (M.l2RepEnv M.DrC M.D2rC M.Δ M.γ Cs).Reg := by
  set R := M.l2RepEnv M.DrC M.D2rC M.Δ M.γ Cs
  have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 := (WithLp.measurable_ofLp _ _).comp measurable_fst
  have hZ : ∀ n, Measurable fun x : E × Fin 2 => M.Zc n (WithLp.ofLp x.1) := fun n =>
    (measurable_foldSum (M.fθ_meas _ M.mem0) _).comp hof
  refine ⟨fun n u => ?_, fun n a => ?_, Eventually.of_forall fun n a => ?_⟩
  · have e : R.r n u R.η₀ = fun x : E × Fin 2 =>
        foldSum (M.h n) (M.fθ (M.ptS n (WithLp.toLp 2 u) M.η0)) (WithLp.ofLp x.1) / M.Zc n (WithLp.ofLp x.1) - 1 := by
      funext x; exact l2RepEnv_r _ _ _ n u x
    rw [e]
    exact ((((measurable_foldSum (M.fθ_meas _ (M.ptS_mem n _ _)) _).comp hof).div (hZ n)).sub_const
      1).aestronglyMeasurable
  · have e : R.dr n a 0 R.η₀ = fun x : E × Fin 2 => M.Δ n a * foldSum (M.h n)
        (M.dθ (M.ptS n (WithLp.toLp 2 0) M.η0) a) (WithLp.ofLp x.1) / M.Zc n (WithLp.ofLp x.1) := by
      funext x; exact DrC_single n 0 M.η0 x a
    rw [e]
    exact ((((measurable_foldSum (M.dθ_meas _ (M.ptS_mem n _ _) a) _).comp hof).const_mul _).div
      (hZ n)).aestronglyMeasurable
  have hMb : ∀ x, |R.M n a x| ≤ |Cs| * M.Δ n a := fun x => by
    show |Cs * (M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp x.1))| ≤ _
    have h1 := mEnv_le_one (h := M.h n) (M.hAB.γ_nonneg a) (WithLp.ofLp x.1)
    have h0 := mEnv_nonneg (M.h n) (M.γ a) (WithLp.ofLp x.1)
    rw [abs_mul, abs_mul, abs_of_pos (M.Δ_pos n a), abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (M.Δ_pos n a).le h1) (abs_nonneg _)
  have hMm : Measurable (R.M n a) :=
    measurable_const.mul (measurable_const.mul (M.measurable_l2Env M.γ n a))
  have hpow : ∀ k : ℕ, Integrable (fun x => R.M n a x ^ k * chrW (R.φ n) x) (R.ν n) := fun k =>
    integrable_bdd_mul_chrW (R.ortho n) (B := (|Cs| * M.Δ n a) ^ k)
      ⟨(hMm.pow_const k).aestronglyMeasurable, ae_of_all _ fun x => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMb x) k⟩
  exact ⟨⟨|Cs| * M.Δ n a, fun x => (le_abs_self _).trans (hMb x)⟩, hpow 2, hpow 4⟩

/-- **`L2Rep.RegC η` for the concrete representation** (any `η`): measurable `ρ = |ω|_∞`, `r_{0,η}`, `∂ₐr_{0,η}`. -/
theorem l2RepEnvC_regC (Cs : ℝ) (η : P3Vec r) : (M.l2RepEnv M.DrC M.D2rC M.Δ M.γ Cs).RegC η := by
  set R := M.l2RepEnv M.DrC M.D2rC M.Δ M.γ Cs
  have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 := (WithLp.measurable_ofLp _ _).comp measurable_fst
  refine ⟨fun n => hof.norm, fun n => ?_, fun n a => ?_⟩
  · show AEStronglyMeasurable (fun p : E × Fin 2 =>
      M.toFoldCov.F n (WithLp.toLp 2 0) η p.1 / M.toFoldCov.F n 0 M.toFoldCov.η0 p.1 - 1) _
    exact ((((P3FoldModelAB.foldE_meas (M.fθ_meas _ (M.ptS_mem n _ η)) (M.h n)).comp measurable_fst).div
      ((M.F_zero_meas n).comp measurable_fst)).sub_const 1).aestronglyMeasurable
  · have e : R.dr n a 0 η = fun x : E × Fin 2 => M.Δ n a * foldSum (M.h n)
        (M.dθ (M.ptS n (WithLp.toLp 2 0) η) a) (WithLp.ofLp x.1) / M.Zc n (WithLp.ofLp x.1) := by
      funext x; exact DrC_single n 0 η x a
    rw [e]
    exact ((((measurable_foldSum (M.dθ_meas _ (M.ptS_mem n _ _) a) _).comp hof).const_mul _).div
      ((measurable_foldSum (M.fθ_meas _ M.mem0) _).comp hof)).aestronglyMeasurable

/-- `νₙ{|ω|_∞ ≤ A} ≤ 2(2A)^d`. -/
lemma l2RepEnvC_vol (Cs : ℝ) (n : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    (M.l2RepEnv M.DrC M.D2rC M.Δ M.γ Cs).ν n {x | (M.l2RepEnv M.DrC M.D2rC M.Δ M.γ Cs).ρ n x ≤ A} ≤
      ENNReal.ofReal (2 * 2 ^ d * A ^ d) := by
  have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 := (WithLp.measurable_ofLp _ _).comp measurable_fst
  have hS : MeasurableSet {x : E × Fin 2 | ‖WithLp.ofLp x.1‖ ≤ A} := measurableSet_le hof.norm measurable_const
  show csMeas (volume.restrict (Ch (M.h n) : Set E)) {x : E × Fin 2 | ‖WithLp.ofLp x.1‖ ≤ A} ≤ _
  have hpre : ∀ i : Fin 2, (fun ω : E => (ω, i)) ⁻¹' {x : E × Fin 2 | ‖WithLp.ofLp x.1‖ ≤ A} =
      WithLp.ofLp ⁻¹' Metric.closedBall (0 : Fin d → ℝ) A := fun i => by
    ext ω; simp [mem_closedBall_zero_iff]
  have hone : ∀ i : Fin 2, (volume.restrict (Ch (M.h n) : Set E)).map (fun ω : E => (ω, i))
      {x : E × Fin 2 | ‖WithLp.ofLp x.1‖ ≤ A} ≤ ENNReal.ofReal ((2 * A) ^ d) := fun i => by
    rw [Measure.map_apply (emb i).measurable hS, hpre]
    refine (Measure.restrict_le_self _).trans ?_
    rw [(PiLp.volume_preserving_ofLp (ι := Fin d)).measure_preimage measurableSet_closedBall.nullMeasurableSet,
      Real.volume_pi_closedBall _ hA, Fintype.card_fin]
  unfold csMeas
  rw [FunLike.coe_add, Pi.add_apply]
  calc _ ≤ ENNReal.ofReal ((2 * A) ^ d) + ENNReal.ofReal ((2 * A) ^ d) := add_le_add (hone 0) (hone 1)
    _ = ENNReal.ofReal (2 * 2 ^ d * A ^ d) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), mul_pow]; ring_nf

/-- **(F5) for the concrete representation** (`hF5_of_chrW`: `Π ≤ C₀`, `νₙ{|ω|_∞ ≤ A} ≤ 2(2A)^d`). -/
theorem l2RepEnvC_hF5 {Dd : Set E} (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η) (Cs : ℝ) :
    ∃ C₀, (M.l2RepEnv M.DrC M.D2rC M.Δ M.γ Cs).HF5 C₀ d := by
  set R := M.l2RepEnv M.DrC M.D2rC M.Δ M.γ Cs
  obtain ⟨C₀, hC₀, hchr⟩ := M.l2RepStd_chrW_bounded hDd hDd0 hgrid hAω hfω hfω'
  have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 := (WithLp.measurable_ofLp _ _).comp measurable_fst
  exact ⟨_, R.hF5_of_chrW hC₀ d (fun n => hof.norm) (Eventually.of_forall fun n x => hchr _ _ _ _ n x)
    (Eventually.of_forall fun n A hA => M.l2RepEnvC_vol Cs n (zero_le_one.trans hA))⟩

/-- **`LocalM` for the concrete `L²(C_h)` representation from the paper's assumptions**: (V1)–(V3) with the
derivative symbols `DrC`, `D2rC` (no named symbol input, no `FinRep`, no `P3FoldSample`). -/
theorem l2RepEnvC_localM (hB : M.AssBC2) {Dd : Set E} (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    {Cs Aex : ℝ} (hCs : max M.CbAB 1 ≤ Cs)
    (hES : ∀ a, GridEnvSys (d := d) (fun n => M.h n) (fun n => mEnv (M.h n) (M.γ a)) (fun n => M.Δ n a) Aex) :
    (M.l2RepEnv M.DrC M.D2rC M.Δ M.γ Cs).LocalM :=
  M.l2RepEnv_localM hDd hDd0 hgrid hAω hfω hfω' M.CbAB_nonneg hCs M.hAB.γ_nonneg (fun n a => (M.Δ_pos n a).le)
    hES (M.l2PcLocalSymb_of_assB hB (Δ_small hES) Cs)

end P3FoldModelAB

end MLEJets.Bridge

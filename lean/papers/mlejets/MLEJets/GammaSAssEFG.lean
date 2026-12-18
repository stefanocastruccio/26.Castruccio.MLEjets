import MLEJets.GammaSD4Log

/-!
# `thm:gammaS`(b): Assumptions E–G for the Matérn jet `(τ, a, β)`

Paper: `supp/part3.tex`, Section `sec:unknown` (paragraph *Model*, Assumptions `ass:E`, `ass:F`, `ass:G`, the
Matérn check after `ass:F`, Theorem `thm:gammaS`(b), first sentence "Assumptions E–G hold for `ϑ = (τ, a, β)`").

* `AssE`, `AssF`, `AssG`: the assumptions for a jet model given by its log-density `L ϑ ω = log f_ϑ(ω)`,
  `ϑ = (τ, θ, β) ∈ ℝ × ℝ^p × ℝ` (`Jet p`); partial derivatives are directional derivatives along the coordinate
  directions (`pd`, `pd2`, `pdw`), `|·|` is Euclidean (`eNorm`), `w_γ = (1+|ω|)^{-γ}` (`wEnv`), and the envelopes of
  `ass:G` are taken on `C_h`, where `m_γ = w_γ` and `Λ̄_h = Λ_h` (`lamEnv`).
* `matL` (`log f = τ - β log(a + |ω|²)`), `matX0`, `matU` (convex open neighbourhood `ℝ × (a₀/2, 2a₀) × (β₀-1, β₀+1)`);
  `matern_assE`, `matern_assF` (`γ_a = 2 ≤ d/2`), `matern_growth` (growth part of G: `growth_a` from the lower
  bound `abs_gSymb_one_ge` (`|s_a| ≥ cm_2` on `C_h`), `growth_b` from `J_{h,ββ} ≍ h^{-d}` via dominated convergence
  to `∫Λ₀² > 0`);
* `gammaS_b_d5_full`, `gammaS_b_d4_full`: **`thm:gammaS`(b) complete**, Assumptions E–G included.
-/

namespace MLEJets.Partials19b

open Real Filter Topology MeasureTheory Matrix Metric Set
open GaussianLean

variable {d p : ℕ}

/-- `|ω|²` (Euclidean). -/
noncomputable def nsq (ω : Fin d → ℝ) : ℝ := ∑ i, ω i ^ 2

/-- `|ω|` (Euclidean). -/
noncomputable def eNorm (ω : Fin d → ℝ) : ℝ := √(nsq ω)

/-- The envelope `w_γ(ω) = (1+|ω|)^{-γ}`. -/
noncomputable def wEnv (γ : ℝ) (ω : Fin d → ℝ) : ℝ := (1 + eNorm ω) ^ (-γ)

/-- Jet parameters `ϑ = (τ, θ, β) ∈ ℝ × ℝ^p × ℝ`. -/
abbrev Jet (p : ℕ) := ℝ × (Fin p → ℝ) × ℝ

/-- Coordinate directions. -/
def eTau : Jet p := (1, 0, 0)
def eTh (j : Fin p) : Jet p := (0, Pi.single j 1, 0)
def eBe : Jet p := (0, 0, 1)

/-- Partial derivative of `ϑ ↦ L ϑ ω` at `x` along `v`. -/
noncomputable def pd (L : Jet p → (Fin d → ℝ) → ℝ) (x v : Jet p) (ω : Fin d → ℝ) : ℝ :=
  deriv (fun t : ℝ => L (x + t • v) ω) 0

/-- Second partial derivative `∂_u∂_v`. -/
noncomputable def pd2 (L : Jet p → (Fin d → ℝ) → ℝ) (x u v : Jet p) (ω : Fin d → ℝ) : ℝ :=
  deriv (fun s : ℝ => pd L (x + s • u) v ω) 0

/-- Partial derivative in `ω_i`. -/
noncomputable def pdw (F : (Fin d → ℝ) → ℝ) (i : Fin d) (ω : Fin d → ℝ) : ℝ :=
  deriv (fun t : ℝ => F (ω + t • Pi.single i 1)) 0

/-- Euclidean norm of the gradient `|∇_ωF|`. -/
noncomputable def gradNorm (F : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) : ℝ := √(∑ i, pdw F i ω ^ 2)

/-- The Matérn log-density `log f_ϑ(ω) = τ - β log(a + |ω|²)`, `ϑ = (τ, a, β)` (`p = 1`). -/
noncomputable def matL (x : Jet 1) (ω : Fin d → ℝ) : ℝ := x.1 - x.2.2 * Real.log (x.2.1 0 + nsq ω)

lemma pd_matL_th (x : Jet 1) (ω : Fin d → ℝ) :
    pd matL x (eTh 0) ω = -x.2.2 * (x.2.1 0 + nsq ω)⁻¹ := by
  have : (fun t : ℝ => matL (x + t • eTh 0) ω) = fun t => x.1 - x.2.2 * Real.log (t + (x.2.1 0 + nsq ω)) := by
    funext t; simp [matL, eTh]; ring_nf; exact Or.inl trivial
  unfold pd; rw [this]
  simp [deriv_const_sub, deriv_const_mul_field', deriv_comp_add_const, Real.deriv_log]

lemma pd_matL_be (x : Jet 1) (ω : Fin d → ℝ) :
    pd matL x eBe ω = -Real.log (x.2.1 0 + nsq ω) := by
  have : (fun t : ℝ => matL (x + t • eBe) ω) =
      fun t => x.1 - x.2.2 * Real.log (x.2.1 0 + nsq ω) - t * Real.log (x.2.1 0 + nsq ω) := by
    funext t; simp [matL, eBe]; ring
  unfold pd; rw [this]
  simp

lemma pd_matL_tau (x : Jet 1) (ω : Fin d → ℝ) : pd matL x eTau ω = 1 := by
  have : (fun t : ℝ => matL (x + t • eTau) ω) = fun t => t + (x.1 - x.2.2 * Real.log (x.2.1 0 + nsq ω)) := by
    funext t; simp [matL, eTau]; ring
  unfold pd; rw [this]; simp

lemma pd2_matL_thth (x : Jet 1) (ω : Fin d → ℝ) :
    pd2 matL x (eTh 0) (eTh 0) ω = x.2.2 * ((x.2.1 0 + nsq ω) ^ 2)⁻¹ := by
  unfold pd2; simp_rw [pd_matL_th]
  have : (fun s : ℝ => -(x + s • eTh 0).2.2 * ((x + s • eTh 0).2.1 0 + nsq ω)⁻¹) =
      fun s => -x.2.2 * (s + (x.2.1 0 + nsq ω))⁻¹ := by
    funext s; simp [eTh]; ring_nf; exact Or.inl trivial
  rw [this]; simp [deriv_const_mul_field', deriv_comp_add_const]

lemma pd2_matL_thbe (x : Jet 1) (ω : Fin d → ℝ) :
    pd2 matL x (eTh 0) eBe ω = -(x.2.1 0 + nsq ω)⁻¹ := by
  unfold pd2; simp_rw [pd_matL_be]
  have : (fun s : ℝ => -Real.log ((x + s • eTh 0).2.1 0 + nsq ω)) =
      fun s => -Real.log (s + (x.2.1 0 + nsq ω)) := by
    funext s; simp [eTh]; ring_nf
  rw [this]; simp [deriv_comp_add_const, Real.deriv_log]

lemma pd2_matL_beth (x : Jet 1) (ω : Fin d → ℝ) :
    pd2 matL x eBe (eTh 0) ω = -(x.2.1 0 + nsq ω)⁻¹ := by
  unfold pd2; simp_rw [pd_matL_th]
  have : (fun s : ℝ => -(x + s • eBe).2.2 * ((x + s • eBe).2.1 0 + nsq ω)⁻¹) =
      fun s => -(x.2.1 0 + nsq ω)⁻¹ * s + (-x.2.2 * (x.2.1 0 + nsq ω)⁻¹) := by
    funext s; simp [eBe]; ring
  rw [this]; simp

lemma pd2_matL_bebe (x : Jet 1) (ω : Fin d → ℝ) : pd2 matL x eBe eBe ω = 0 := by
  unfold pd2; simp_rw [pd_matL_be]
  have : (fun s : ℝ => -Real.log ((x + s • eBe).2.1 0 + nsq ω)) = fun _ => -Real.log (x.2.1 0 + nsq ω) := by
    funext s; simp [eBe]
  rw [this]; simp


/-! ## Elementary facts on `|ω|` -/

lemma nsq_nonneg (ω : Fin d → ℝ) : 0 ≤ nsq ω := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma eNorm_nonneg (ω : Fin d → ℝ) : 0 ≤ eNorm ω := Real.sqrt_nonneg _

lemma eNorm_sq (ω : Fin d → ℝ) : eNorm ω ^ 2 = nsq ω := Real.sq_sqrt (nsq_nonneg ω)

lemma nsq_neg (ω : Fin d → ℝ) : nsq (-ω) = nsq ω := by simp [nsq]

lemma nsq_line (ω : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    nsq (ω + t • Pi.single i 1) = t ^ 2 + 2 * ω i * t + nsq ω := by
  unfold nsq
  have : ∀ j, (ω + t • (Pi.single i (1 : ℝ) : Fin d → ℝ)) j ^ 2 =
      ω j ^ 2 + (if j = i then t ^ 2 + 2 * ω i * t else 0) := by
    intro j
    by_cases h : j = i
    · subst h; simp; ring
    · simp [h]
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp; ring

lemma wEnv_one (ω : Fin d → ℝ) : wEnv 1 ω = (1 + eNorm ω)⁻¹ := by
  simp [wEnv, Real.rpow_neg_one]

lemma wEnv_two (ω : Fin d → ℝ) : wEnv 2 ω = ((1 + eNorm ω) ^ 2)⁻¹ := by
  have : 0 ≤ 1 + eNorm ω := by linarith [eNorm_nonneg ω]
  rw [wEnv, Real.rpow_neg this, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- `(1+s)² ≤ 2(1+1/c)(c+s²)` for `c > 0`, `s ≥ 0`. -/
lemma one_add_sq_le {c s : ℝ} (hc : 0 < c) (_hs : 0 ≤ s) : (1 + s) ^ 2 ≤ 2 * (1 + 1 / c) * (c + s ^ 2) := by
  have h1 : (1 + s) ^ 2 ≤ 2 * (1 + s ^ 2) := by nlinarith [sq_nonneg (1 - s)]
  have h2 : 1 + s ^ 2 ≤ (1 + 1 / c) * (c + s ^ 2) := by
    have : (1 + 1 / c) * (c + s ^ 2) = 1 + s ^ 2 + c + s ^ 2 / c := by field_simp; ring
    rw [this]; have : 0 ≤ s ^ 2 / c := by positivity
    linarith
  nlinarith

/-- `1/(c + s²) ≤ K (1+s)^{-2}` with `K = 2(1+1/c)`. -/
lemma inv_le_wEnv_two {c : ℝ} (hc : 0 < c) (ω : Fin d → ℝ) :
    (c + nsq ω)⁻¹ ≤ 2 * (1 + 1 / c) * wEnv 2 ω := by
  rw [wEnv_two, ← eNorm_sq]
  have hs := eNorm_nonneg ω
  have h := one_add_sq_le hc hs
  have hp : 0 < (1 + eNorm ω) ^ 2 := by positivity
  have hq : 0 < c + eNorm ω ^ 2 := by positivity
  rw [inv_le_iff_one_le_mul₀ hq]
  rw [show 2 * (1 + 1 / c) * ((1 + eNorm ω) ^ 2)⁻¹ * (c + eNorm ω ^ 2) =
    (2 * (1 + 1 / c) * (c + eNorm ω ^ 2)) / (1 + eNorm ω) ^ 2 by field_simp]
  rw [le_div_iff₀ hp]; linarith

/-- `s/(c+s²) ≤ K (1+s)^{-1}`. -/
lemma mul_inv_le_wEnv_one {c : ℝ} (hc : 0 < c) (ω : Fin d → ℝ) :
    eNorm ω * (c + nsq ω)⁻¹ ≤ 2 * (1 + 1 / c) * wEnv 1 ω := by
  have h := inv_le_wEnv_two hc ω
  rw [wEnv_two] at h; rw [wEnv_one]
  have hs := eNorm_nonneg ω
  have hp : 0 < 1 + eNorm ω := by linarith
  have hK : 0 ≤ 2 * (1 + 1 / c) := by positivity
  calc eNorm ω * (c + nsq ω)⁻¹ ≤ (1 + eNorm ω) * (2 * (1 + 1 / c) * ((1 + eNorm ω) ^ 2)⁻¹) :=
        mul_le_mul (by linarith) h (inv_nonneg.2 (by have := nsq_nonneg ω; positivity)) hp.le
    _ = 2 * (1 + 1 / c) * (1 + eNorm ω)⁻¹ := by field_simp


/-! ## Gradients of radial functions -/

lemma pdw_radial {Φ : ℝ → ℝ} {ω : Fin d → ℝ} (hΦ : DifferentiableAt ℝ Φ (nsq ω)) (i : Fin d) :
    pdw (fun ω => Φ (nsq ω)) i ω = deriv Φ (nsq ω) * (2 * ω i) := by
  unfold pdw
  have he : (fun t : ℝ => Φ (nsq (ω + t • (Pi.single i (1 : ℝ) : Fin d → ℝ)))) = fun t => Φ (t ^ 2 + 2 * ω i * t + nsq ω) := by
    funext t; rw [nsq_line]
  rw [he]
  have hin : HasDerivAt (fun t : ℝ => t ^ 2 + 2 * ω i * t + nsq ω) (2 * ω i) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    have h2 : HasDerivAt (fun t : ℝ => 2 * ω i * t) (2 * ω i) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * ω i)
    have := (h1.add h2).add_const (nsq ω)
    rwa [zero_add] at this
  exact (hΦ.hasDerivAt.comp_of_eq 0 hin (by ring)).deriv

lemma gradNorm_radial {Φ : ℝ → ℝ} {ω : Fin d → ℝ} (hΦ : DifferentiableAt ℝ Φ (nsq ω)) :
    gradNorm (fun ω => Φ (nsq ω)) ω = 2 * |deriv Φ (nsq ω)| * eNorm ω := by
  unfold gradNorm eNorm
  simp_rw [pdw_radial hΦ]
  have : ∑ i, (deriv Φ (nsq ω) * (2 * ω i)) ^ 2 = (2 * |deriv Φ (nsq ω)|) ^ 2 * nsq ω := by
    unfold nsq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_pow, sq_abs]; ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]


/-! ## Assumptions E and F (`supp/part3.tex`, Section `sec:unknown`)

The model is given by its log-density `L ϑ ω = log f_ϑ(ω)` (`f_ϑ = exp ∘ L ϑ > 0`), `ϑ = (τ, θ, β)`. -/

/-- **Assumption `ass:E`** (power-law decay at the truth `x₀`) on the set `U`. -/
structure AssE (L : Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (U : Set (Jet p)) : Prop where
  decay : (d : ℝ) / 2 < x₀.2.2
  even : ∀ x ∈ U, ∀ ω, Real.exp (L x (-ω)) = Real.exp (L x ω)
  cont : ∀ x ∈ U, Continuous fun ω => Real.exp (L x ω)
  bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ω, c * (1 + eNorm ω) ^ (-2 * x₀.2.2) ≤ Real.exp (L x₀ ω) ∧
    Real.exp (L x₀ ω) ≤ C * (1 + eNorm ω) ^ (-2 * x₀.2.2)

/-- **Assumption `ass:F`** (log-score bounds) on `U`, with orders `γ_j`. -/
structure AssF (L : Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (U : Set (Jet p)) (γ : Fin p → ℝ) : Prop where
  order : ∀ j, 0 ≤ γ j ∧ γ j ≤ d / 2
  smooth : ∀ ω, ContDiffOn ℝ 2 (fun x => L x ω) U
  /-- (i) -/
  first : ∃ C : ℝ, ∀ x ∈ U, ∀ ω, (∀ j, |pd L x (eTh j) ω| ≤ C * wEnv (γ j) ω) ∧
    |pd L x eBe ω + Real.log (1 + nsq ω)| ≤ C
  /-- (ii) -/
  second : ∃ C : ℝ, ∀ x ∈ U, ∀ ω,
    (∀ j k, |pd2 L x (eTh j) (eTh k) ω| ≤ C * (wEnv (γ j) ω * wEnv (γ k) ω)) ∧
    (∀ j, |pd2 L x (eTh j) eBe ω| ≤ C * wEnv (γ j) ω ∧ |pd2 L x eBe (eTh j) ω| ≤ C * wEnv (γ j) ω) ∧
    |pd2 L x eBe eBe ω| ≤ C
  /-- (iii), regularity in `ω` at the truth -/
  regular : ContDiff ℝ 1 (L x₀) ∧ ContDiff ℝ 1 (pd L x₀ eTau) ∧ (∀ j, ContDiff ℝ 1 (pd L x₀ (eTh j))) ∧
    ContDiff ℝ 1 (pd L x₀ eBe)
  /-- (iii), gradient bounds -/
  grad : ∃ C : ℝ, ∀ ω, gradNorm (L x₀) ω ≤ C * wEnv 1 ω ∧
    (∀ j, gradNorm (pd L x₀ (eTh j)) ω ≤ C * (wEnv (γ j) ω * wEnv 1 ω)) ∧
    gradNorm (fun ω => pd L x₀ eBe ω + Real.log (1 + nsq ω)) ω ≤ C * wEnv 1 ω

/-! ## The Matérn jet -/

/-- The truth `ϑ₀ = (τ₀, a₀, β₀)`. -/
def matX0 (τ₀ a₀ β₀ : ℝ) : Jet 1 := (τ₀, fun _ => a₀, β₀)

/-- The convex open neighbourhood `U = ℝ × (a₀/2, 2a₀) × (β₀-1, β₀+1)`. -/
noncomputable def matU (a₀ β₀ : ℝ) : Set (Jet 1) :=
  univ ×ˢ (univ.pi fun _ => Ioo (a₀ / 2) (2 * a₀)) ×ˢ Ioo (β₀ - 1) (β₀ + 1)

lemma matU_isOpen (a₀ β₀ : ℝ) : IsOpen (matU a₀ β₀) :=
  isOpen_univ.prod ((isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).prod isOpen_Ioo)

lemma matU_convex (a₀ β₀ : ℝ) : Convex ℝ (matU a₀ β₀) :=
  convex_univ.prod ((convex_pi fun _ _ => convex_Ioo _ _).prod (convex_Ioo _ _))

lemma matX0_mem {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) : matX0 τ₀ a₀ β₀ ∈ matU a₀ β₀ := by
  refine ⟨mem_univ _, fun _ _ => ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [matX0] <;> linarith

lemma matU_a {a₀ β₀ : ℝ} {x : Jet 1} (hx : x ∈ matU a₀ β₀) : a₀ / 2 < x.2.1 0 ∧ x.2.1 0 < 2 * a₀ :=
  hx.2.1 0 trivial

lemma matU_b {a₀ β₀ : ℝ} {x : Jet 1} (hx : x ∈ matU a₀ β₀) : |x.2.2| ≤ |β₀| + 1 := by
  obtain ⟨h1, h2⟩ := hx.2.2
  rw [abs_le]; constructor <;> cases abs_cases β₀ <;> linarith

lemma contDiff_nsq {n : WithTop ℕ∞} : ContDiff ℝ n (nsq (d := d)) := by
  unfold nsq
  fun_prop

/-- `|log(1+r) - log(a+r)| ≤ (1+2a₀)(1+2/a₀)` for `a ∈ (a₀/2, 2a₀)`, `r ≥ 0`. -/
lemma abs_log_sub_le {a₀ a r : ℝ} (ha₀ : 0 < a₀) (ha : a₀ / 2 < a) (ha' : a < 2 * a₀) (hr : 0 ≤ r) :
    |-Real.log (a + r) + Real.log (1 + r)| ≤ (1 + 2 * a₀) * (1 + 2 / a₀) := by
  have hv : 0 < a + r := by linarith
  have hu : 0 < 1 + r := by linarith
  have e1 : Real.log (1 + r) - Real.log (a + r) ≤ (1 + 2 * a₀) * (1 + 2 / a₀) := by
    rw [← Real.log_div hu.ne' hv.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hv.ne', div_le_iff₀ hv]
    have : (1 + 2 * a₀) * (1 + 2 / a₀) * (a₀ / 2) = (1 + 2 * a₀) * (a₀ / 2 + 1) := by field_simp
    have hK : 0 ≤ (1 + 2 * a₀) * (1 + 2 / a₀) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show a₀ / 2 ≤ a + r by linarith) hK]
  have e2 : Real.log (a + r) - Real.log (1 + r) ≤ (1 + 2 * a₀) * (1 + 2 / a₀) := by
    rw [← Real.log_div hv.ne' hu.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hu.ne', div_le_iff₀ hu]
    have : 0 ≤ 2 / a₀ := by positivity
    have hK : 1 + 2 * a₀ ≤ (1 + 2 * a₀) * (1 + 2 / a₀) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ 1 + r by linarith) (show 0 ≤ (1 + 2 * a₀) * (1 + 2 / a₀) by positivity)]
  rw [abs_le]; constructor <;> linarith

/-- **Assumption E for the Matérn jet.** -/
theorem matern_assE {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀) :
    AssE (matL (d := d)) (matX0 τ₀ a₀ β₀) (matU a₀ β₀) := by
  have hβ0 : 0 < β₀ := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  refine ⟨by simp [matX0]; linarith, fun x _ ω => by simp [matL, nsq_neg], fun x hx => ?_, ?_⟩
  · have := (matU_a hx).1
    have hpos : ∀ ω : Fin d → ℝ, x.2.1 0 + nsq ω ≠ 0 := fun ω => by linarith [nsq_nonneg ω]
    unfold matL
    exact Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul
      (Continuous.log (continuous_const.add (contDiff_nsq (n := 0)).continuous) hpos)))
  · set K := 2 * (1 + 1 / a₀)
    have hK : 0 < K := by positivity
    refine ⟨Real.exp τ₀ * (a₀ + 1) ^ (-β₀), Real.exp τ₀ * K ^ β₀, by positivity, by positivity, fun ω => ?_⟩
    have hs := eNorm_nonneg ω
    have hr : nsq ω = eNorm ω ^ 2 := (eNorm_sq ω).symm
    have hv : 0 < a₀ + nsq ω := by linarith [nsq_nonneg ω]
    have hp : 0 < (1 + eNorm ω) ^ 2 := by positivity
    have hexp : Real.exp (matL (matX0 τ₀ a₀ β₀) ω) = Real.exp τ₀ * (a₀ + nsq ω) ^ (-β₀) := by
      simp only [matL, matX0]
      rw [Real.rpow_def_of_pos hv, ← Real.exp_add]; ring_nf
    have hpow : (1 + eNorm ω) ^ (-2 * β₀) = ((1 + eNorm ω) ^ 2) ^ (-β₀) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
    simp only [matX0] at hexp ⊢
    rw [hexp, hpow]
    have up : a₀ + nsq ω ≤ (a₀ + 1) * (1 + eNorm ω) ^ 2 := by rw [hr]; nlinarith
    have lo : (1 + eNorm ω) ^ 2 ≤ K * (a₀ + nsq ω) := by rw [hr]; exact one_add_sq_le ha hs
    constructor
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [← Real.mul_rpow (by linarith) hp.le]
      exact Real.rpow_le_rpow_of_nonpos hv up (by linarith)
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have : (a₀ + nsq ω) ^ (-β₀) ≤ (K⁻¹ * (1 + eNorm ω) ^ 2) ^ (-β₀) := by
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
        rw [inv_mul_le_iff₀ hK]; exact lo
      refine this.trans_eq ?_
      rw [Real.mul_rpow (by positivity) hp.le, Real.inv_rpow hK.le, ← Real.rpow_neg hK.le, neg_neg]


lemma wEnv_nonneg (γ : ℝ) (ω : Fin d → ℝ) : 0 ≤ wEnv γ ω :=
  Real.rpow_nonneg (by linarith [eNorm_nonneg ω]) _

lemma matL_x0_eq (τ₀ a₀ β₀ : ℝ) :
    matL (d := d) (matX0 τ₀ a₀ β₀) = fun ω => (fun r => τ₀ - β₀ * Real.log (a₀ + r)) (nsq ω) := rfl

/-- **Assumption F for the Matérn jet** (`γ_a = 2`, `d ≥ 4`). -/
theorem matern_assF {τ₀ a₀ β₀ : ℝ} (hd : 4 ≤ d) (ha : 0 < a₀) :
    AssF (matL (d := d)) (matX0 τ₀ a₀ β₀) (matU a₀ β₀) (fun _ => 2) := by
  have ha2 : 0 < a₀ / 2 := by positivity
  set K := 2 * (1 + 1 / (a₀ / 2)) with hKdef
  have hK : 0 < K := by positivity
  set B := |β₀| + 1
  have hB : 0 < B := by positivity
  -- `(a + r)⁻¹ ≤ K w₂` on `U`
  have hinv : ∀ x ∈ matU a₀ β₀, ∀ ω : Fin d → ℝ, 0 < x.2.1 0 + nsq ω ∧ (x.2.1 0 + nsq ω)⁻¹ ≤ K * wEnv 2 ω := by
    intro x hx ω
    have h1 := (matU_a hx).1
    have hn := nsq_nonneg ω
    refine ⟨by linarith, ?_⟩
    exact (inv_anti₀ (by linarith) (by linarith)).trans (inv_le_wEnv_two ha2 ω)
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨fun _ => ⟨by norm_num, by linarith⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- `C²` in the jet
    intro ω
    have hpos : ∀ x ∈ matU a₀ β₀, x.2.1 0 + nsq ω ≠ 0 := fun x hx => (hinv x hx ω).1.ne'
    unfold matL
    have h1 : ContDiff ℝ 2 (fun x : Jet 1 => x.2.1 0 + nsq ω) := by fun_prop
    exact contDiff_fst.contDiffOn.sub (contDiff_snd.snd.contDiffOn.mul (h1.contDiffOn.log hpos))
  · -- (i)
    refine ⟨B * K + (1 + 2 * a₀) * (1 + 2 / a₀), fun x hx ω => ⟨fun j => ?_, ?_⟩⟩
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      obtain ⟨hp, hle⟩ := hinv x hx ω
      rw [pd_matL_th, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hp)]
      have hw := wEnv_nonneg 2 ω
      have : 0 ≤ (1 + 2 * a₀) * (1 + 2 / a₀) * wEnv 2 ω := by positivity
      calc |x.2.2| * (x.2.1 0 + nsq ω)⁻¹ ≤ B * (K * wEnv 2 ω) :=
            mul_le_mul (matU_b hx) hle (inv_nonneg.2 hp.le) hB.le
        _ ≤ _ := by nlinarith
    · rw [pd_matL_be]
      have := abs_log_sub_le ha (matU_a hx).1 (matU_a hx).2 (nsq_nonneg ω)
      have : 0 ≤ B * K := by positivity
      linarith
  · -- (ii)
    refine ⟨B * K ^ 2 + K, fun x hx ω => ⟨fun j k => ?_, fun j => ?_, ?_⟩⟩
    · obtain rfl : j = 0 := Subsingleton.elim _ _; obtain rfl : k = 0 := Subsingleton.elim _ _
      obtain ⟨hp, hle⟩ := hinv x hx ω
      rw [pd2_matL_thth, abs_mul, abs_of_pos (by positivity : 0 < ((x.2.1 0 + nsq ω) ^ 2)⁻¹), ← inv_pow]
      have hw := wEnv_nonneg 2 ω
      have h2 : ((x.2.1 0 + nsq ω)⁻¹) ^ 2 ≤ (K * wEnv 2 ω) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.2 hp.le) hle 2
      have hww : 0 ≤ K * (wEnv 2 ω * wEnv 2 ω) := by positivity
      calc |x.2.2| * ((x.2.1 0 + nsq ω)⁻¹) ^ 2 ≤ B * (K * wEnv 2 ω) ^ 2 :=
            mul_le_mul (matU_b hx) h2 (by positivity) hB.le
        _ ≤ _ := by nlinarith
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      obtain ⟨hp, hle⟩ := hinv x hx ω
      have hw := wEnv_nonneg 2 ω
      have : 0 ≤ B * K ^ 2 * wEnv 2 ω := by positivity
      rw [pd2_matL_thbe, pd2_matL_beth, abs_neg, abs_of_pos (inv_pos.2 hp)]
      constructor <;> nlinarith
    · rw [pd2_matL_bebe, abs_zero]; positivity
  · -- (iii) regularity
    have hpos : ∀ ω : Fin d → ℝ, a₀ + nsq ω ≠ 0 := fun ω => by linarith [nsq_nonneg ω]
    have hlog : ContDiff ℝ 1 fun ω : Fin d → ℝ => Real.log (a₀ + nsq ω) :=
      (contDiff_const.add contDiff_nsq).log hpos
    refine ⟨contDiff_const.sub (contDiff_const.mul hlog), ?_, fun j => ?_, ?_⟩
    · have : pd matL (matX0 τ₀ a₀ β₀) eTau = fun _ : Fin d → ℝ => (1 : ℝ) := funext fun ω => pd_matL_tau _ ω
      rw [this]; exact contDiff_const
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      have : pd matL (matX0 τ₀ a₀ β₀) (eTh 0) = fun ω : Fin d → ℝ => -β₀ * (a₀ + nsq ω)⁻¹ :=
        funext fun ω => pd_matL_th _ ω
      rw [this]
      exact contDiff_const.mul ((contDiff_const.add contDiff_nsq).inv hpos)
    · have : pd matL (matX0 τ₀ a₀ β₀) eBe = fun ω : Fin d → ℝ => -Real.log (a₀ + nsq ω) :=
        funext fun ω => pd_matL_be _ ω
      rw [this]; exact hlog.neg
  · -- (iii) gradients
    set K₀ := 2 * (1 + 1 / a₀)
    have hK₀ : 0 < K₀ := by positivity
    set K₁ := 2 * (1 + 1 / (1 : ℝ))
    refine ⟨2 * |β₀| * K₀ + 2 * |β₀| * K₀ ^ 2 + 2 * (K₀ + K₁), fun ω => ⟨?_, fun j => ?_, ?_⟩⟩
    all_goals
      have hn := nsq_nonneg ω
      have hp : 0 < a₀ + nsq ω := by linarith
      have hs := eNorm_nonneg ω
      have hw1 := wEnv_nonneg 1 ω
      have hw2 := wEnv_nonneg 2 ω
      have e1 : eNorm ω * (a₀ + nsq ω)⁻¹ ≤ K₀ * wEnv 1 ω := mul_inv_le_wEnv_one ha ω
      have e2 : (a₀ + nsq ω)⁻¹ ≤ K₀ * wEnv 2 ω := inv_le_wEnv_two ha ω
      have e3 : eNorm ω * (1 + nsq ω)⁻¹ ≤ K₁ * wEnv 1 ω := mul_inv_le_wEnv_one one_pos ω
      have hb := abs_nonneg β₀
    · have hD : HasDerivAt (fun r => τ₀ - β₀ * Real.log (a₀ + r)) (-(β₀ * (1 / (a₀ + nsq ω)))) (nsq ω) := by
        have := (((hasDerivAt_id (nsq ω)).const_add a₀).log hp.ne').const_mul β₀ |>.const_sub τ₀
        simpa using this
      rw [matL_x0_eq, gradNorm_radial hD.differentiableAt, hD.deriv]
      rw [abs_neg, abs_mul, one_div, abs_of_pos (inv_pos.2 hp)]
      have h1 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 2 * |β₀|)
      have eq : 2 * (|β₀| * (a₀ + nsq ω)⁻¹) * eNorm ω = 2 * |β₀| * (eNorm ω * (a₀ + nsq ω)⁻¹) := by ring
      have : 0 ≤ (2 * |β₀| * K₀ ^ 2 + 2 * (K₀ + K₁)) * wEnv 1 ω := by positivity
      have eq2 : (2 * |β₀| * K₀ + 2 * |β₀| * K₀ ^ 2 + 2 * (K₀ + K₁)) * wEnv 1 ω =
        2 * |β₀| * (K₀ * wEnv 1 ω) + (2 * |β₀| * K₀ ^ 2 + 2 * (K₀ + K₁)) * wEnv 1 ω := by ring
      rw [eq, eq2]; exact h1.trans (le_add_of_nonneg_right this)
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      have hfun : pd matL (matX0 τ₀ a₀ β₀) (eTh 0) = fun ω : Fin d → ℝ => (fun r => -β₀ * (a₀ + r)⁻¹) (nsq ω) :=
        funext fun ω => pd_matL_th _ ω
      have hD : HasDerivAt (fun r => -β₀ * (a₀ + r)⁻¹) (-β₀ * (-1 / (a₀ + nsq ω) ^ 2)) (nsq ω) := by
        have := (((hasDerivAt_id (nsq ω)).const_add a₀).inv hp.ne').const_mul (-β₀)
        simpa using this
      rw [hfun, gradNorm_radial hD.differentiableAt, hD.deriv]
      have habs : |-β₀ * (-1 / (a₀ + nsq ω) ^ 2)| = |β₀| * (a₀ + nsq ω)⁻¹ * (a₀ + nsq ω)⁻¹ := by
        rw [abs_mul, abs_neg, neg_div, abs_neg, abs_div, abs_one, abs_of_pos (by positivity : 0 < (a₀ + nsq ω) ^ 2)]
        field_simp
      rw [habs]
      have : 2 * (|β₀| * (a₀ + nsq ω)⁻¹ * (a₀ + nsq ω)⁻¹) * eNorm ω ≤
          2 * |β₀| * ((K₀ * wEnv 2 ω) * (K₀ * wEnv 1 ω)) := by
        have h1 := mul_le_mul e2 e1 (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * |β₀|)
        have eq : 2 * (|β₀| * (a₀ + nsq ω)⁻¹ * (a₀ + nsq ω)⁻¹) * eNorm ω =
          2 * |β₀| * ((a₀ + nsq ω)⁻¹ * (eNorm ω * (a₀ + nsq ω)⁻¹)) := by ring
        linarith
      have : 0 ≤ (2 * |β₀| * K₀ + 2 * (K₀ + K₁)) * (wEnv 2 ω * wEnv 1 ω) := by positivity
      have eq2 : (2 * |β₀| * K₀ + 2 * |β₀| * K₀ ^ 2 + 2 * (K₀ + K₁)) * (wEnv 2 ω * wEnv 1 ω) =
        2 * |β₀| * ((K₀ * wEnv 2 ω) * (K₀ * wEnv 1 ω)) +
          (2 * |β₀| * K₀ + 2 * (K₀ + K₁)) * (wEnv 2 ω * wEnv 1 ω) := by ring
      rw [eq2]; exact (by assumption : _ ≤ 2 * |β₀| * ((K₀ * wEnv 2 ω) * (K₀ * wEnv 1 ω))).trans
        (le_add_of_nonneg_right this)
    · have hfun : (fun ω : Fin d → ℝ => pd matL (matX0 τ₀ a₀ β₀) eBe ω + Real.log (1 + nsq ω)) =
          fun ω => (fun r => -Real.log (a₀ + r) + Real.log (1 + r)) (nsq ω) := by
        funext ω; rw [pd_matL_be]; rfl
      have hp1 : 0 < 1 + nsq ω := by linarith
      have hD : HasDerivAt (fun r => -Real.log (a₀ + r) + Real.log (1 + r))
          (-(1 / (a₀ + nsq ω)) + 1 / (1 + nsq ω)) (nsq ω) := by
        have := (((hasDerivAt_id (nsq ω)).const_add a₀).log hp.ne').neg.add
          (((hasDerivAt_id (nsq ω)).const_add 1).log hp1.ne')
        exact this
      rw [hfun, gradNorm_radial hD.differentiableAt, hD.deriv]
      have h1 : |-(1 / (a₀ + nsq ω)) + 1 / (1 + nsq ω)| ≤ (a₀ + nsq ω)⁻¹ + (1 + nsq ω)⁻¹ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, one_div, one_div, abs_of_pos (inv_pos.2 hp), abs_of_pos (inv_pos.2 hp1)]
      have h2 : 2 * |-(1 / (a₀ + nsq ω)) + 1 / (1 + nsq ω)| * eNorm ω ≤
          2 * (eNorm ω * (a₀ + nsq ω)⁻¹ + eNorm ω * (1 + nsq ω)⁻¹) := by nlinarith
      have : 0 ≤ (2 * |β₀| * K₀ + 2 * |β₀| * K₀ ^ 2) * wEnv 1 ω := by positivity
      nlinarith


/-! ## Assumption G: the growth part -/

/-- **Lower bound `|h^{-2}s_a(w/h)| ≥ c₀(a₀h² + |w|²)^{-1}`** on `[-π,π]^d∖{0}`, `0 < h ≤ 1` (the `q = 0` alias
carries a fixed fraction of the folded mass). -/
lemma abs_gSymb_one_ge {β₀ a₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀) :
    ∃ c₀ > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ w : Fin d → ℝ, ‖w‖ ≤ π → w ≠ 0 →
      c₀ * (a₀ * h ^ 2 + rhoE w 0)⁻¹ ≤ |gSymb a₀ β₀ h w 1| := by
  have hβ0 : 0 < β₀ := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  have hS := summable_norm_intVec_rpow (d := d) (s := 2 * β₀) hβ
  set T := π ^ (-(2 * β₀)) * ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(2 * β₀))
  have hT : 0 ≤ T := mul_nonneg (by positivity) (tsum_nonneg fun q => by positivity)
  set A := a₀ + d * π ^ 2 + 1
  have hA : 0 < A := by have := pi_pos; positivity
  set m := A ^ (-β₀)
  have hm : 0 < m := Real.rpow_pos_of_pos hA _
  refine ⟨β₀ * (m / (m + T)), by positivity, fun h h0 h1 w hw hw0 => ?_⟩
  obtain ⟨hx, su, sa, -, hpos⟩ := gSymb_summable hβ ha h hw hw0
  set x := fun q => a₀ * h ^ 2 + rhoE w q with hxdef
  have hx0A : x 0 ≤ A := by
    have hh2 : h ^ 2 ≤ 1 := by nlinarith
    have : a₀ * h ^ 2 ≤ a₀ := by nlinarith
    simp only [x, A]; linarith [rhoE_zero_le_const hw]
  set u0 := x 0 ^ (-β₀)
  have hu0 : m ≤ u0 := Real.rpow_le_rpow_of_nonpos (hx 0) hx0A (by linarith)
  -- numerator
  have hN : u0 * (x 0)⁻¹ ≤ ∑' q, x q ^ (-β₀) * (x q)⁻¹ :=
    sa.le_tsum 0 fun q _ => mul_nonneg (Real.rpow_nonneg (hx q).le _) (inv_nonneg.2 (hx q).le)
  -- denominator
  have hpt : ∀ q, x q ^ (-β₀) ≤ (if q = 0 then u0 else 0) + π ^ (-(2 * β₀)) * ‖intVec q‖ ^ (-(2 * β₀)) := by
    intro q
    by_cases hq : q = 0
    · subst hq; simp only [ite_true]; have : 0 ≤ π ^ (-(2 * β₀)) * ‖intVec (0 : Fin d → ℤ)‖ ^ (-(2 * β₀)) := by
        positivity
      linarith
    · simp only [hq, ite_false, zero_add]
      have hρq := rhoE_ge hw hq
      have hq1 := one_le_norm_intVec hq
      have hpq : 0 < (π * ‖intVec q‖) ^ 2 := by have := pi_pos; positivity
      have hxq : (π * ‖intVec q‖) ^ 2 ≤ x q := by simp only [x]; nlinarith [sq_nonneg h]
      calc x q ^ (-β₀) ≤ ((π * ‖intVec q‖) ^ 2) ^ (-β₀) := Real.rpow_le_rpow_of_nonpos hpq hxq (by linarith)
        _ = π ^ (-(2 * β₀)) * ‖intVec q‖ ^ (-(2 * β₀)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by have := pi_pos; positivity),
              Real.mul_rpow pi_pos.le (norm_nonneg _)]
            push_cast; ring_nf
  have hsumR : Summable fun q : Fin d → ℤ => (if q = 0 then u0 else 0) + π ^ (-(2 * β₀)) * ‖intVec q‖ ^ (-(2 * β₀)) :=
    (summable_of_ne_finset_zero (s := {0}) fun q hq => by simp at hq; simp [hq]).add (hS.mul_left _)
  have hD : ∑' q, x q ^ (-β₀) ≤ u0 + T := by
    refine (su.tsum_le_tsum hpt hsumR).trans_eq ?_
    rw [Summable.tsum_add (summable_of_ne_finset_zero (s := {0}) fun q hq => by simp at hq; simp [hq])
      (hS.mul_left _), tsum_ite_eq, tsum_mul_left]
  -- assemble
  have hu0p : 0 < u0 := Real.rpow_pos_of_pos (hx 0) _
  have hu0T : 0 < u0 + T := by linarith
  have hfrac : m / (m + T) ≤ u0 / (u0 + T) := by
    rw [div_le_div_iff₀ (by positivity) hu0T]; nlinarith
  have hx0 := hx 0
  have key : β₀ * (m / (m + T)) * (x 0)⁻¹ ≤ β₀ * ((∑' q, x q ^ (-β₀) * (x q)⁻¹) / ∑' q, x q ^ (-β₀)) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hβ0.le
    calc m / (m + T) * (x 0)⁻¹ ≤ u0 / (u0 + T) * (x 0)⁻¹ :=
          mul_le_mul_of_nonneg_right hfrac (inv_nonneg.2 hx0.le)
      _ = u0 * (x 0)⁻¹ / (u0 + T) := by ring
      _ ≤ _ := div_le_div₀ ((mul_nonneg hu0p.le (inv_nonneg.2 hx0.le)).trans hN) hN hpos hD
  have hlo := le_tsum_avg (fun q => Real.rpow_nonneg (hx q).le _) su sa hpos (A := 0)
    fun q => (inv_pos.2 (hx q)).le
  simp only [gSymb, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [mul_div_assoc, abs_mul, abs_neg, abs_of_pos hβ0, abs_of_nonneg hlo]
  exact key


/-- `|h^{-2}s_a(w/h)| ≤ β₀(a₀h²)^{-1}` (`a₀, h > 0`). -/
lemma abs_gSymb_one_le_const {β₀ a₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (ha : 0 < a₀) {h : ℝ} (hh : 0 < h)
    {w : Fin d → ℝ} (hw : ‖w‖ ≤ π) (hw0 : w ≠ 0) : |gSymb a₀ β₀ h w 1| ≤ β₀ * (a₀ * h ^ 2)⁻¹ := by
  have hβ0 : 0 < β₀ := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  obtain ⟨hx, su, sa, -, hpos⟩ := gSymb_summable hβ ha.le h hw hw0
  have hρ := rhoE_pos hw hw0
  have hup := tsum_avg_le (fun q => Real.rpow_nonneg (hx q).le _) su sa hpos (B := (a₀ * h ^ 2)⁻¹) fun q =>
    inv_anti₀ (by positivity) (by linarith [hρ q])
  have hlo := le_tsum_avg (fun q => Real.rpow_nonneg (hx q).le _) su sa hpos (A := 0)
    fun q => (inv_pos.2 (hx q)).le
  simp only [gSymb, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [mul_div_assoc, abs_mul, abs_neg, abs_of_pos hβ0, abs_of_nonneg hlo]
  exact mul_le_mul_of_nonneg_left hup hβ0.le

lemma continuous_eNorm : Continuous (eNorm (d := d)) :=
  Real.continuous_sqrt.comp (contDiff_nsq (n := 0)).continuous

lemma continuous_wEnv (γ : ℝ) : Continuous (wEnv (d := d) γ) :=
  Continuous.rpow_const (f := fun ω => 1 + eNorm ω) (continuous_const.add continuous_eNorm)
    fun ω => Or.inl (ne_of_gt (by linarith [eNorm_nonneg ω]))

lemma nsq_inv_smul {h : ℝ} (w : Fin d → ℝ) : nsq (h⁻¹ • w) = h⁻¹ ^ 2 * nsq w := by
  unfold nsq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma eNorm_inv_smul {h : ℝ} (hh : 0 < h) (w : Fin d → ℝ) : eNorm (h⁻¹ • w) = h⁻¹ * eNorm w := by
  unfold eNorm; rw [nsq_inv_smul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

lemma nsq_eq_rhoE (w : Fin d → ℝ) : nsq w = rhoE w 0 := (rhoE_zero_eq w).symm

/-- **Growth for `a`**: `∫_{C_h}m_2² ≤ CJ_{h,aa}` for `0 < h ≤ 1`. -/
theorem growth_a {Dv a₀ β₀ : ℝ} (hd : 0 < d) (hDv : 0 < Dv) (hβ : (d : ℝ) < 2 * β₀) (ha : 0 < a₀) :
    ∃ C, ∀ h : ℝ, 0 < h → h ≤ 1 → IntegrableOn (fun ω => wEnv 2 ω ^ 2) (cellH d h) ∧
      ∫ ω in cellH d h, wEnv 2 ω ^ 2 ≤ C * Jh d Dv a₀ β₀ h 1 1 := by
  obtain ⟨c₀, hc₀, hlow⟩ := abs_gSymb_one_ge hβ ha.le (d := d)
  set K := (a₀ + 1) ^ 2 / c₀ ^ 2
  set cD := Dv / (2 * (2 * π) ^ d)
  have hcD : 0 < cD := by have := pi_pos; positivity
  refine ⟨K / cD, fun h h0 h1 => ⟨((continuous_wEnv 2).pow 2).continuousOn.integrableOn_compact isCompact_Icc, ?_⟩⟩
  rw [integral_cellH h0]
  have hint : Integrable (fun w => K * h ^ 4 * gSymb a₀ β₀ h w 1 ^ 2) (μc d) := by
    refine Integrable.const_mul ?_ _
    refine Integrable.mono' (integrable_const ((β₀ * (a₀ * h ^ 2)⁻¹) ^ 2))
      ((gSymb_aestronglyMeasurable hd hβ ha.le h 1).pow 2) ?_
    filter_upwards [ae_cell_ne_zero hd] with w hw'
    obtain ⟨-, hw, hw0⟩ := hw'
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_gSymb_one_le_const hβ ha h0 hw hw0) 2
  have hle : ∫ w, wEnv 2 (h⁻¹ • w) ^ 2 ∂μc d ≤ ∫ w, K * h ^ 4 * gSymb a₀ β₀ h w 1 ^ 2 ∂μc d := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun w => sq_nonneg _) hint ?_
    filter_upwards [ae_cell_ne_zero hd] with w hw'
    obtain ⟨-, hw, hw0⟩ := hw'
    have hl := hlow h h0 h1 w hw hw0
    have he := eNorm_nonneg w
    have hρ : rhoE w 0 = eNorm w ^ 2 := by rw [← nsq_eq_rhoE, eNorm_sq]
    rw [hρ] at hl
    have hx : 0 < a₀ * h ^ 2 + eNorm w ^ 2 := by positivity
    have hp1 : 0 < (h + eNorm w) ^ 2 := by positivity
    have hw2 : wEnv 2 (h⁻¹ • w) = h ^ 2 / (h + eNorm w) ^ 2 := by
      rw [wEnv_two, eNorm_inv_smul h0]; field_simp
    have key : a₀ * h ^ 2 + eNorm w ^ 2 ≤ (a₀ + 1) * (h + eNorm w) ^ 2 := by nlinarith [mul_nonneg h0.le he]
    have step1 : h ^ 2 / (h + eNorm w) ^ 2 ≤ (a₀ + 1) * h ^ 2 / (a₀ * h ^ 2 + eNorm w ^ 2) := by
      rw [div_le_div_iff₀ hp1 hx]
      have := mul_le_mul_of_nonneg_left key (sq_nonneg h)
      nlinarith
    have hg : (a₀ * h ^ 2 + eNorm w ^ 2)⁻¹ ≤ |gSymb a₀ β₀ h w 1| / c₀ := by
      rw [le_div_iff₀ hc₀]; linarith
    have step2 : (a₀ + 1) * h ^ 2 / (a₀ * h ^ 2 + eNorm w ^ 2) ≤ (a₀ + 1) * h ^ 2 * (|gSymb a₀ β₀ h w 1| / c₀) := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hg (by positivity)
    have h0' : 0 ≤ h ^ 2 / (h + eNorm w) ^ 2 := by positivity
    rw [hw2]
    calc (h ^ 2 / (h + eNorm w) ^ 2) ^ 2 ≤ ((a₀ + 1) * h ^ 2 * (|gSymb a₀ β₀ h w 1| / c₀)) ^ 2 :=
          pow_le_pow_left₀ h0' (step1.trans step2) 2
      _ = K * h ^ 4 * gSymb a₀ β₀ h w 1 ^ 2 := by
          simp only [K]; rw [mul_pow, mul_pow, div_pow, sq_abs]; field_simp
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
  rw [integral_const_mul, Jh_eq hd hβ ha.le h0]
  simp only [scl, Matrix.cons_val_one, Matrix.cons_val_zero]
  simp only [cD] at *
  field_simp


/-- The logarithmic envelope `Λ_h(ω) = 1 + |log{h(1+|ω|)}|` (`= Λ̄_h` on `C_h`). -/
noncomputable def lamEnv (h : ℝ) (ω : Fin d → ℝ) : ℝ := 1 + |Real.log (h * (1 + eNorm ω))|

/-- `Λ_h(w/h) ≤ a + 4‖w‖^{-1/2}` on `[-π,π]^d∖{0}`, `0 < h ≤ 1`. -/
lemma lamEnv_inv_smul_le {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) {w : Fin d → ℝ} (hw : ‖w‖ ≤ π) (hw0 : w ≠ 0) :
    lamEnv h (h⁻¹ • w) ≤ (1 + Real.log (2 + d * π ^ 2) + Real.log (d * π ^ 2 + 1)) + 4 * ‖w‖ ^ (-(1 / 2 : ℝ)) +
      0 * ‖w‖ ^ (-(2 : ℝ)) := by
  have hρ0 := rhoE_pos hw hw0 0
  have hρc := rhoE_zero_le_const hw
  have hlog := abs_log_rhoE_zero_le hw hw0
  have he : eNorm w = √(rhoE w 0) := by rw [eNorm, nsq_eq_rhoE]
  have hep : 0 < eNorm w := by rw [he]; exact Real.sqrt_pos.2 hρ0
  have hsq : eNorm w ^ 2 = rhoE w 0 := by rw [← nsq_eq_rhoE, eNorm_sq]
  have harg : h * (1 + eNorm (h⁻¹ • w)) = h + eNorm w := by
    rw [eNorm_inv_smul h0]; field_simp
  have hB : 0 ≤ Real.log (2 + d * π ^ 2) := Real.log_nonneg (by have := pi_pos; nlinarith [sq_nonneg π])
  have hab : |Real.log (h + eNorm w)| ≤ Real.log (2 + d * π ^ 2) + |Real.log (rhoE w 0)| := by
    have hpos : 0 < h + eNorm w := by linarith
    by_cases hc : 1 ≤ h + eNorm w
    · rw [abs_of_nonneg (Real.log_nonneg hc)]
      have : h + eNorm w ≤ 2 + d * π ^ 2 := by nlinarith [sq_nonneg (eNorm w - 1)]
      have := Real.log_le_log hpos this
      linarith [abs_nonneg (Real.log (rhoE w 0))]
    · push Not at hc
      rw [abs_of_neg (Real.log_neg hpos hc)]
      have h2 : Real.log (eNorm w) ≤ Real.log (h + eNorm w) := Real.log_le_log hep (by linarith)
      have h3 : Real.log (eNorm w) = Real.log (rhoE w 0) / 2 := by rw [he, Real.log_sqrt hρ0.le]
      have h4 : Real.log (rhoE w 0) < 0 := by
        have : eNorm w < 1 := by linarith
        have : rhoE w 0 < 1 := by rw [← hsq]; nlinarith
        exact Real.log_neg hρ0 this
      rw [abs_of_neg h4]; linarith
  unfold lamEnv; rw [harg]; linarith

lemma continuous_lamEnv {h : ℝ} (h0 : 0 < h) : Continuous (lamEnv (d := d) h) := by
  unfold lamEnv
  refine continuous_const.add (Continuous.abs ?_)
  have hc : Continuous fun ω : Fin d → ℝ => h * (1 + eNorm ω) :=
    continuous_const.mul (continuous_const.add continuous_eNorm)
  exact hc.log fun ω => (mul_pos h0 (by linarith [eNorm_nonneg ω])).ne'

/-- **Growth for `β`**: `∫_{C_h}Λ_h² ≤ CJ_{h,ββ}` for `h` small (`J_{h,ββ} ≍ h^{-d}`, from the limit `∫Λ₀² > 0`). -/
theorem growth_b {Dv a₀ β₀ : ℝ} (hd : 2 ≤ d) (hDv : 0 < Dv) (hβ : (d : ℝ) < 2 * β₀) (ha : 0 < a₀) :
    ∃ C, ∀ᶠ h in 𝓝[>] (0 : ℝ), IntegrableOn (fun ω => lamEnv h ω ^ 2) (cellH d h) ∧
      ∫ ω in cellH d h, lamEnv h ω ^ 2 ≤ C * Jh d Dv a₀ β₀ h 2 2 := by
  have hd0 : 0 < d := by omega
  -- `∫Λ₀² > 0`
  set hs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hspos : ∀ n, 0 < hs n := fun n => by positivity
  have hsT : Tendsto hs atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hspos⟩
  have hL := (gammaS_b_gram hd0 hβ ha.le hsT (gammaSInputs_concrete hDv hβ ha.le hspos hsT
    (S := {0, 2}) (Or.inr ⟨hd, le_rfl⟩))).1 2 (by simp)
  set Lβ := ∫ w, gLim (d := d) β₀ w 2 ^ 2 ∂μc d
  -- `∫ g_β(h)² → ∫Λ₀²`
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
        |gSymb a₀ β₀ h w 2| ≤ (1 + K + L) + 4 * ‖w‖ ^ (-(1 / 2 : ℝ)) + 0 * ‖w‖ ^ (-(2 : ℝ)) := by
      filter_upwards [hev] with h hh
      filter_upwards [ae_cell_ne_zero hd0] with w hw'
      have := hK2 h hh.1 hh.2 w hw'.2.1 hw'.2.2
      have := abs_log_rhoE_zero_le hw'.2.1 hw'.2.2
      linarith
    exact tendsto_integral_mul_of_dominated (Eventually.of_forall fun h => gSymb_aestronglyMeasurable hd0 hβ ha.le h 2)
      (Eventually.of_forall fun h => gSymb_aestronglyMeasurable hd0 hβ ha.le h 2) hlim hlim hdom hdom
      (integrable_domFun_sq hd (Or.inl rfl))
  have hLeq : ∫ w, gLim (d := d) β₀ w 2 * gLim β₀ w 2 ∂μc d = Lβ := by
    simp only [Lβ, sq]
  rw [hLeq] at hT
  have hbig : ∀ᶠ h in 𝓝[>] (0 : ℝ), Lβ / 2 < ∫ w, gSymb a₀ β₀ h w 2 * gSymb a₀ β₀ h w 2 ∂μc d :=
    hT.eventually (Ioi_mem_nhds (half_lt_self hL))
  -- the bound
  set a := 1 + Real.log (2 + d * π ^ 2) + Real.log (d * π ^ 2 + 1)
  set Q := ∫ w, (a + 4 * ‖w‖ ^ (-(1 / 2 : ℝ)) + 0 * ‖w‖ ^ (-(2 : ℝ))) ^ 2 ∂μc d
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
      (integrable_domFun_sq hd (Or.inl rfl)) ?_
    filter_upwards [ae_cell_ne_zero hd0] with w hw'
    have h1' := lamEnv_inv_smul_le h0 h1 hw'.2.1 hw'.2.2
    have h0' : 0 ≤ lamEnv h (h⁻¹ • w) := by unfold lamEnv; positivity
    exact pow_le_pow_left₀ h0' h1' 2
  rw [Jh_eq hd0 hβ ha.le h0]
  simp only [scl, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_one]
  have hhd : 0 < (h ^ d)⁻¹ := by positivity
  calc (h ^ d)⁻¹ * ∫ w, lamEnv h (h⁻¹ • w) ^ 2 ∂μc d ≤ (h ^ d)⁻¹ * Q := mul_le_mul_of_nonneg_left hle hhd.le
    _ = 2 * Q / (cD * Lβ) * (cD * (h ^ d)⁻¹ * (Lβ / 2)) := by field_simp
    _ ≤ 2 * Q / (cD * Lβ) * (cD * (h ^ d)⁻¹ * ∫ w, gSymb a₀ β₀ h w 2 * gSymb a₀ β₀ h w 2 ∂μc d) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ.le (by positivity)) (by positivity)


/-! ## Assumption G and the assembled `thm:gammaS`(b) -/

/-- **Assumption `ass:G`** (growth and nondegeneracy) for a Whittle information `J h` (grid spacing `h`) with
envelopes `M h ω a` on `C_h`: `∫_{C_h}(M^h_a)² ≤ CJ_{h,aa}` for small `h`, and `Δ_hJ_hΔ_h → Γ ≻ 0`
(`Δ_h = diag(J_h)^{-1/2}`). -/
structure AssG {ι : Type*} [Fintype ι] (d : ℕ) (J : ℝ → Matrix ι ι ℝ) (M : ℝ → (Fin d → ℝ) → ι → ℝ)
    (Γ : Matrix ι ι ℝ) : Prop where
  growth : ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a, IntegrableOn (fun ω => M h ω a ^ 2) (cellH d h) ∧
    ∫ ω in cellH d h, M h ω a ^ 2 ≤ C * J h a a
  limit : ∀ hs : ℕ → ℝ, (∀ n, 0 < hs n) → Tendsto hs atTop (𝓝[>] 0) → ∀ a b,
    Tendsto (fun n => 1 / √(J (hs n) a a) * J (hs n) a b * (1 / √(J (hs n) b b))) atTop (𝓝 (Γ a b))
  posDef : Γ.PosDef

/-- The envelopes `M^h_τ = 1`, `M^h_a = m_2`, `M^h_β = Λ̄_h` on `C_h`. -/
noncomputable def matEnv (h : ℝ) (ω : Fin d → ℝ) : Fin 3 → ℝ := ![1, wEnv 2 ω, lamEnv h ω]

lemma Jh_diag_nonneg (Dv a₀ β₀ h : ℝ) (hDv : 0 < Dv) (a : Fin 3) : 0 ≤ Jh d Dv a₀ β₀ h a a := by
  simp only [Jh, Matrix.of_apply]
  exact mul_nonneg (by have := pi_pos; positivity) (integral_nonneg fun ω => mul_self_nonneg _)

/-- The growth part of Assumption G for the Matérn jet (`d ≥ 2`, `a₀ > 0`). -/
theorem matern_growth {Dv a₀ β₀ : ℝ} (hd : 2 ≤ d) (hDv : 0 < Dv) (hβ : (d : ℝ) < 2 * β₀) (ha : 0 < a₀) :
    ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a, IntegrableOn (fun ω => matEnv h ω a ^ 2) (cellH d h) ∧
      ∫ ω in cellH d h, matEnv h ω a ^ 2 ≤ C * Jh d Dv a₀ β₀ h a a := by
  have hd0 : 0 < d := by omega
  obtain ⟨Ca, hCa⟩ := growth_a (Dv := Dv) hd0 hDv hβ ha
  obtain ⟨Cb, hCb⟩ := growth_b hd hDv hβ ha
  set cD := Dv / (2 * (2 * π) ^ d)
  have hcD : 0 < cD := by have := pi_pos; positivity
  refine ⟨1 / cD + |Ca| + |Cb|, ?_⟩
  filter_upwards [hCb, Ioc_mem_nhdsGT one_pos] with h hb hh
  obtain ⟨h0, h1⟩ := hh
  have hle : ∀ (c : ℝ) a, c * Jh d Dv a₀ β₀ h a a ≤ |c| * Jh d Dv a₀ β₀ h a a := fun c a =>
    mul_le_mul_of_nonneg_right (le_abs_self c) (Jh_diag_nonneg Dv a₀ β₀ h hDv a)
  have hJ := Jh_diag_nonneg (d := d) Dv a₀ β₀ h hDv
  intro a
  fin_cases a
  · refine ⟨continuous_const.continuousOn.integrableOn_compact isCompact_Icc, ?_⟩
    simp only [matEnv, Fin.zero_eta, Matrix.cons_val_zero, one_pow]
    have e : Jh d Dv a₀ β₀ h 0 0 = cD * ∫ _ω in cellH d h, (1 : ℝ) := by
      simp [Jh, sSymb, cD]
    have := hJ 0
    rw [e] at this ⊢
    have hI : 0 ≤ ∫ _ω in cellH d h, (1 : ℝ) := integral_nonneg fun _ => zero_le_one
    have : 0 ≤ (|Ca| + |Cb|) * (cD * ∫ _ω in cellH d h, (1 : ℝ)) := by positivity
    calc ∫ _ω in cellH d h, (1 : ℝ) = 1 / cD * (cD * ∫ _ω in cellH d h, (1 : ℝ)) := by field_simp
      _ ≤ _ := by nlinarith
  · obtain ⟨hi, hb'⟩ := hCa h h0 h1
    refine ⟨hi, ?_⟩
    simp only [matEnv, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    have := hle Ca 1
    have := hJ 1
    have : 0 ≤ (1 / cD + |Cb|) * Jh d Dv a₀ β₀ h 1 1 := by positivity
    nlinarith
  · obtain ⟨hi, hb'⟩ := hb
    refine ⟨hi, ?_⟩
    simp only [matEnv, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have := hle Cb 2
    have := hJ 2
    have : 0 ≤ (1 / cD + |Ca|) * Jh d Dv a₀ β₀ h 2 2 := by positivity
    nlinarith


/-- The Matérn model has a free log-scale: `log f_{(τ,θ,β)} = τ + log f_{(0,θ,β)}` (paragraph *Model*). -/
lemma matL_logScale (x : Jet 1) (ω : Fin d → ℝ) : matL x ω = x.1 + matL (0, x.2) ω := by
  simp [matL]; ring

/-- The scores of `matL` are those folded in `sSymb`: `∂_af = -β₀(a₀+|ω|²)^{-β₀-1}e^{τ₀}` and
`∂_βf = -log(a₀+|ω|²)(a₀+|ω|²)^{-β₀}e^{τ₀}` at the truth. -/
lemma matL_scores (τ₀ a₀ β₀ : ℝ) (ha : 0 < a₀) (ω : Fin d → ℝ) :
    Real.exp (matL (matX0 τ₀ a₀ β₀) ω) = Real.exp τ₀ * (a₀ + nsq ω) ^ (-β₀) ∧
    Real.exp (matL (matX0 τ₀ a₀ β₀) ω) * pd matL (matX0 τ₀ a₀ β₀) (eTh 0) ω =
      Real.exp τ₀ * (-β₀ * (a₀ + nsq ω) ^ (-β₀ - 1)) ∧
    Real.exp (matL (matX0 τ₀ a₀ β₀) ω) * pd matL (matX0 τ₀ a₀ β₀) eBe ω =
      Real.exp τ₀ * ((a₀ + nsq ω) ^ (-β₀) * -Real.log (a₀ + nsq ω)) := by
  have hv : 0 < a₀ + nsq ω := by linarith [nsq_nonneg ω]
  have hexp : Real.exp (matL (matX0 τ₀ a₀ β₀) ω) = Real.exp τ₀ * (a₀ + nsq ω) ^ (-β₀) := by
    simp only [matL, matX0]
    rw [Real.rpow_def_of_pos hv, ← Real.exp_add]; ring_nf
  refine ⟨hexp, ?_, ?_⟩
  · rw [hexp, pd_matL_th, Real.rpow_sub_one hv.ne']; simp only [matX0]; ring
  · rw [hexp, pd_matL_be]; simp only [matX0]; ring

lemma seq_inv_pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity

lemma seq_inv_tendsto : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall seq_inv_pos⟩

/-- **`thm:gammaS`(b), `d ≥ 5`, complete**: for the Matérn jet `(τ, a, β)` with `a₀ > 0`, `β₀ > d/2`, on the convex
open neighbourhood `U` of `ϑ₀`, Assumptions E, F (`γ_a = 2`) and G hold, with `Γ` the normalized Gram matrix of
`(1, -β₀σ, Λ₀)` in `L²([-π,π]^d)` (positive definite). -/
theorem gammaS_b_d5_full {Dv τ₀ a₀ β₀ : ℝ} (hd : 5 ≤ d) (hDv : 0 < Dv) (hβ : (d : ℝ) < 2 * β₀) (ha : 0 < a₀) :
    IsOpen (matU a₀ β₀) ∧ Convex ℝ (matU a₀ β₀) ∧ matX0 τ₀ a₀ β₀ ∈ matU a₀ β₀ ∧
    AssE (matL (d := d)) (matX0 τ₀ a₀ β₀) (matU a₀ β₀) ∧
    AssF (matL (d := d)) (matX0 τ₀ a₀ β₀) (matU a₀ β₀) (fun _ => 2) ∧
    AssG d (fun h => Jh d Dv a₀ β₀ h) matEnv (gramLim d β₀) :=
  ⟨matU_isOpen a₀ β₀, matU_convex a₀ β₀, matX0_mem ha, matern_assE ha hβ, matern_assF (by omega) ha,
    ⟨matern_growth (by omega) hDv hβ ha, fun _ hpos hh a b => (gammaS_b_d5_concrete hd hDv hβ ha.le hpos hh).1 a b,
    (gammaS_b_d5_concrete hd hDv hβ ha.le seq_inv_pos seq_inv_tendsto).2⟩⟩

/-- **`thm:gammaS`(b), `d = 4`, complete**: Assumptions E, F (`γ_a = 2 = d/2`) and G hold for the Matérn jet, with
`Γ = gamma4 ρ₀` (positive definite, `|ρ₀| < 1`), and `J_{h,aa}/{|D|β₀²log(1/h)/(16π²)} → 1`. -/
theorem gammaS_b_d4_full {Dv τ₀ a₀ β₀ : ℝ} (hDv : 0 < Dv) (hβ : (4 : ℝ) < 2 * β₀) (ha : 0 < a₀) :
    IsOpen (matU a₀ β₀) ∧ Convex ℝ (matU a₀ β₀) ∧ matX0 τ₀ a₀ β₀ ∈ matU a₀ β₀ ∧
    AssE (matL (d := 4)) (matX0 τ₀ a₀ β₀) (matU a₀ β₀) ∧
    AssF (matL (d := 4)) (matX0 τ₀ a₀ β₀) (matU a₀ β₀) (fun _ => 2) ∧
    AssG 4 (fun h => Jh 4 Dv a₀ β₀ h) matEnv (gamma4 (rho0 4 β₀)) ∧ |rho0 4 β₀| < 1 ∧
    ∀ hs : ℕ → ℝ, (∀ n, 0 < hs n) → Tendsto hs atTop (𝓝[>] 0) →
      Tendsto (fun n => Jh 4 Dv a₀ β₀ (hs n) 1 1 / (Dv * β₀ ^ 2 * Real.log (1 / hs n) / (16 * π ^ 2))) atTop
        (𝓝 1) := by
  have hβ' : ((4 : ℕ) : ℝ) < 2 * β₀ := by exact_mod_cast hβ
  obtain ⟨-, hpd, hrho, -⟩ := gammaS_b_d4_final hDv hβ ha seq_inv_pos seq_inv_tendsto
  exact ⟨matU_isOpen a₀ β₀, matU_convex a₀ β₀, matX0_mem ha, matern_assE ha hβ', matern_assF le_rfl ha,
    ⟨matern_growth (by norm_num) hDv hβ' ha, fun _ hpos hh a b => (gammaS_b_d4_final hDv hβ ha hpos hh).1 a b, hpd⟩,
    hrho, fun _ hpos hh => (gammaS_b_d4_final hDv hβ ha hpos hh).2.2.2⟩

end MLEJets.Partials19b

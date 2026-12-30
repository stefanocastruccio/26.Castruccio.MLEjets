import MLEJets.Bridge.LemPcNearPaper_57a
noncomputable section
set_option autoImplicit false
namespace RvP1
open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton MLEJets MLEJets.Bridge
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid MLEJets.Partials19b GaussianLean.L2Compression
open scoped Matrix.Norms.L2Operator
variable {p d : ℕ}

/-- `‖Gw‖ ≤ B‖w‖` for `w ∈ V`: `σ(G) = ‖GΠ‖ ≤ sup|g|`. -/
lemma sigma_le {X : Type*} [MeasurableSpace X] {ν : Measure X} {k : ℕ} {φ : Fin k → X → ℝ} (hφ : L2Ortho ν φ)
    {g : X → ℝ} {B : ℝ} (hg : BddSymb ν g B) (c : Fin k → ℝ) :
    ∫ x, (g x * lin φ c x) ^ 2 ∂ν ≤ B ^ 2 * ∑ i, c i ^ 2 := by
  have hl := memLp_lin hφ c
  rw [← integral_lin_sq hφ c, ← integral_const_mul]
  refine integral_mono_ae ((memLp_symb_mul hφ hg hl).integrable_sq) (hl.integrable_sq.const_mul _) (hg.bound.mono fun x hx => ?_)
  simp only [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs (g x)]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {γ : Fin p → ℝ}
  {N : ℕ → ℕ} {h : ℕ → ℝ} {m : ∀ n, Fin (N n) → (Fin d → ℤ)} {Dd : Set (EuclideanSpace ℝ (Fin d))}
  {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}

/-- (F1), (F2) with the paper's restricted norm `σ(G) = ‖GΠ‖`, and `dμ/dω ≤ C`. -/
theorem pc_near_sigma {Θ' : Set (Jet p)} (H : AssLanS_56a L x₀ Θ' γ Dd N h m Γ) (hK : centAssKi L Θ' γ) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (Cr : ℝ) :
    let R := cnJRepU (assHS_zero H.E H.F H.logScale) (fun _ _ => hK) H.isOpen H.mem H.dim N h m H.h_pos H.h_le H.inj
          Dd H.D_pos (Set.mem_univ 0) H.growth Cr
    (∃ C : ℝ, ∀ᶠ n in atTop, ∀ u : P3Vec (p + 2), u ∈ centU x₀ Θ' h (centDelta Dd L x₀ h) n →
      |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| < 2 * C₀ / Real.log (1 / h n) →
      ∀ c, ∫ x, (R.r n u.ofLp 0 x * lin (R.φ n) c x) ^ 2 ∂R.ν n ≤ C ^ 2 * ∑ i, c i ^ 2) ∧
    (∀ (T ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec (p + 2), ‖u‖ ≤ T → ∀ a c,
      ∫ x, (R.dr n a u.ofLp 0 x * lin (R.φ n) c x) ^ 2 ∂R.ν n ≤ ε ^ 2 * ∑ i, c i ^ 2) ∧
    ∃ C : ℝ, ∀ n x, chrW (R.φ n) x ≤ C := by
  intro R
  have hH := assHS_zero H.E H.F H.logScale
  have hKη : ∀ e ∈ (Set.univ : Set (P3Vec 0)), centAssKi ((fun _ => L) e) Θ' γ := fun _ _ => hK
  have hΔ := centDelta_pos H.F H.dim H.h_pos H.h_le H.D_pos H.growth
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (H.grid n (m n j)).2 ⟨j, rfl⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos H.D_pos (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF H.F H.dim H.h_pos H.h_le H.h_lim hΔ hcD (fun n a => rfl) H.growth.choose_spec
  have hΔ0 : ∀ n a, 0 ≤ centDelta Dd L x₀ h n a := fun n a => (hΔ n a).le
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, C, K, hc, hcC, hK0, hr⟩ := centNuisRep_range_nearU hH hKη H.isOpen H.mem N (centDelta Dd L x₀ h) none h m hΔ
      H.h_pos H.h_le H.inj (2 * C₀) (by linarith)
      (DrJ := cnDrU hH hKη H.isOpen H.mem N (centDelta Dd L x₀ h) none h m hΔ H.h_pos H.h_le H.inj)
      (D2rJ := cnD2rU hH hKη H.isOpen H.mem N (centDelta Dd L x₀ h) none h m hΔ H.h_pos H.h_le H.inj)
      (MeJ := cnMe (γ := γ) (centDelta Dd L x₀ h) h Cr) (ρJ := l2RhoD h)
    refine ⟨|Real.exp K * C| + |Real.exp (-K) * c| + 1, ?_⟩
    have hnear := P3near_sub_cnNear_57a hH hKη H.isOpen H.mem N (centDelta Dd L x₀ h) none h m hΔ H.h_pos H.h_le H.inj H.h_lim
      (2 * C₀) ((centNuisCovU hH hKη H.isOpen H.mem N (centDelta Dd L x₀ h) none h m hΔ H.h_pos H.h_le H.inj).toCovData.toModel
        (P3Atoms.triv (p + 2) 0 N)) rfl (fun n => rfl) (fun n => rfl) (centU x₀ Θ' h (centDelta Dd L x₀ h))
      (Eventually.of_forall fun n u hu => by rw [WithLp.toLp_ofLp]; exact hu)
    filter_upwards [hnear] with n hn u hu hβ c'
    have hu' := hn u ⟨hu, hβ⟩
    refine sigma_le (R.ortho n) ⟨centNuisRep_r_measU hH hKη H.isOpen H.mem N (centDelta Dd L x₀ h) none h m hΔ H.h_pos H.h_le
      H.inj n u.ofLp 0, ae_of_all _ fun x => ?_⟩ c'
    obtain ⟨h1, h2⟩ := hr n u.ofLp hu'.2.1 hu'.2.2 0 (Set.mem_univ _) x
    show |(centNuisRepU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).r n u.ofLp 0 x| ≤ _
    rw [abs_le]
    constructor <;> cases abs_cases (Real.exp K * C) <;> cases abs_cases (Real.exp (-K) * c) <;> linarith
  · intro T ε hε
    obtain ⟨K, hK0, hb⟩ := cnDr_bound_KU hH hKη H.isOpen H.mem N (centDelta Dd L x₀ h) none h m hΔ H.h_pos H.h_le H.inj 1
      zero_le_one (γ := γ)
    have hK1 : 0 < K + 1 := by linarith
    have he0 := cnH_mem hH.η0_mem (0 : P3Vec 0)
    have hball := centModelU_ball_sub (hH.E _ he0) (hH.F _ he0) H.isOpen H.mem (hH.logScale _ he0) (hKη _ he0) N (0 : P3Vec 0)
      (centDelta Dd L x₀ h) none h m hΔ H.h_pos H.h_le H.inj (centDelta_tendsto_zero hΔ0 hES)
      (centDelta_log_tendsto_zero H.h_pos H.h_le hΔ0 hES) T
    have he : ∀ᶠ n in atTop, ∀ a, ∀ ω, centDelta Dd L x₀ h n a * centEnv γ (h n) a ω ≤ ε / (K + 1) :=
      eventually_all.2 fun a => (hES a).e3b (ε / (K + 1)) (div_pos hε hK1)
    filter_upwards [hball, he] with n hbn hen u hu a c'
    have hu' : WithLp.ofLp u ∈ Metric.closedBall (0 : Fin (p + 2) → ℝ) T := by
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hu)).2 fun i => ?_
      exact (PiLp.norm_apply_le u i).trans hu
    obtain ⟨hu1, hu2, hu3⟩ := hbn hu'
    refine sigma_le (R.ortho n) ⟨(cnDr_measurableU hH hKη H.isOpen H.mem N (centDelta Dd L x₀ h) none h m hΔ H.h_pos H.h_le H.inj
      n u.ofLp 0 a).aestronglyMeasurable, ae_of_all _ fun x => ?_⟩ c'
    have h1 := hb n u.ofLp hu1 hu2 hu3 0 x a
    have h2 := hen a (WithLp.ofLp x.1)
    have h3 : 0 ≤ centDelta Dd L x₀ h n a * centEnv γ (h n) a (WithLp.ofLp x.1) := mul_nonneg (hΔ0 n a) (centEnv_nonneg _ a _)
    calc |R.dr n a u.ofLp 0 x| ≤ K * (centDelta Dd L x₀ h n a * centEnv γ (h n) a (WithLp.ofLp x.1)) := h1
      _ ≤ (K + 1) * (ε / (K + 1)) := mul_le_mul (by linarith) h2 h3 hK1.le
      _ = ε := by field_simp
  · have he := cnH_mem hH.η0_mem (0 : P3Vec 0)
    obtain ⟨C₁, hC₁, hchr⟩ := centModelU_chrW (hH.E _ he) (hH.F _ he) H.isOpen H.mem (hH.logScale _ he) (hKη _ he) N 0
      (centDelta Dd L x₀ h) none h m hΔ H.h_pos H.h_le H.inj H.D_bdd H.D_pos hgrid'
    refine ⟨C₁, fun n x => ?_⟩
    show chrW ((cnRepSU hH hKη H.isOpen H.mem N (centDelta Dd L x₀ h) none h m hΔ H.h_pos H.h_le H.inj Cr (γ := γ)).φ n) x ≤ C₁
    unfold cnRepSU centSliceU
    exact hchr _ _ _ _ n x
end RvP1

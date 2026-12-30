import MLEJets.Bridge.P3L2LocalGenEnv
import MLEJets.Bridge.P3L2RepChrist
import MLEJets.Bridge.P3FoldCovN
import MLEJets.Bridge.L2ConditionsA
import MLEJets.Bridge.P3L2RepSymb

/-!
# The `L²(C_h)` representation of a stage-dependent folded model (`P3FoldModelN`, e.g. `centModel`)

* `P3FoldModelN.sqrtW`, `l2Rep`: the representation of `P3FoldCov.l2Rep` for `M.toFoldCov` with a factor
  `WWᵀ = Σₙ(0)` (side conditions `F₀ > 0`, measurable, discharged).
* `P3FoldModelN.l2Rep_chrW_bounded`: **Christoffel bound** `Π(x,x) ≤ C₀`, one `C₀` for all `n`, `x`, factors and
  envelopes, when the density at `ϑ₀` is one `f` for all `n` (as for `centModel`, `f = e^{L(ϑ₀)}`) with the
  two-sided power bound and the `ω`-gradient bound of `lem:pc-facts`, on the grid design `x_s = hm_s ∈ D`.
* `P3FoldModelN.l2Rep_localM_env`: `LocalM` with a **general envelope** (`P3FoldCov.l2Rep_localM_env`), the
  Christoffel input discharged: remaining inputs are the envelope systems and (V2).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelN

variable (M : P3FoldModelN q r d)

lemma F_zero_pos (n : ℕ) (ω : E) : 0 < M.toFoldCov.F n 0 M.toFoldCov.η0 ω := by
  rw [M.toFoldCov_F_zero]
  exact foldSum_pos_of_pos (M.pos n _ (M.mem0 n)) (M.hi n _ (M.mem0 n)) (M.s_gt n) (M.hh n) _

lemma F_zero_meas (n : ℕ) : Measurable (M.toFoldCov.F n 0 M.toFoldCov.η0) := by
  rw [M.toFoldCov_F_zero]
  exact P3FoldModelN.foldE_meas (M.fθ_meas n _ (M.mem0 n)) _

/-- a factor `W` with `WWᵀ = Σₙ(0,η₀)` -/
noncomputable def sqrtW (n : ℕ) : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ :=
  (exists_factor_of_posDef _ (M.toFoldCov.pd n 0 M.toFoldCov.η0)).choose

lemma sqrtW_unit (n : ℕ) : IsUnit (M.sqrtW n).det :=
  (exists_factor_of_posDef _ (M.toFoldCov.pd n 0 M.toFoldCov.η0)).choose_spec.1

lemma sqrtW_mul (n : ℕ) : M.sqrtW n * (M.sqrtW n)ᵀ = M.toFoldCov.Sig n 0 M.toFoldCov.η0 :=
  (exists_factor_of_posDef _ (M.toFoldCov.pd n 0 M.toFoldCov.η0)).choose_spec.2

/-- **The `L²(C_h)` representation of a `P3FoldModelN`** with the standard factor. -/
noncomputable def l2Rep (Dr : ℕ → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2r : ℕ → Fin q → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin q → E × Fin 2 → ℝ) (ρ : ℕ → E × Fin 2 → ℝ) : L2Rep q (P3Vec r) M.N (E × Fin 2) :=
  M.toFoldCov.l2Rep M.sqrtW M.F_zero_pos M.F_zero_meas M.sqrtW_unit M.sqrtW_mul Dr D2r Me ρ

lemma x_injective (n : ℕ) : Function.Injective (M.toFoldCov.x n) := fun i j hij => by
  have hh := (M.hh n).ne'
  simp only [P3FoldModelN.toFoldCov] at hij
  have h2 := smul_right_injective _ hh hij
  refine M.hm n (funext fun k => ?_)
  have := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v k) h2
  simpa [GaussianLean.Poisson.zE] using this

/-- **`Π(x,x) ≤ C₀` for the `L²(C_h)` representation of a `P3FoldModelN`** whose density at `ϑ₀` is a single `f`
(`lem:pc-facts`(ii) / `lem:christoffel`): one `C₀` for all `n`, `x`, `Dr`, `D2r`, envelopes and radii. -/
theorem l2Rep_chrW_bounded {f : (Fin d → ℝ) → ℝ} (hf0 : ∀ n, M.fθ n M.ϑ0 = f)
    {c Cf s : ℝ} (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-s) ≤ f η)
    (hhi : ∀ η, f η ≤ Cf * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-s)) (hs : (d : ℝ) < s)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt f (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * f η) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ Dr D2r Me ρ n x, chrW ((M.l2Rep Dr D2r Me ρ).φ n) x ≤ C₀ := by
  have hfm : Measurable f := by rw [← hf0 0]; exact M.fθ_meas 0 _ (M.mem0 0)
  obtain ⟨C₀, hC₀, hb⟩ := (pc_facts_ii_foldE hc hlo hhi hs hAω hfm hfω hfω' hDd hDd0).1
  have hF0 : ∀ n ω, M.toFoldCov.F n 0 M.toFoldCov.η0 ω = foldE (M.h n) f ω := fun n ω => by
    rw [M.toFoldCov_F_zero, hf0]
  refine ⟨C₀, hC₀, fun Dr D2r Me ρ n x => ?_⟩
  obtain ⟨ω, ε⟩ := x
  refine P3FoldCov.l2Rep_chrW_le (C := M.toFoldCov) n ω ε (fun a ha => ?_)
  set T : Finset E := Finset.univ.image (M.toFoldCov.x n)
  set a' : E → ℂ := fun t => ∑ s, if M.toFoldCov.x n s = t then (a s : ℂ) else 0
  have hinj := M.x_injective n
  have hp : ∀ ω, trigPoly T a' ω =
      ∑ s, (a s : ℂ) * Complex.exp ((⟪M.toFoldCov.x n s, ω⟫_ℝ : ℂ) * Complex.I) := by
    intro ω
    unfold trigPoly
    rw [Finset.sum_image (fun i _ j _ h => hinj h)]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [a', hinj.eq_iff, wave]
  have hT : ∀ t ∈ T, t ∈ Dd ∧ ∃ k : Fin d → ℤ, t = latticePt d (M.h n) k := by
    intro t ht
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨hgrid n s, M.m n s, (latticePt_eq_smul_zE _ _).symm⟩
  have hpc : Continuous fun ω => trigPoly T a' ω := by
    unfold trigPoly wave; fun_prop
  have hbd : ∀ ω, ‖‖trigPoly T a' ω‖ ^ 2‖ ≤ (∑ s, |a s|) ^ 2 := by
    intro ω
    rw [hp, norm_pow, norm_norm]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hint : Integrable (fun ω => M.toFoldCov.F n 0 M.toFoldCov.η0 ω * ‖trigPoly T a' ω‖ ^ 2)
      (volume.restrict (Ch (M.h n))) :=
    (M.toFoldCov.F_int n 0 M.toFoldCov.η0).mul_bdd (hpc.norm.pow 2).aestronglyMeasurable (ae_of_all _ hbd)
  have hN : gridNorm (fun h => foldE h f) (M.h n) (trigPoly T a') ≤ ENNReal.ofReal 1 := by
    unfold gridNorm
    calc ∫⁻ ω in Ch (M.h n), ‖trigPoly T a' ω‖ₑ ^ 2 * ENNReal.ofReal (foldE (M.h n) f ω)
        = ∫⁻ ω in Ch (M.h n), ENNReal.ofReal (M.toFoldCov.F n 0 M.toFoldCov.η0 ω * ‖trigPoly T a' ω‖ ^ 2) := by
          refine lintegral_congr fun ω => ?_
          rw [ENNReal.ofReal_mul (M.F_zero_pos n ω).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
            hF0, mul_comm]
      _ = ENNReal.ofReal (∫ ω in Ch (M.h n), M.toFoldCov.F n 0 M.toFoldCov.η0 ω * ‖trigPoly T a' ω‖ ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun ω => mul_nonneg (M.F_zero_pos n ω).le (sq_nonneg _))).symm
      _ ≤ ENNReal.ofReal 1 := by
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [hp]; exact ha
  have := hb (M.h n) (M.hh n) (M.hh1 n) T hT a' 1 zero_le_one hN ω
  rw [hF0, ← hp]
  simpa using this

/-- **`LocalM` for the `L²(C_h)` representation of a `P3FoldModelN`, general envelope**: the Christoffel input
discharged (single density `f` at `ϑ₀`, `lem:pc-facts`); inputs: envelope systems `(Me · a, Δ_aa)` (any exponent;
`Me` measurable, `≥ 0`, bounded per `n`) and (V2). -/
theorem l2Rep_localM_env {f : (Fin d → ℝ) → ℝ} (hf0 : ∀ n, M.fθ n M.ϑ0 = f)
    {c Cf s : ℝ} (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-s) ≤ f η)
    (hhi : ∀ η, f η ≤ Cf * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-s)) (hs : (d : ℝ) < s)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt f (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * f η)
    {Dr : ℕ → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {D2r : ℕ → Fin q → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {ρ : ℕ → E × Fin 2 → ℝ} {Δ : ℕ → Fin q → ℝ} {Me : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Cb Cs Aex : ℝ}
    (hCb : 0 ≤ Cb) (hCs : max Cb 1 ≤ Cs) (hΔ0 : ∀ n a, 0 ≤ Δ n a)
    (hMm : ∀ n a, Measurable (Me n a)) (hM0 : ∀ n a ω, 0 ≤ Me n a ω) (hMB : ∀ n a, ∃ B, ∀ ω, Me n a ω ≤ B)
    (hES : ∀ a, GridEnvSys (d := d) M.h (fun n => Me n a) (fun n => Δ n a) Aex)
    {𝒰 : ℕ → Set (Fin q → ℝ)}
    (hsymb : P3FoldCov.L2PcLocalSymbEnv (M.l2Rep Dr D2r
      (fun n a x => Cs * (Δ n a * P3FoldCov.l2EnvG Me n a x)) ρ) Δ Me Cb 𝒰) :
    (M.l2Rep Dr D2r (fun n a x => Cs * (Δ n a * P3FoldCov.l2EnvG Me n a x)) ρ).LocalM := by
  obtain ⟨C₀, hC₀, hchr⟩ := M.l2Rep_chrW_bounded hf0 hc hlo hhi hs hDd hDd0 hgrid hAω hfω hfω'
  exact M.toFoldCov.l2Rep_localM_env M.hh hCb hCs hΔ0 hMm hM0 hMB hC₀ (fun n x => hchr _ _ _ _ n x) hES hsymb

/-- **`∂_u r_u(ω,ε)`** for the `L²(C_h)` representation of a `P3FoldModelN`:
`∑ₐ Δₙₐ(∂_aF_u)_h/F_{0,h} · e_aᵀ`. -/
noncomputable def DrN (n : ℕ) (u : Fin q → ℝ) (_η : P3Vec r) (x : E × Fin 2) : (Fin q → ℝ) →L[ℝ] ℝ :=
  ∑ a, (M.Δ n a * foldE (M.h n) (M.dθ n (M.ptS n (WithLp.toLp 2 u)) a) x.1 /
    M.toFoldCov.F n 0 M.toFoldCov.η0 x.1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a

lemma DrN_single (n : ℕ) (u : Fin q → ℝ) (η : P3Vec r) (x : E × Fin 2) (a : Fin q) :
    M.DrN n u η x (Pi.single a 1) = M.Δ n a * foldE (M.h n) (M.dθ n (M.ptS n (WithLp.toLp 2 u)) a) x.1 /
      M.toFoldCov.F n 0 M.toFoldCov.η0 x.1 := FinRep.sum_smul_proj_single _ a

lemma ptS_zero (n : ℕ) : M.ptS n 0 = M.ϑ0 := by
  unfold P3FoldModelN.ptS P3FoldModelN.pt
  have : M.ϑ0 + WithLp.toLp 2 (fun b => M.Δ n b * WithLp.ofLp (0 : P3Vec q) b) = M.ϑ0 := by
    ext b; simp
  rw [this, ite_eq_left (M.mem0 n)]

/-- **`L2Rep.Reg` for the `L²(C_h)` representation of a `P3FoldModelN`, general envelope** (`∂_ur = DrN`, any
`D2r`, `M_a = C_sΔ_aa Me_a` with `Me` measurable, `≥ 0`, bounded for each `n`). -/
theorem l2Rep_reg_env {D2r : ℕ → Fin q → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {ρ : ℕ → E × Fin 2 → ℝ} {Δ : ℕ → Fin q → ℝ} {Me : ℕ → Fin q → (Fin d → ℝ) → ℝ} (Cs : ℝ)
    (hMm : ∀ n a, Measurable (Me n a)) (hM0 : ∀ n a ω, 0 ≤ Me n a ω) (hMB : ∀ n a, ∃ B, ∀ ω, Me n a ω ≤ B) :
    (M.l2Rep M.DrN D2r (fun n a x => Cs * (Δ n a * P3FoldCov.l2EnvG Me n a x)) ρ).Reg := by
  set R := M.l2Rep M.DrN D2r (fun n a x => Cs * (Δ n a * P3FoldCov.l2EnvG Me n a x)) ρ
  have hF0 := M.F_zero_meas
  refine ⟨fun n u => ?_, fun n a => ?_, Eventually.of_forall fun n a => ?_⟩
  · show AEStronglyMeasurable (fun p : E × Fin 2 =>
      M.toFoldCov.F n (WithLp.toLp 2 u) M.toFoldCov.η0 p.1 / M.toFoldCov.F n 0 M.toFoldCov.η0 p.1 - 1) _
    exact ((((P3FoldModelN.foldE_meas (M.fθ_meas n _ (M.ptS_mem n _)) (M.h n)).comp measurable_fst).div
      ((hF0 n).comp measurable_fst)).sub_const 1).aestronglyMeasurable
  · have e : R.dr n a 0 R.η₀ = fun x : E × Fin 2 => M.Δ n a * foldE (M.h n)
        (M.dθ n (M.ptS n (WithLp.toLp 2 0)) a) x.1 / M.toFoldCov.F n 0 M.toFoldCov.η0 x.1 := by
      funext x; exact M.DrN_single n 0 M.η0 x a
    rw [e, WithLp.toLp_zero, M.ptS_zero]
    exact ((((P3FoldModelN.foldE_meas (M.dθ_meas n a) (M.h n)).comp measurable_fst).const_mul _).div
      ((hF0 n).comp measurable_fst)).aestronglyMeasurable
  obtain ⟨B, hB⟩ := hMB n a
  have hMb : ∀ x, |R.M n a x| ≤ |Cs| * (|Δ n a| * |B|) := fun x => by
    show |Cs * (Δ n a * Me n a (WithLp.ofLp x.1))| ≤ _
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg _)
    rw [abs_of_nonneg (hM0 _ _ _)]; exact (hB _).trans (le_abs_self _)
  have hMm' : Measurable (R.M n a) :=
    measurable_const.mul (measurable_const.mul ((hMm n a).comp ((WithLp.measurable_ofLp _ _).comp measurable_fst)))
  have hpow : ∀ k : ℕ, Integrable (fun x => R.M n a x ^ k * chrW (R.φ n) x) (R.ν n) := fun k =>
    integrable_bdd_mul_chrW (R.ortho n) (B := (|Cs| * (|Δ n a| * |B|)) ^ k)
      ⟨(hMm'.pow_const k).aestronglyMeasurable, ae_of_all _ fun x => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMb x) k⟩
  exact ⟨⟨_, fun x => (le_abs_self _).trans (hMb x)⟩, hpow 2, hpow 4⟩

end P3FoldModelN

end MLEJets.Bridge

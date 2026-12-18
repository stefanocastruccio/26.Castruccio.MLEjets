import MLEJets.Bridge.P3L2RepChrist
import MLEJets.Bridge.L2LkVerify
import GaussianLean.Elementary.PiLpTransfer
import GaussianLean.Matrices.L2CompressionLin

/-!
# The local hypotheses `LocalM` for the concrete `L²(C_h)` representation (FinRep fix, step 3c, first part)

`L2Rep.localM_of_bounds`: (V2) at `η₀` (`C²` in `u` with `|∂_{u_a}r| ≤ C_bΔ_aa m_a`,
`|∂_{u_a}∂_{u_b}r| ≤ C_bΔ_aaΔ_bb m_a m_b` on `𝒰ₙ ⊇` balls, `∂_ar` measurable) and (V3) (`Δ_aa²∫m_a²Π dν ≤ C`,
`Δ_aa sup m_a → 0`) give `L2Rep.LocalM` with `M_a = C_*Δ_aa m_a` (measurability only at `η₀`).

`P3FoldModelAB.l2RepStd_localM`: for the model of Assumptions A–B with the standard factor, `ρ(ω,ε) = |ω|_∞`,
`m_a(ω,ε) = m_{γ_a}(ω)`, (V3) is discharged from the grid envelope system (`GridEnvSys`, (e2)–(e3)) and the
Christoffel bound `Π ≤ C₀` (`l2RepStd_chrW_bounded`). This is the `L²` replacement of `localM_ofFold_cells`: no
cells, no `P3FoldSample`. The remaining input is the pointwise symbol hypothesis (V2) (`L2PcLocalSymb`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.TaperGrid GaussianLean.Skeleton GaussianLean.Poisson GaussianLean.Christoffel

set_option linter.unusedSectionVars false

namespace L2Rep

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X)

/-- **`LocalM` from (V2) at `η₀` and (V3)** (bounded case of `thm:lk-verify`, local part; measurability of the
derivative symbols only at `η₀`). -/
theorem localM_of_bounds {𝒰 : ℕ → Set (Fin q → ℝ)}
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    {Δ : ℕ → Fin q → ℝ} {mₑ : ℕ → Fin q → X → ℝ} {Cb Cs : ℝ} (hCb : 0 ≤ Cb) (hCs : max Cb 1 ≤ Cs)
    (hM : ∀ n a x, R.M n a x = Cs * (Δ n a * mₑ n a x)) (hΔm : ∀ n a x, 0 ≤ Δ n a * mₑ n a x)
    (hdm : ∀ n a u, AEStronglyMeasurable (R.dr n a u R.η₀) (R.ν n))
    (hV2 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ x,
      HasFDerivAt (fun v => R.r n v R.η₀ x) (R.Dr n u R.η₀ x) u ∧
      (∀ a, HasFDerivAt (fun v => R.Dr n v R.η₀ x (Pi.single a 1)) (R.D2r n a u R.η₀ x) u) ∧
      (∀ a, |R.Dr n u R.η₀ x (Pi.single a 1)| ≤ Cb * (Δ n a * mₑ n a x)) ∧
      (∀ a b, |R.D2r n a u R.η₀ x (Pi.single b 1)| ≤ Cb * ((Δ n a * mₑ n a x) * (Δ n b * mₑ n b x))))
    (hint : ∀ n a, Integrable (fun x => (Δ n a * mₑ n a x) ^ 2 * chrW (R.φ n) x) (R.ν n))
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, ∫ x, (Δ n a * mₑ n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ C')
    (hsup : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ x, Δ n a * mₑ n a x ≤ ε) : R.LocalM := by
  have hV2' : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ ({R.η₀} : Set N), ∀ x,
      HasFDerivAt (fun v => R.r n v η x) (R.Dr n u η x) u ∧
      (∀ a, HasFDerivAt (fun v => R.Dr n v η x (Pi.single a 1)) (R.D2r n a u η x) u) ∧
      (∀ a, |R.Dr n u η x (Pi.single a 1)| ≤ Cb * (Δ n a * mₑ n a x)) ∧
      (∀ a b, |R.D2r n a u η x (Pi.single b 1)| ≤ Cb * ((Δ n a * mₑ n a x) * (Δ n b * mₑ n b x))) :=
    hV2.mono fun n hn u hu η hη x => by rw [Set.mem_singleton_iff.1 hη]; exact hn u hu x
  have hE := R.hE_of_bounds hCs hM hΔm hV2'
  refine ⟨?_, R.hF4_of_bounds (zero_le_one.trans ((le_max_right _ _).trans hCs)) hM hΔm hint hL2 hsup,
    fun T => ?_⟩
  · intro T ε hε
    have hsup' : ∀ᶠ n in atTop, ∀ a x, Δ n a * mₑ n a x ≤ ε / (Cb + 1) := by
      rw [eventually_all]; intro a; exact hsup a _ (by positivity)
    filter_upwards [hball T, hV2, hsup'] with n hb hn hs u hu η hη a
    rw [Set.mem_singleton_iff.1 hη]
    refine norm_l2Mat_le (R.ortho n) ⟨hdm n a u, ae_of_all _ fun x => ?_⟩ hε.le
    refine ((hn u (hb (by simpa using hu)) x).2.2.1 a).trans ?_
    calc Cb * (Δ n a * mₑ n a x) ≤ Cb * (ε / (Cb + 1)) := mul_le_mul_of_nonneg_left (hs a x) hCb
      _ ≤ (Cb + 1) * (ε / (Cb + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := by field_simp
  · filter_upwards [hE, hball T] with n hn hb u hu η hη using hn u (hb hu) η hη

end L2Rep

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable (M : P3FoldModelAB q r d)

/-- The radius `ρ(ω,ε) = |ω|_∞` on `X = E × Fin 2`. -/
noncomputable def l2Rho : ℕ → E × Fin 2 → ℝ := fun _ x => ‖WithLp.ofLp x.1‖

/-- The envelopes `m_a(ω,ε) = m_{γ_a}(ω)` (`m_γ = mEnv`). -/
noncomputable def l2Env (γ : Fin q → ℝ) : ℕ → Fin q → E × Fin 2 → ℝ :=
  fun n a x => mEnv (M.h n) (γ a) (WithLp.ofLp x.1)

/-- The standard `L²(C_h)` representation with `M_a = C_*Δ_aa m_{γ_a}` and `ρ = |ω|_∞`. -/
noncomputable def l2RepEnv (Dr : ℕ → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2r : ℕ → Fin q → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ))
    (Δ : ℕ → Fin q → ℝ) (γ : Fin q → ℝ) (Cs : ℝ) : L2Rep q (P3Vec r) M.N (E × Fin 2) :=
  M.l2RepStd Dr D2r (fun n a x => Cs * (Δ n a * M.l2Env γ n a x)) l2Rho

/-- **(V2) of `lem:pc-local` for the `L²(C_h)` representation, pointwise in `ω`** (the `L²` form of
`P3PcLocalSymb`; read on all of `C_h × Fin 2` instead of at nodes): balls in `𝒰ₙ`, measurable `∂_ar` at `η₀`,
`C²` in `u` with `|∂_{u_a}r_u| ≤ C_bΔ_aa m_{γ_a}`, `|∂_{u_a}∂_{u_b}r_u| ≤ C_bΔ_aaΔ_bb m_{γ_a}m_{γ_b}` on `𝒰ₙ`. -/
def L2PcLocalSymb (R : L2Rep q (P3Vec r) M.N (E × Fin 2)) (Δ : ℕ → Fin q → ℝ) (γ : Fin q → ℝ) (Cb : ℝ)
    (𝒰 : ℕ → Set (Fin q → ℝ)) : Prop :=
  (∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) ∧
  (∀ n a u, AEStronglyMeasurable (R.dr n a u R.η₀) (R.ν n)) ∧
  ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ x,
    HasFDerivAt (fun v => R.r n v R.η₀ x) (R.Dr n u R.η₀ x) u ∧
    (∀ a, HasFDerivAt (fun v => R.Dr n v R.η₀ x (Pi.single a 1)) (R.D2r n a u R.η₀ x) u) ∧
    (∀ a, |R.Dr n u R.η₀ x (Pi.single a 1)| ≤ Cb * (Δ n a * M.l2Env γ n a x)) ∧
    (∀ a b, |R.D2r n a u R.η₀ x (Pi.single b 1)| ≤
      Cb * ((Δ n a * M.l2Env γ n a x) * (Δ n b * M.l2Env γ n b x)))

lemma measurable_l2Env (γ : Fin q → ℝ) (n : ℕ) (a : Fin q) : Measurable (M.l2Env γ n a) :=
  (continuous_mEnv (M.h n) (γ a)).measurable.comp ((WithLp.measurable_ofLp _ _).comp measurable_fst)

/-- `∫ g(ω) dνₙ = 2∫_{C_h} g` for a function of `ω` only, bounded and measurable. -/
lemma integral_csMeas_fst {h : ℝ} (hh : 0 < h) {g : (Fin d → ℝ) → ℝ} (hgm : Measurable g) {B : ℝ}
    (hgB : ∀ ω, |g ω| ≤ B) :
    ∫ x, g (WithLp.ofLp (x : E × Fin 2).1) ∂csMeas (volume.restrict (Ch h : Set E)) =
      2 * ∫ ω in gridCube (d := d) h 0, g ω := by
  have hfin : IsFiniteMeasure (volume.restrict (Ch h : Set E)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_Ch_ne_top h).lt_top⟩
  have hi : Integrable (fun ω : E => g (WithLp.ofLp ω)) (volume.restrict (Ch h : Set E)) :=
    Integrable.of_bound ((hgm.comp (WithLp.measurable_ofLp _ _)).aestronglyMeasurable) B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hgB _)
  rw [integral_csMeas hi hi, integral_add hi hi, MLEJets.PcLower.Ch_eq_preimage hh,
    MLEJets.PcLower.setIntegral_ofLp]
  ring

/-- **`LocalM` for the concrete `L²(C_h)` representation** (model of Assumptions A–B, standard factor): (V1) and
(V3) discharged (`Π ≤ C₀` from `l2RepStd_chrW_bounded`, (e2)–(e3) of `GridEnvSys`); input: (V2) pointwise
(`L2PcLocalSymb`). No `P3FoldSample`, no cells. -/
theorem l2RepEnv_localM {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    {Dr : ℕ → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {D2r : ℕ → Fin q → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {Δ : ℕ → Fin q → ℝ} {γ : Fin q → ℝ} {Cb Cs Aex : ℝ} (hCb : 0 ≤ Cb) (hCs : max Cb 1 ≤ Cs)
    (hγ : ∀ a, 0 ≤ γ a) (hΔ0 : ∀ n a, 0 ≤ Δ n a)
    (hES : ∀ a, GridEnvSys (d := d) (fun n => M.h n) (fun n => mEnv (M.h n) (γ a)) (fun n => Δ n a) Aex)
    {𝒰 : ℕ → Set (Fin q → ℝ)} (hsymb : M.L2PcLocalSymb (M.l2RepEnv Dr D2r Δ γ Cs) Δ γ Cb 𝒰) :
    (M.l2RepEnv Dr D2r Δ γ Cs).LocalM := by
  set R := M.l2RepEnv Dr D2r Δ γ Cs
  obtain ⟨C₀, hC₀, hchr⟩ := M.l2RepStd_chrW_bounded hDd hDd0 hgrid hAω hfω hfω'
  have hchr' : ∀ n x, chrW (R.φ n) x ≤ C₀ := fun n x => hchr _ _ _ _ n x
  obtain ⟨hball, hdm, hV2⟩ := hsymb
  have hΔm : ∀ n a x, 0 ≤ Δ n a * M.l2Env γ n a x := fun n a x => mul_nonneg (hΔ0 n a) (mEnv_nonneg _ _ _)
  have hmeas : ∀ n a, Measurable (fun x : E × Fin 2 => (Δ n a * M.l2Env γ n a x) ^ 2) := fun n a =>
    (measurable_const.mul (M.measurable_l2Env γ n a)).pow_const 2
  have hbdd : ∀ n a x, |(Δ n a * M.l2Env γ n a x) ^ 2| ≤ Δ n a ^ 2 := fun n a x => by
    rw [abs_of_nonneg (sq_nonneg _), mul_pow]
    have h1 := mEnv_le_one (h := M.h n) (hγ a) (WithLp.ofLp x.1)
    have h0 := mEnv_nonneg (M.h n) (γ a) (WithLp.ofLp x.1)
    have : M.l2Env γ n a x ^ 2 ≤ 1 := by
      show mEnv (M.h n) (γ a) (WithLp.ofLp x.1) ^ 2 ≤ 1; nlinarith
    nlinarith [sq_nonneg (Δ n a)]
  have hint : ∀ n a, Integrable (fun x => (Δ n a * M.l2Env γ n a x) ^ 2 * chrW (R.φ n) x) (R.ν n) :=
    fun n a => integrable_bdd_mul_chrW (R.ortho n) ⟨(hmeas n a).aestronglyMeasurable, ae_of_all _ (hbdd n a)⟩
  refine R.localM_of_bounds (mₑ := M.l2Env γ) hball hCb hCs (fun n a x => rfl) hΔm hdm hV2 hint ?_ ?_
  · choose C2 hC2 using fun a => (hES a).e2
    refine ⟨C₀ * (2 * ∑ a, C2 a), Eventually.of_forall fun n a => ?_⟩
    have hfin : IsFiniteMeasure (R.ν n) := by
      show IsFiniteMeasure (csMeas (volume.restrict (Ch (M.h n) : Set E)))
      have : IsFiniteMeasure (volume.restrict (Ch (M.h n) : Set E)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (volume_Ch_ne_top _).lt_top⟩
      unfold csMeas; infer_instance
    have hi2 : Integrable (fun x => (Δ n a * M.l2Env γ n a x) ^ 2) (R.ν n) :=
      Integrable.of_bound (hmeas n a).aestronglyMeasurable _
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hbdd n a x)
    have hfst : ∫ x, (Δ n a * M.l2Env γ n a x) ^ 2 ∂R.ν n =
        2 * (Δ n a ^ 2 * ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (γ a) ω ^ 2) := by
      have := integral_csMeas_fst (d := d) (M.hh n)
        (g := fun ω => (Δ n a * mEnv (M.h n) (γ a) ω) ^ 2)
        ((measurable_const.mul (continuous_mEnv (M.h n) (γ a)).measurable).pow_const 2) (B := Δ n a ^ 2)
        (fun ω => by
          rw [abs_of_nonneg (sq_nonneg _), mul_pow]
          have h1 := mEnv_le_one (h := M.h n) (hγ a) ω
          have h0 := mEnv_nonneg (M.h n) (γ a) ω
          nlinarith [sq_nonneg (Δ n a), mul_le_mul h1 h1 h0 zero_le_one])
      rw [show (fun x : E × Fin 2 => (Δ n a * M.l2Env γ n a x) ^ 2) =
        fun x => (fun ω => (Δ n a * mEnv (M.h n) (γ a) ω) ^ 2) (WithLp.ofLp x.1) from rfl]
      refine this.trans ?_
      simp_rw [mul_pow]; rw [integral_const_mul]
    calc ∫ x, (Δ n a * M.l2Env γ n a x) ^ 2 * chrW (R.φ n) x ∂R.ν n
        ≤ ∫ x, C₀ * (Δ n a * M.l2Env γ n a x) ^ 2 ∂R.ν n :=
          integral_mono (hint n a) (hi2.const_mul C₀) fun x => by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hchr' n x) (sq_nonneg _)
      _ = C₀ * (2 * (Δ n a ^ 2 * ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (γ a) ω ^ 2)) := by
          rw [integral_const_mul, hfst]
      _ ≤ C₀ * (2 * ∑ b, C2 b) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le_two) hC₀
          refine (hC2 a n).trans ?_
          exact Finset.single_le_sum (f := C2) (fun b _ => le_trans (by
            exact mul_nonneg (sq_nonneg _) (setIntegral_nonneg (measurableSet_Icc) fun ω _ => sq_nonneg _))
            (hC2 b n)) (Finset.mem_univ a)
  · intro a ε hε
    filter_upwards [(hES a).e3b ε hε] with n hn x using hn _

end P3FoldModelAB

end MLEJets.Bridge

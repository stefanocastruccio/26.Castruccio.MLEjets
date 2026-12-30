import MLEJets.Bridge.NuisPt_58a
import MLEJets.Bridge.GridCentNuisN2_50m

/-!
# `lem:pc-nuis`: clauses (i), (iii) and the pointwise part of (ii) for the folded representation (58a)
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.Partials19b
open scoped Matrix.Norms.L2Operator

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `‖Gw‖ ≤ B‖w‖` for `w ∈ V`: `σ(G) = ‖GΠ‖ ≤ sup|g|`. -/
lemma sigma_le_58a {X : Type*} [MeasurableSpace X] {ν : Measure X} {k : ℕ} {φ : Fin k → X → ℝ} (hφ : L2Ortho ν φ)
    {g : X → ℝ} {B : ℝ} (hg : BddSymb ν g B) (c : Fin k → ℝ) :
    ∫ x, (g x * lin φ c x) ^ 2 ∂ν ≤ B ^ 2 * ∑ i, c i ^ 2 := by
  have hl := memLp_lin hφ c
  rw [← integral_lin_sq hφ c, ← integral_const_mul]
  refine integral_mono_ae ((memLp_symb_mul hφ hg hl).integrable_sq) (hl.integrable_sq.const_mul _) (hg.bound.mono fun x hx => ?_)
  simp only [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs (g x)]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2

/-- `σ(g) ≤ B`: `‖gΠ‖ ≤ B` on `V = span(φ)`, the paper's restricted norm. -/
def SigLe_58a {X : Type*} [MeasurableSpace X] {k : ℕ} (ν : Measure X) (φ : Fin k → X → ℝ) (g : X → ℝ) (B : ℝ) : Prop :=
  ∀ c : Fin k → ℝ, ∫ x, (g x * lin φ c x) ^ 2 ∂ν ≤ B ^ 2 * ∑ i, c i ^ 2

variable {N : ℕ → ℕ} {h : ℕ → ℝ} {m : ∀ n, Fin (N n) → (Fin d → ℤ)}
  {ℓ : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ} {S : ℕ → Set (Fin q → ℝ)} {H H' : Set (P3Vec r)} {η₀ : P3Vec r}
  {g : Fin q → ℝ} {k : Fin q → ℕ} {γ' : ℝ} {δ : ℕ → Fin q → ℝ} {A : ℝ} {φ₀ : P3Vec r → (Fin d → ℝ) → ℝ} {c C s : ℝ}

namespace NuisSeq_58a

variable (T : NuisSeq_58a N h m ℓ S H H' η₀ g k γ' δ A φ₀ c C s)

include T

theorem rat_meas {η₁ : P3Vec r} (hη₁ : η₁ ∈ H') {n : ℕ} {u : Fin q → ℝ} (hu : u ∈ S n) {e : P3Vec r} (he : e ∈ H') :
    Measurable (fun x : E × Fin 2 => rat_58a (ℓ n) (h n) (foldSum (h n) (φ₀ η₁) (WithLp.ofLp x.1)) (WithLp.ofLp x.1) u e) := by
  have h1 : Measurable (fun x : E × Fin 2 => WithLp.ofLp x.1) := (WithLp.measurable_ofLp _ _).comp measurable_fst
  exact (((measurable_foldSum (T.dens n u hu e he).1 (h n)).comp h1).div
    ((measurable_foldSum (T.foldDens_base n hη₁).measurable (h n)).comp h1)).sub_const 1

/-- `∂_{u_a}r` is measurable in `ω` (a limit of difference quotients). -/
theorem dr_meas {η₁ : P3Vec r} (hη₁ : η₁ ∈ H') {n : ℕ} {u : Fin q → ℝ} (hu : u ∈ S n) {e : P3Vec r} (he : e ∈ H')
    (hd : ∀ ω : Fin d → ℝ, DifferentiableAt ℝ (fun v => rat_58a (ℓ n) (h n) (foldSum (h n) (φ₀ η₁) ω) ω v e) u) (a : Fin q) :
    Measurable (fun x : E × Fin 2 => fderiv ℝ (fun v => rat_58a (ℓ n) (h n) (foldSum (h n) (φ₀ η₁) (WithLp.ofLp x.1)) (WithLp.ofLp x.1) v e) u
      (Pi.single a 1)) := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 (T.stage n).S_open u hu
  set t : ℕ → ℝ := fun i => ρ / 2 / ((i : ℝ) + 1)
  have ht0 : ∀ i, 0 < t i := fun i => by positivity
  have htρ : ∀ i, t i < ρ := fun i => by
    have h1 : t i ≤ ρ / 2 := div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i])
    linarith
  have ht : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hmem : ∀ i, u + t i • (Pi.single a (1 : ℝ) : Fin q → ℝ) ∈ S n := fun i => hsub (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht0 i).le, Pi.norm_single, norm_one, mul_one]
    exact htρ i)
  refine measurable_of_tendsto_metrizable (f := fun i (x : E × Fin 2) => (t i)⁻¹ •
    (rat_58a (ℓ n) (h n) (foldSum (h n) (φ₀ η₁) (WithLp.ofLp x.1)) (WithLp.ofLp x.1) (u + t i • Pi.single a 1) e -
      rat_58a (ℓ n) (h n) (foldSum (h n) (φ₀ η₁) (WithLp.ofLp x.1)) (WithLp.ofLp x.1) u e))
    (fun i => ((T.rat_meas hη₁ (hmem i) he).sub (T.rat_meas hη₁ hu he)).const_mul (t i)⁻¹) ?_
  rw [tendsto_pi_nhds]
  intro x
  have h1 := (hd (WithLp.ofLp x.1)).hasFDerivAt.hasLineDerivAt (Pi.single a (1 : ℝ) : Fin q → ℝ)
  have h2 := HasDerivAt.tendsto_slope_zero h1
  have h3 : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun i => (ht0 i).ne'⟩
  refine (h2.comp h3).congr fun i => ?_
  simp only [Function.comp, zero_add, zero_smul, add_zero]

/-- `∂_ηr_{u,η}(x)`. -/
def Leta {η₁ : P3Vec r} (hη₁ : η₁ ∈ H') (C₁ : ℝ) : ℕ → (Fin q → ℝ) → P3Vec r → E × Fin 2 → P3Vec r →L[ℝ] ℝ :=
  fun n u η x => fderiv ℝ (fun e' => (T.nuisRep_58a hη₁ C₁).r n u e' x) η

/-- The envelopes tend to `0` uniformly ((e3) of the envelope system). -/
theorem env_small {Aex : ℝ} (hES : ∀ a, GridEnvSys (d := d) h (fun n => envM_58a (h n) g k a) (fun n => δ n a) Aex) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a (ω : Fin d → ℝ), δ n a * envM_58a (h n) g k a ω ≤ ε :=
  eventually_all.2 fun a => (hES a).e3b ε hε

set_option maxHeartbeats 1600000 in
/-- **Clause (i).** `K ⊆ H'` bounded (compact), `𝒰ₙ` sets on which `lem:pc-symb`(a)/(b) applies at `η₀`. -/
theorem clause_i {C₀ κ D₀ : ℝ} (hC₀ : 0 ≤ C₀) (hκ : 0 ≤ κ) (hD₀ : 0 ≤ D₀) {K : Set (P3Vec r)} (hKH' : K ⊆ H') (hKD : ∀ e ∈ K, ‖e - η₀‖ ≤ D₀)
    {𝒰 : ℕ → Set (Fin q → ℝ)} (hU : NearSets_58a h ℓ S η₀ φ₀ c C s C₀ κ 𝒰) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => envM_58a (h n) g k a) (fun n => δ n a) Aex) :
    ∃ Cb : ℝ, 1 ≤ Cb ∧ ∀ C₁, Cb ≤ C₁ →
      let R := T.nuisRep_58a (T.stage 0).η0_mem' C₁
      -- `1 + r ∈ [c,C]`
      (∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ e ∈ K, ∀ x, Cb⁻¹ ≤ 1 + R.r n u e x ∧ 1 + R.r n u e x ≤ Cb) ∧
      -- (F1)
      (R.SpecOn 𝒰 K Cb⁻¹ Cb ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ e ∈ K, SigLe_58a (R.ν n) (R.φ n) (R.r n u e) Cb) ∧
      -- `|∂_{u_a}r| ≤ M_a`
      (∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ e ∈ K, ∀ x, HasFDerivAt (fun v => R.r n v e x) (R.Dr n u e x) u ∧
        ∀ a, |R.dr n a u e x| ≤ R.M n a x) ∧
      -- (F2)
      ((∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ e ∈ K, ∀ a, SigLe_58a (R.ν n) (R.φ n) (R.dr n a u e) ε) ∧
        ((∀ t : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) t ⊆ 𝒰 n) → R.HF2 K)) ∧
      -- first-order bounds of (N)
      (∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ e ∈ K, ∀ x,
        HasFDerivAt (fun e' => R.r n u e' x) (T.Leta (T.stage 0).η0_mem' C₁ n u e x) e ∧
        ‖T.Leta (T.stage 0).η0_mem' C₁ n u e x‖ ≤ Cb * wN γ' (R.ρ n x) ∧
        ∃ Lm : (Fin q → ℝ) →L[ℝ] P3Vec r →L[ℝ] ℝ, HasFDerivAt (fun v => T.Leta (T.stage 0).η0_mem' C₁ n v e x) Lm u ∧
          ∀ a, ‖Lm (Pi.single a 1)‖ ≤ R.M n a x * wN γ' (R.ρ n x)) := by
  obtain ⟨Cb, hCb, hP⟩ := NuisSeq_58a.ptBounds (q := q) (r := r) (d := d) T.c_pos T.C_nonneg T.s_gt (T.stage 0).A_nonneg hC₀ hκ hD₀
  have hev := hP T 𝒰 hU
  have hCb0 : 0 < Cb := by linarith
  have h0 : ‖η₀ - η₀‖ ≤ D₀ := by simpa using hD₀
  refine ⟨Cb, hCb, fun C₁ hC₁ => ?_⟩
  intro R
  have hη := (T.stage 0).η0_mem'
  have hMn : ∀ n a (ω : Fin d → ℝ), 0 ≤ δ n a * envM_58a (h n) g k a ω := fun n a ω =>
    mul_nonneg ((T.stage n).δ_nonneg a) (envM_nonneg_58a _ _ _ _ _)
  have hUS : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, u ∈ S n := by
    obtain ⟨ε, -, he⟩ := hU; exact he.mono fun n hn u hu => (hn u hu).1
  have hrange : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ e ∈ K, ∀ x, Cb⁻¹ ≤ 1 + R.r n u e x ∧ 1 + R.r n u e x ≤ Cb :=
    hev.mono fun n hn u hu e he x => (hn u hu e (hKH' he) (hKD e he) η₀ hη h0 (WithLp.ofLp x.1)).range
  have hbdd : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ e ∈ K, BddSymb (R.ν n) (R.r n u e) Cb := by
    filter_upwards [hrange, hUS] with n hn hS u hu e he
    refine ⟨(T.rat_meas hη (hS u hu) (hKH' he)).aestronglyMeasurable, ae_of_all _ fun x => ?_⟩
    obtain ⟨h1, h2⟩ := hn u hu e he x
    have h3 := inv_pos.2 hCb0
    rw [abs_le]; constructor <;> linarith
  have hdr : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ e ∈ K, ∀ x, HasFDerivAt (fun v => R.r n v e x) (R.Dr n u e x) u ∧
      ∀ a, |R.dr n a u e x| ≤ Cb * (δ n a * envM_58a (h n) g k a (WithLp.ofLp x.1)) :=
    hev.mono fun n hn u hu e he x =>
      ⟨(hn u hu e (hKH' he) (hKD e he) η₀ hη h0 (WithLp.ofLp x.1)).du, (hn u hu e (hKH' he) (hKD e he) η₀ hη h0 (WithLp.ofLp x.1)).du_le⟩
  have hdrb : ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ e ∈ K, ∀ a, BddSymb (R.ν n) (R.dr n a u e) ε := fun ε hε => by
    filter_upwards [hev, hUS, T.env_small hES (div_pos hε hCb0)] with n hn hS hen u hu e he a
    have hp := fun ω => hn u hu e (hKH' he) (hKD e he) η₀ hη h0 ω
    refine ⟨(T.dr_meas hη (hS u hu) (hKH' he) (fun ω => (hp ω).du.differentiableAt) a).aestronglyMeasurable, ae_of_all _ fun x => ?_⟩
    calc _ ≤ Cb * (δ n a * envM_58a (h n) g k a (WithLp.ofLp x.1)) := (hp (WithLp.ofLp x.1)).du_le a
      _ ≤ Cb * (ε / Cb) := mul_le_mul_of_nonneg_left (hen a _) hCb0.le
      _ = ε := by field_simp
  refine ⟨hrange, ⟨?_, ?_⟩, ?_, ⟨fun ε hε => ?_, fun hball => ?_⟩, ?_⟩
  · filter_upwards [hrange, hbdd] with n hn hb u hu e he i
    exact R.eigen_of_range (hb u hu e he) (ae_of_all _ (hn u hu e he)) i
  · filter_upwards [hbdd] with n hb u hu e he c'
    exact sigma_le_58a (R.ortho n) (hb u hu e he) c'
  · filter_upwards [hdr] with n hn u hu e he x
    exact ⟨(hn u hu e he x).1, fun a => ((hn u hu e he x).2 a).trans (mul_le_mul_of_nonneg_right hC₁ (hMn n a _))⟩
  · filter_upwards [hdrb ε hε] with n hb u hu e he a c'
    exact sigma_le_58a (R.ortho n) (hb u hu e he a) c'
  · intro t ε hε
    filter_upwards [hball t, hdrb ε hε] with n hn hb u hu e he a
    exact norm_l2Mat_le (R.ortho n) (hb u (hn (by simpa using hu)) e he a) hε.le
  · filter_upwards [hev] with n hn u hu e he x
    have hp := hn u hu e (hKH' he) (hKD e he) η₀ hη h0 (WithLp.ofLp x.1)
    have hw : wN γ' (R.ρ n x) = mEnv (h n) γ' (WithLp.ofLp x.1) := wN_l2RhoD γ' h n x
    obtain ⟨Lm, h1, h2⟩ := hp.mixed
    rw [hw]
    refine ⟨hp.dn, hp.dn_le, Lm, h1, fun a => (h2 a).trans ?_⟩
    calc Cb * (δ n a * envM_58a (h n) g k a (WithLp.ofLp x.1) * mEnv (h n) γ' (WithLp.ofLp x.1))
        ≤ C₁ * (δ n a * envM_58a (h n) g k a (WithLp.ofLp x.1) * mEnv (h n) γ' (WithLp.ofLp x.1)) :=
          mul_le_mul_of_nonneg_right hC₁ (mul_nonneg (hMn n a _) (mEnv_nonneg _ _ _))
      _ = _ := by show _ = C₁ * (δ n a * envM_58a (h n) g k a (WithLp.ofLp x.1)) * _; ring

set_option maxHeartbeats 1600000 in
/-- **Clause (iii).** `K ⊆ H` convex (any), `|∂²_ηlog f| ≤ Aw_{γ'}`: (E), with joint `C²` in `(u,η)` within `𝒰ₙ × K`, and (N). -/
theorem clause_iii (h5 : ∀ n, NuisSecond_58a (ℓ n) (S n) H' γ' A) {C₀ κ D₀ : ℝ} (hC₀ : 0 ≤ C₀) (hκ : 0 ≤ κ) (hD₀ : 0 ≤ D₀)
    {K : Set (P3Vec r)} (hKc : Convex ℝ K) (hKH : K ⊆ H) (hKD : ∀ e ∈ K, ‖e - η₀‖ ≤ D₀)
    {𝒰 : ℕ → Set (Fin q → ℝ)} (hU : NearSets_58a h ℓ S η₀ φ₀ c C s C₀ κ 𝒰) :
    ∃ Cb : ℝ, 1 ≤ Cb ∧ ∀ C₁, Cb ≤ C₁ →
      let R := T.nuisRep_58a (T.stage 0).η0_mem' C₁
      let Lη := T.Leta (T.stage 0).η0_mem' C₁
      -- (E)
      (R.HE 𝒰 K ∧ ∀ᶠ n in atTop, ∀ x, ContDiffOn ℝ 2 (fun z : (Fin q → ℝ) × P3Vec r => R.r n z.1 z.2 x) (𝒰 n ×ˢ K)) ∧
      -- (N): `|∂_ηr| ≤ Cw'`, `|∂_{u_a}∂_ηr| ≤ M_aw'`, `|∂²_ηr| ≤ Cw'`
      (∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ e ∈ K, ∀ x, ‖Lη n u e x‖ ≤ Cb * wN γ' (R.ρ n x)) ∧
      R.HNmixOn (wN γ') 𝒰 K Lη ∧ R.HN2on (wN γ') 𝒰 K Lη := by
  obtain ⟨Cb, hCb, hP⟩ := NuisSeq_58a.ptBounds (q := q) (r := r) (d := d) T.c_pos T.C_nonneg T.s_gt (T.stage 0).A_nonneg hC₀ hκ hD₀
  have hev := hP T 𝒰 hU
  have hCb0 : 0 < Cb := by linarith
  have h0 : ‖η₀ - η₀‖ ≤ D₀ := by simpa using hD₀
  have hKH' : K ⊆ H' := hKH.trans (T.stage 0).H_sub
  refine ⟨Cb, hCb, fun C₁ hC₁ => ?_⟩
  intro R Lη
  have hη := (T.stage 0).η0_mem'
  have hMn : ∀ n a (ω : Fin d → ℝ), 0 ≤ δ n a * envM_58a (h n) g k a ω := fun n a ω =>
    mul_nonneg ((T.stage n).δ_nonneg a) (envM_nonneg_58a _ _ _ _ _)
  have hUS : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, u ∈ S n := by
    obtain ⟨ε, -, he⟩ := hU; exact he.mono fun n hn u hu => (hn u hu).1
  have hw : ∀ n x, wN γ' (R.ρ n x) = mEnv (h n) γ' (WithLp.ofLp x.1) := fun n x => wN_l2RhoD γ' h n x
  have hsq : Cb ≤ C₁ * C₁ := hC₁.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨Cb, ?_⟩⟩
  · filter_upwards [hev] with n hn u hu e he x
    have hp := hn u hu e (hKH' he) (hKD e he) η₀ hη h0 (WithLp.ofLp x.1)
    refine ⟨hp.du, fun a => (hp.uu (hKH he) a).1, fun a => (hp.du_le a).trans (mul_le_mul_of_nonneg_right hC₁ (hMn n a _)),
      fun a b => ((hp.uu (hKH he) a).2 b).trans ?_⟩
    refine (mul_le_mul_of_nonneg_right hsq (mul_nonneg (hMn n a _) (hMn n b _))).trans (le_of_eq ?_)
    show _ = C₁ * _ * (C₁ * _)
    ring
  · filter_upwards [hev, hUS] with n hn hS x z hz
    have hp := hn z.1 hz.1 z.2 (hKH' hz.2) (hKD _ hz.2) η₀ hη h0 (WithLp.ofLp x.1)
    exact (hp.second (h5 n) K hKc hKH hz.2).1.mono fun y hy => ⟨hS _ hy.1, hy.2⟩
  · filter_upwards [hev] with n hn u hu e he x
    rw [hw]; exact (hn u hu e (hKH' he) (hKD e he) η₀ hη h0 (WithLp.ofLp x.1)).dn_le
  · filter_upwards [hev] with n hn u hu e he x
    have hp := hn u hu e (hKH' he) (hKD e he) η₀ hη h0 (WithLp.ofLp x.1)
    obtain ⟨Lm, h1, h2⟩ := hp.mixed
    refine ⟨hp.dn.hasFDerivWithinAt, Lm, h1.hasFDerivWithinAt, fun a => (h2 a).trans ?_⟩
    rw [hw]
    calc Cb * (δ n a * envM_58a (h n) g k a (WithLp.ofLp x.1) * mEnv (h n) γ' (WithLp.ofLp x.1))
        ≤ C₁ * (δ n a * envM_58a (h n) g k a (WithLp.ofLp x.1) * mEnv (h n) γ' (WithLp.ofLp x.1)) :=
          mul_le_mul_of_nonneg_right hC₁ (mul_nonneg (hMn n a _) (mEnv_nonneg _ _ _))
      _ = _ := by show _ = C₁ * (δ n a * envM_58a (h n) g k a (WithLp.ofLp x.1)) * _; ring
  · filter_upwards [hev] with n hn u hu e he x
    rw [hw]
    exact ((hn u hu e (hKH' he) (hKD e he) η₀ hη h0 (WithLp.ofLp x.1)).second (h5 n) K hKc hKH he).2

set_option maxHeartbeats 1600000 in
/-- **Clause (ii), pointwise part**: at every base point `(ϑ₀,η₁)`, `η₁ ∈ H`, on balls: (F2) and (E); one constant and one
first `n` for all `η₁`. -/
theorem clause_ii_pt {C₀ κ D₀ : ℝ} (hC₀ : 0 ≤ C₀) (hκ : 0 ≤ κ) (hD₀ : 0 ≤ D₀) (hHD : ∀ e ∈ H, ‖e - η₀‖ ≤ D₀)
    (hball : ∀ t : ℝ, NearSets_58a h ℓ S η₀ φ₀ c C s C₀ κ (fun _ => Metric.closedBall 0 t)) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => envM_58a (h n) g k a) (fun n => δ n a) Aex) :
    ∃ Cb : ℝ, 1 ≤ Cb ∧ ∀ C₁, Cb ≤ C₁ →
      (∀ t ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ η₁, ∀ hη₁ : η₁ ∈ H, ∀ u : Fin q → ℝ, ‖u‖ ≤ t → ∀ a,
        SigLe_58a ((T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).ν n) ((T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).φ n)
          ((T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).dr n a u η₁) ε) ∧
      (∀ t : ℝ, ∀ᶠ n in atTop, ∀ η₁, ∀ hη₁ : η₁ ∈ H, ∀ u : Fin q → ℝ, ‖u‖ ≤ t → (T.nuisRep_58a ((T.stage 0).H_sub hη₁) C₁).Ept n u η₁) := by
  obtain ⟨Cb, hCb, hP⟩ := NuisSeq_58a.ptBounds (q := q) (r := r) (d := d) T.c_pos T.C_nonneg T.s_gt (T.stage 0).A_nonneg hC₀ hκ hD₀
  have hCb0 : 0 < Cb := by linarith
  have hHH' := (T.stage 0).H_sub
  have hMn : ∀ n a (ω : Fin d → ℝ), 0 ≤ δ n a * envM_58a (h n) g k a ω := fun n a ω =>
    mul_nonneg ((T.stage n).δ_nonneg a) (envM_nonneg_58a _ _ _ _ _)
  refine ⟨Cb, hCb, fun C₁ hC₁ => ⟨fun t ε hε => ?_, fun t => ?_⟩⟩
  · obtain ⟨ε', -, hS⟩ := hball t
    filter_upwards [hP T _ (hball t), hS, T.env_small hES (div_pos hε hCb0)] with n hn hS hen η₁ hη₁ u hu a c'
    have hu' : u ∈ Metric.closedBall (0 : Fin q → ℝ) t := by simpa using hu
    have hp := fun ω => hn u hu' η₁ (hHH' hη₁) (hHD _ hη₁) η₁ (hHH' hη₁) (hHD _ hη₁) ω
    refine sigma_le_58a ((T.nuisRep_58a (hHH' hη₁) C₁).ortho n)
      ⟨(T.dr_meas (hHH' hη₁) (hS u hu').1 (hHH' hη₁) (fun ω => (hp ω).du.differentiableAt) a).aestronglyMeasurable, ae_of_all _ fun x => ?_⟩ c'
    calc _ ≤ Cb * (δ n a * envM_58a (h n) g k a (WithLp.ofLp x.1)) := (hp (WithLp.ofLp x.1)).du_le a
      _ ≤ Cb * (ε / Cb) := mul_le_mul_of_nonneg_left (hen a _) hCb0.le
      _ = ε := by field_simp
  · have hsq : Cb ≤ C₁ * C₁ := hC₁.trans (le_mul_of_one_le_left (by linarith) (by linarith))
    filter_upwards [hP T _ (hball t)] with n hn η₁ hη₁ u hu x
    have hp := hn u (by simpa using hu) η₁ (hHH' hη₁) (hHD _ hη₁) η₁ (hHH' hη₁) (hHD _ hη₁) (WithLp.ofLp x.1)
    refine ⟨hp.du, fun a => (hp.uu hη₁ a).1, fun a => (hp.du_le a).trans (mul_le_mul_of_nonneg_right hC₁ (hMn n a _)),
      fun a b => ((hp.uu hη₁ a).2 b).trans ?_⟩
    refine (mul_le_mul_of_nonneg_right hsq (mul_nonneg (hMn n a _) (hMn n b _))).trans (le_of_eq ?_)
    show _ = C₁ * _ * (C₁ * _)
    ring

/-- The representation is that of the grid data: `W⁻¹Σ_h(ϑ(u),η)W⁻ᵀ = I + E_{u,η}`, `WWᵀ = Σ_h(ϑ₀,η₁)`. -/
theorem whitens {η₁ : P3Vec r} (hη₁ : η₁ ∈ H') (C₁ : ℝ) {n : ℕ} {u : Fin q → ℝ} {e : P3Vec r}
    (hfd : FoldDens (h n) (fun ξ => Real.exp (ℓ n u e ξ))) :
    IsUnit (T.fac n hη₁).det ∧ T.fac n hη₁ * (T.fac n hη₁)ᵀ = gridSig_56a h m (φ₀ η₁) n ∧
      (T.fac n hη₁)⁻¹ * gridSig_56a h m (fun ξ => Real.exp (ℓ n u e ξ)) n * ((T.fac n hη₁)⁻¹)ᵀ = 1 + (T.nuisRep_58a hη₁ C₁).Eη n u e := by
  have hsp : ∀ f : (Fin d → ℝ) → ℝ, FoldDens (h n) f → gridSig_56a h m f n = specCov (volume.restrict (Ch (h n))) (pts h m n) (foldE (h n) f) :=
    fun f hf => by rw [← specCov_indicator_Ch]; exact specCov_grid_fold (T.stage n).h_pos (m n) hf
  refine ⟨T.fac_unit n hη₁, ?_, ?_⟩
  · rw [hsp _ (T.foldDens_base n hη₁)]; exact T.fac_mul n hη₁
  · rw [hsp _ hfd]
    exact whiten_csBasis (fun ω => T.fold_pos n hη₁ _) (T.foldE_meas (T.foldDens_base n hη₁)) (T.foldDens_base n hη₁).integrableOn_foldE _ _
      (T.fac_unit n hη₁) (T.fac_mul n hη₁) hfd.integrableOn_foldE

end NuisSeq_58a

end MLEJets.Bridge

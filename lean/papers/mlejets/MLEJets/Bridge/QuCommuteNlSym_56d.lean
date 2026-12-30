import MLEJets.Bridge.QuCommutePaper_55g
import MLEJets.NlBetaQuOrders

/-!
# `prop:qucommute` without measurement error, first part

Paper: `supp/part1.tex`, `lem:qucommute`, `prop:qucommute`. The data have no noise and the locations are distinct:
`Σ = Σ[f₀]`, `trN(g,h) = ½tr(Σ⁻¹Σ[gf₀]Σ⁻¹Σ[hf₀])`, and `μ_T` has the density `k_Tf₀ = gramDens`.

* **`trN_decouple_56d`** (`lem:qucommute`): `(trN(g,h) − ½∫gh dμ_T)² ≤ (½∫g²dμ_T − trN(g,g))(½∫h²dμ_T − trN(h,h))`;
* `NlBetaFamily.densB_56d`: `k_Tf₀ ≤ C₀` and `k_Tf₀ ≤ CN^{2β₀}(1+|ω|)^{-2β₀}`, `N = n^{1/d}`, on designs with points
  `c_sn^{-1/d}` apart (`gd-lem:christ`(1), `lem:tr-sigma`(d));
* `sq_int_56d`, `cross_int_56d`: `∫s_b²dμ_T ≤ C wt_b`, `|∫s_Js_bdμ_T| ≤ C wt_b^{1/2}` (generated from the proofs of 55g, which use
  the density of the spectral measure only through those two bounds).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Module
open scoped ENNReal MatrixOrder

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section Sym

variable {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) (f0 : EuclideanSpace ℝ (Fin d) → ℝ)

/-- `trN(g,h) = ½tr(Σ⁻¹Σ[gf₀]Σ⁻¹Σ[hf₀])`, `Σ = Σ[f₀]` (no noise): the information between the score symbols `g`, `h`. -/
def trN_56d (g h : E → ℝ) : ℝ :=
  ((specCov volume x f0)⁻¹ * specCov volume x (fun ω => g ω * f0 ω) * (specCov volume x f0)⁻¹ *
    specCov volume x (fun ω => h ω * f0 ω)).trace / 2

lemma trN_symm_56d (g h : E → ℝ) : trN_56d x f0 g h = trN_56d x f0 h g := by
  unfold trN_56d
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

/-- `trN(g + th, g + th) = trN(g,g) + 2t trN(g,h) + t² trN(h,h)`. -/
lemma trN_expand_56d {f0 : E → ℝ} (hpos : ∀ ω, 0 < f0 ω) (hfm : Measurable f0) (hfi : Integrable f0) {g h : E → ℝ}
    (hg : Measurable g) (hg2 : Integrable fun ω => g ω ^ 2 * f0 ω) (hh : Measurable h)
    (hh2 : Integrable fun ω => h ω ^ 2 * f0 ω) (t : ℝ) :
    trN_56d x f0 (fun ω => g ω + t * h ω) (fun ω => g ω + t * h ω) =
      trN_56d x f0 g g + 2 * t * trN_56d x f0 g h + t ^ 2 * trN_56d x f0 h h := by
  have hs := trN_symm_56d x f0 h g
  have e : specCov volume x (fun ω => (g ω + t * h ω) * f0 ω) =
      specCov volume x (fun ω => g ω * f0 ω) + t • specCov volume x (fun ω => h ω * f0 ω) := by
    rw [← specCov_add_smul_55g x (sf_integrable_55g hpos hfm hfi hg hg2) (sf_integrable_55g hpos hfm hfi hh hh2)]
    congr 1; funext ω; ring
  simp only [trN_56d] at hs ⊢
  rw [e]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
  linear_combination t * hs

/-- **`trN(g,g) ≤ ½∫g²dμ_T`** (`gd-lem:bessel`(b)). -/
theorem trN_self_le_56d {f0 : E → ℝ} (hpos : ∀ ω, 0 < f0 ω) (hfm : Measurable f0) (hfi : Integrable f0)
    {g : E → ℝ} (hg : Measurable g) (hg2 : Integrable fun ω => g ω ^ 2 * f0 ω) :
    trN_56d x f0 g g ≤ (∫ ω, g ω ^ 2 * gramDens volume x f0 ω) / 2 := by
  have h := info_le_half_integral_gramDens (μ := volume) x (fun ω => (hpos ω).le) hfi
    (sf_integrable_55g hpos hfm hfi hg hg2) hg2
  unfold trN_56d
  linarith

lemma sq_dens_integrable_56d {f0 : E → ℝ} (hpos : ∀ ω, 0 < f0 ω) (hfm : Measurable f0) (hfi : Integrable f0)
    {g : E → ℝ} (hg : Measurable g) (hg2 : Integrable fun ω => g ω ^ 2 * f0 ω) :
    Integrable fun ω => g ω ^ 2 * gramDens volume x f0 ω := integrable_mul_gramDens x hfm hg2

lemma mul_dens_integrable_56d {f0 : E → ℝ} (hpos : ∀ ω, 0 < f0 ω) (hfm : Measurable f0) (hfi : Integrable f0)
    {g h : E → ℝ} (hg : Measurable g) (hg2 : Integrable fun ω => g ω ^ 2 * f0 ω)
    (hh : Measurable h) (hh2 : Integrable fun ω => h ω ^ 2 * f0 ω) :
    Integrable fun ω => g ω * h ω * gramDens volume x f0 ω := by
  refine integrable_mul_gramDens (g := fun ω => g ω * h ω) x hfm ((hg2.add hh2).mono' ((hg.mul hh).mul hfm).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_))
  have := (hpos ω).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg this, Pi.add_apply, ← add_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ this
  nlinarith [sq_abs (g ω), sq_abs (h ω), sq_nonneg (|g ω| - |h ω|), abs_nonneg (g ω), abs_nonneg (h ω)]

/-- **`lem:qucommute`** in trace form: Cauchy–Schwarz for the defect `½∫g²dμ − trN(g,g)`. -/
theorem trN_decouple_56d {f0 : E → ℝ} (hpos : ∀ ω, 0 < f0 ω) (hfm : Measurable f0) (hfi : Integrable f0)
    {g h : E → ℝ} (hg : Measurable g) (hg2 : Integrable fun ω => g ω ^ 2 * f0 ω)
    (hh : Measurable h) (hh2 : Integrable fun ω => h ω ^ 2 * f0 ω) :
    (trN_56d x f0 g h - (∫ ω, g ω * h ω * gramDens volume x f0 ω) / 2) ^ 2 ≤
      ((∫ ω, g ω ^ 2 * gramDens volume x f0 ω) / 2 - trN_56d x f0 g g) *
        ((∫ ω, h ω ^ 2 * gramDens volume x f0 ω) / 2 - trN_56d x f0 h h) := by
  set k := gramDens volume x f0
  have i1 := sq_dens_integrable_56d x hpos hfm hfi hg hg2
  have i2 := sq_dens_integrable_56d x hpos hfm hfi hh hh2
  have i3 := mul_dens_integrable_56d x hpos hfm hfi hg hg2 hh hh2
  have key : ∀ t : ℝ, 0 ≤ ((∫ ω, h ω ^ 2 * k ω) / 2 - trN_56d x f0 h h) * (t * t) +
      (2 * ((∫ ω, g ω * h ω * k ω) / 2 - trN_56d x f0 g h)) * t +
      ((∫ ω, g ω ^ 2 * k ω) / 2 - trN_56d x f0 g g) := fun t => by
    have hm : Measurable fun ω => g ω + t * h ω := hg.add (hh.const_mul t)
    have hs2 : Integrable fun ω => (g ω + t * h ω) ^ 2 * f0 ω := by
      refine ((hg2.const_mul 2).add (hh2.const_mul (2 * t ^ 2))).mono'
        ((hm.pow_const 2).mul hfm).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hpos ω).le), Pi.add_apply]
      have : (g ω + t * h ω) ^ 2 ≤ 2 * g ω ^ 2 + 2 * t ^ 2 * h ω ^ 2 := by nlinarith [sq_nonneg (g ω - t * h ω)]
      calc _ ≤ (2 * g ω ^ 2 + 2 * t ^ 2 * h ω ^ 2) * f0 ω := mul_le_mul_of_nonneg_right this (hpos ω).le
        _ = _ := by ring
    have h1 := trN_self_le_56d x hpos hfm hfi hm hs2
    rw [trN_expand_56d x hpos hfm hfi hg hg2 hh hh2 t] at h1
    have e : ∫ ω, (g ω + t * h ω) ^ 2 * k ω =
        (∫ ω, g ω ^ 2 * k ω) + 2 * t * (∫ ω, g ω * h ω * k ω) + t ^ 2 * ∫ ω, h ω ^ 2 * k ω := by
      have j3 : Integrable fun ω => 2 * t * (g ω * h ω * k ω) := i3.const_mul _
      have j2 : Integrable fun ω => t ^ 2 * (h ω ^ 2 * k ω) := i2.const_mul _
      have j12 : Integrable fun ω => g ω ^ 2 * k ω + 2 * t * (g ω * h ω * k ω) := i1.add j3
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 j3, ← integral_add j12 j2]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      ring
    change _ ≤ (∫ ω, (g ω + t * h ω) ^ 2 * k ω) / 2 at h1
    rw [e] at h1
    nlinarith
  have hD := discrim_le_zero key
  unfold discrim at hD
  nlinarith

end Sym

end MLEJets.Bridge

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.R1 MLEJets.Bridge Module
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The sampling frequency `n^{1/d}`. -/
def Nq_56d (d : ℕ) (K : ℕ → ℕ) (n : ℕ) : ℝ := (K n : ℝ) ^ (1 / (d : ℝ))

lemma Nq_one_le_56d (K : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ K n) : 1 ≤ Nq_56d d K n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by positivity)

lemma Nq_pow_56d (hd : 1 ≤ d) (K : ℕ → ℕ) (n : ℕ) : Nq_56d d K n ^ d = K n := by
  have : (d : ℝ) ≠ 0 := by have : (0 : ℝ) < d := by exact_mod_cast hd
                           exact this.ne'
  unfold Nq_56d
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel this, Real.rpow_one]

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) {γ : Fin q → ℝ} {C : ℝ}

/-- The density of `μ_T` (no noise). -/
def kN_56d (n : ℕ) : E → ℝ := gramDens volume (xd n) P.f0

lemma kN_nonneg_56d (n : ℕ) (ω : E) : 0 ≤ P.kN_56d K xd n ω :=
  gramDens_nonneg (μ := volume) (xd n) (fun ω => (P.f0_pos_55g ω).le) (P.integrable_exp _ _) ω

lemma kN_meas_56d (n : ℕ) : Measurable (P.kN_56d K xd n) := measurable_gramDens (xd n) P.f0_meas

/-- The two bounds on the density of the spectral measure: `k ≤ C₀` and `k ≤ A_n(1+|ω|)^{-2β₀}`, `A_n ≤ C_AN^{2β₀}`. -/
def DensB_56d (CA : ℝ) : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n, 1 ≤ K n → ∃ Aₙ : ℝ, Aₙ ≤ CA * Nq_56d d K n ^ (2 * P.β0) ∧
    1 ≤ Nq_56d d K n ∧ (∀ ω, P.kN_56d K xd n ω ≤ C₀) ∧
    ∀ ω, P.kN_56d K xd n ω ≤ Aₙ * (1 + ‖ω‖) ^ (-(2 * P.β0))

/-- The two bounds on designs with points `c_sn^{-1/d}` apart in a bounded set. -/
theorem densB_56d (hd : 1 ≤ d) (hx : ∀ n, Function.Injective (xd n)) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (K n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (xd n j) (xd n k)) :
    ∃ CA : ℝ, 0 ≤ CA ∧ P.DensB_56d K xd CA := by
  classical
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hc := P.c0_pos
  have hC := P.C0_pos
  have hfi : Integrable P.f0 := P.integrable_exp _ _
  have hf0 := P.f0_pos_55g
  have hfe : ∀ ω, P.f0 (-ω) = P.f0 ω := fun ω => by simp only [f0]; rw [P.even]
  obtain ⟨C₀, hC₀, hch⟩ := Christoffel.christDens_le hD (P.C0 / P.c0) (2 * P.β0) (by positivity)
  obtain ⟨cW, hcW, hW⟩ := Wendland.christDens_le_quasi (d := d) hd P.dim_lt.le
  set c2 := (cW * P.c0 * min cs 1 ^ (2 * P.β0 - d))⁻¹
  have hc2 : 0 < c2 := by have : 0 < min cs 1 := lt_min hcs one_pos
                          positivity
  refine ⟨P.C0 * c2, by positivity, C₀, hC₀, fun n hn => ⟨P.C0 * c2 * (K n : ℝ) ^ (2 * P.β0 / d), ?_,
    Nq_one_le_56d K hn, fun ω => ?_, fun ω => ?_⟩⟩
  · unfold Nq_56d
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    apply le_of_eq; congr 2; ring
  · exact (ENNReal.ofReal_le_ofReal_iff hC₀).1 ((gramDens_le_christDens (hx n) hfi hf0 hfe ω).trans
      (hch P.f0 hf0 P.f0_meas P.ratio0 _ (fun t ht => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j) ω))
  · have hcard : (Finset.univ.image (xd n)).card = K n := by
      rw [Finset.card_image_of_injective _ (hx n)]; simp
    have h1 := (gramDens_le_christDens (hx n) hfi hf0 hfe ω).trans (hW P.f0 hfi P.c0 hc P.lo cs hcs
      (Finset.univ.image (xd n)) (by rw [hcard]; exact hn) (fun t ht s hs hts => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
        rw [hcard]; exact hsep n j k fun h => hts (by rw [h])) ω)
    rw [hcard] at h1
    have h2 : 0 ≤ c2 * (K n : ℝ) ^ (2 * P.β0 / d) := by positivity
    refine ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hf0 ω).le h2)).1 h1).trans ?_
    calc P.f0 ω * (c2 * (K n : ℝ) ^ (2 * P.β0 / d)) ≤
          P.C0 * (1 + ‖ω‖) ^ (-(2 * P.β0)) * (c2 * (K n : ℝ) ^ (2 * P.β0 / d)) :=
        mul_le_mul_of_nonneg_right (P.hi ω) h2
      _ = _ := by ring

/-- The envelope of the scores of `τᶜ` and `β`, centred at `log n^{1/d}`. -/
lemma hB_56d (hL : ∀ n, L n = Real.log (Nq_56d d K n)) (a : Fin q) (ha : a = P.iτ ∨ a = P.iβ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, 1 ≤ K n → ∀ ω : E,
      |P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single a 1))| ≤
        B * lamE (Nq_56d d K n)⁻¹ ω := by
  rcases ha with rfl | rfl
  · refine ⟨1, zero_le_one, fun n hn ω => ?_⟩
    rw [P.centred_symb_τ, abs_one, one_mul]
    exact one_le_lamE _ ω
  · refine ⟨max P.Cβ 2, le_trans (by norm_num) (le_max_right _ _), fun n hn ω => ?_⟩
    have hN0 : 0 < Nq_56d d K n := by linarith [Nq_one_le_56d (d := d) K hn]
    rw [P.centred_symb_β, hL n]
    exact centredScore_env hN0 P.score_β ω

/-- `∫(1+|ω|)^{-2γ}dμ_T ≤ C b_γ(n^{1/d})²`, with integrability. -/
lemma pow_int_56d (hd : 1 ≤ d) {CA : ℝ} (hCA : 0 ≤ CA) (hkb : P.DensB_56d K xd CA) {γ₁ : ℝ}
    (hγ : 0 ≤ γ₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 1 ≤ K n → Integrable (fun ω => (1 + ‖ω‖) ^ (-(2 * γ₁)) * P.kN_56d K xd n ω) ∧
      ∫ ω, (1 + ‖ω‖) ^ (-(2 * γ₁)) * P.kN_56d K xd n ω ≤ C * powW_53d d γ₁ (Nq_56d d K n) := by
  obtain ⟨C₀, hC₀, hb⟩ := (show P.DensB_56d K xd CA from hkb)
  obtain ⟨C1, hC1, hm⟩ := pow_moment_53g (d := d) hd P.dim_lt hC₀ (CA := CA)
    hCA hγ
  refine ⟨C1, hC1, fun n hn => ?_⟩
  obtain ⟨Aₙ, hA, hN, h1, h2⟩ := hb n hn
  have h := hm (P.kN_56d K xd n) _ Aₙ hN hA h1 h2
  have hk0 := P.kN_nonneg_56d K xd n
  have hme : Measurable fun ω : E => (1 + ‖ω‖) ^ (-(2 * γ₁)) * P.kN_56d K xd n ω :=
    (continuous_wpow_53d _).measurable.mul (P.kN_meas_56d K xd n)
  have hnn : ∀ ω : E, 0 ≤ (1 + ‖ω‖) ^ (-(2 * γ₁)) * P.kN_56d K xd n ω := fun ω =>
    mul_nonneg (by positivity) (hk0 ω)
  constructor
  · refine ⟨hme.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hme.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC1 (powW_nonneg_53d _ _)) h

/-- `∫s_b²dμ_T ≤ C wt_b(n^{1/d})` for every jet coordinate (centred scores), and `s_b²f₀ ∈ L¹`. -/
lemma sq_int_56d (hC : 0 ≤ C) (hγ0 : ∀ b, 0 ≤ γ b)
    (hsenv : ∀ b, b ∈ P.powS_55a → ∀ ω : E, |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)| ≤ C * (1 + ‖ω‖) ^ (-γ b)) (hd : 1 ≤ d)
    (hL : ∀ n, L n = Real.log (Nq_56d d K n)) {CA : ℝ} (hCA : 0 ≤ CA) (hkb : P.DensB_56d K xd CA)
    (b : Fin q) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ n, 1 ≤ K n → Integrable (fun ω => P.cs_55g L n b ω ^ 2 * P.f0 ω) ∧
      ∫ ω, P.cs_55g L n b ω ^ 2 * P.kN_56d K xd n ω ≤
        C₁ * wtK_53d d P.powS_55a γ (Nq_56d d K n) b := by
  have hfi : Integrable P.f0 := P.integrable_exp _ _
  have hf0 := P.f0_pos_55g
  by_cases hb : b ∈ P.powS_55a
  · -- a power envelope
    obtain ⟨C1, hC1, hm⟩ := P.pow_int_56d K xd hd hCA hkb (hγ0 b)
    refine ⟨C ^ 2 * C1, by positivity, fun n hn => ?_⟩
    have hsy : ∀ ω, |P.cs_55g L n b ω| ≤ C * (1 + ‖ω‖) ^ (-γ b) := fun ω => by
      unfold cs_55g; rw [P.uncentre_pow_55a (P.mem_powS_55a.1 hb).2]; exact hsenv b hb ω
    have hs2 : ∀ ω, P.cs_55g L n b ω ^ 2 ≤ C ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ b)) := fun ω => by
      have e : ((1 + ‖ω‖) ^ (-γ b)) ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ b)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
      rw [← e, ← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsy ω) 2
    have hw1 : ∀ ω : E, (1 + ‖ω‖) ^ (-(2 * γ b)) ≤ 1 := fun ω =>
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [hγ0 b])
    refine ⟨(hfi.const_mul (C ^ 2)).mono' (((P.cs_meas_55g L n b).pow_const 2).mul P.f0_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_), ?_⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 ω).le)]
      exact mul_le_mul_of_nonneg_right ((hs2 ω).trans (mul_le_of_le_one_right (sq_nonneg _) (hw1 ω))) (hf0 ω).le
    · obtain ⟨hi, hle⟩ := hm n hn
      have hk0 := P.kN_nonneg_56d K xd n
      simp only [wtK_53d, if_pos hb]
      calc ∫ ω, P.cs_55g L n b ω ^ 2 * P.kN_56d K xd n ω
          ≤ ∫ ω, C ^ 2 * ((1 + ‖ω‖) ^ (-(2 * γ b)) * P.kN_56d K xd n ω) :=
            integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
              (hi.const_mul _) (Eventually.of_forall fun ω => by
                show _ ≤ C ^ 2 * _
                rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hs2 ω) (hk0 ω))
        _ ≤ C ^ 2 * (C1 * powW_53d d (γ b) (Nq_56d d K n)) := by
            rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
        _ = _ := by ring
  · -- `τᶜ` or `β`: a logarithmic envelope
    have hb' : b = P.iτ ∨ b = P.iβ := by
      by_contra hne; push Not at hne; exact hb (P.mem_powS_55a.2 hne)
    obtain ⟨B, hB, hsy⟩ := P.hB_56d L K hL b hb'
    obtain ⟨C₀, hC₀, hbd⟩ := (show P.DensB_56d K xd CA from hkb)
    have hfr : (finrank ℝ E : ℝ) = d := by rw [finrank_euclideanSpace_fin]
    obtain ⟨Cm, hCm⟩ := logEnv_sq_moment (volume : Measure E) (by rw [finrank_euclideanSpace_fin]; exact hd)
      (β₀ := P.β0) (by rw [hfr]; exact P.dim_lt) hC₀ (CA := CA) hCA
    refine ⟨B ^ 2 * max Cm 0, by positivity, fun n hn => ?_⟩
    obtain ⟨Aₙ, hA, hN1, hkC, hkA⟩ := hbd n hn
    have hsym := hsy n hn
    set N := Nq_56d d K n
    set k := P.kN_56d K xd n
    have hk0 : ∀ ω, 0 ≤ k ω := P.kN_nonneg_56d K xd n
    have hkm : Measurable k := P.kN_meas_56d K xd n
    have hsm := P.cs_meas_55g L n b
    set s := P.cs_55g L n b
    have hkm' : Measurable fun ω => ENNReal.ofReal (k ω) := ENNReal.measurable_ofReal.comp hkm
    have hsB : ∀ ω, |s ω| ≤ B * lamE N⁻¹ ω := hsym
    constructor
    · have hint := (integrable_logPow_mul (d := d) 2 P.dim_lt).const_mul ((B * (1 + |Real.log N|)) ^ 2 * P.C0)
      refine hint.mono' ((hsm.pow_const 2).mul P.f0_meas).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      have hl0 : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by
        have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); linarith
      have h1 : |s ω| ≤ B * (1 + |Real.log N|) * (1 + Real.log (1 + ‖ω‖)) :=
        (hsB ω).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (lamE_inv_le (d := d) N ω) hB)
      have h2 : s ω ^ 2 ≤ (B * (1 + |Real.log N|)) ^ 2 * (1 + Real.log (1 + ‖ω‖)) ^ 2 := by
        rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 ω).le)]
      calc s ω ^ 2 * P.f0 ω ≤ (B * (1 + |Real.log N|)) ^ 2 * (1 + Real.log (1 + ‖ω‖)) ^ 2 *
            (P.C0 * (1 + ‖ω‖) ^ (-(2 * P.β0))) := mul_le_mul h2 (P.hi ω) (hf0 ω).le (by positivity)
        _ = _ := by ring
    · set μT := (volume : Measure E).withDensity fun ω => ENNReal.ofReal (k ω)
      have hlo : ∀ S, MeasurableSet S → μT S ≤ ENNReal.ofReal C₀ * volume S := fun S hS => by
        rw [withDensity_apply _ hS]
        calc ∫⁻ ω in S, ENNReal.ofReal (k ω) ≤ ∫⁻ ω in S, ENNReal.ofReal C₀ :=
              lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hkC ω)
          _ = _ := setLIntegral_const _ _
      have hhi : ∀ S, MeasurableSet S → μT S ≤
          ∫⁻ ω in S, ENNReal.ofReal (Aₙ * (1 + ‖ω‖) ^ (-(2 * P.β0))) := fun S hS => by
        rw [withDensity_apply _ hS]
        exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hkA ω)
      have hmom := hCm μT N Aₙ hN1 hA hlo hhi
      rw [hfr] at hmom
      have hpt : ∀ ω, ENNReal.ofReal (s ω ^ 2) ≤ ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (lamE N⁻¹ ω ^ 2) := fun ω => by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsB ω) 2
      have hCm0 : 0 ≤ B ^ 2 * (max Cm 0 * N ^ (d : ℝ)) := by positivity
      have hlint : ∫⁻ ω, ENNReal.ofReal (s ω ^ 2) ∂μT ≤ ENNReal.ofReal (B ^ 2 * (max Cm 0 * N ^ (d : ℝ))) := by
        calc ∫⁻ ω, ENNReal.ofReal (s ω ^ 2) ∂μT
            ≤ ∫⁻ ω, ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μT := lintegral_mono hpt
          _ = ENNReal.ofReal (B ^ 2) * ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μT :=
              lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
                (continuous_lamE_sq (inv_pos.2 (by linarith))).measurable)
          _ ≤ ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (max Cm 0 * N ^ (d : ℝ)) := by
              gcongr
              exact hmom.trans (ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
          _ = _ := (ENNReal.ofReal_mul (sq_nonneg _)).symm
      have hint_eq : ∫ ω, s ω ^ 2 * k ω = (∫⁻ ω, ENNReal.ofReal (s ω ^ 2) ∂μT).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
          ((hsm.pow_const 2).mul hkm).aestronglyMeasurable]
        congr 1
        rw [lintegral_withDensity_eq_lintegral_mul _ hkm' (hsm.pow_const 2).ennreal_ofReal]
        refine lintegral_congr fun ω => ?_
        simp only [Pi.mul_apply]
        rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
      rw [hint_eq]
      simp only [wtK_53d, if_neg hb]
      refine (ENNReal.toReal_le_of_le_ofReal hCm0 hlint).trans (le_of_eq ?_)
      rw [Real.rpow_natCast]; ring

set_option maxHeartbeats 1000000 in
/-- **`|∫s_Js_bdμ_T| ≤ C wt_b(n^{1/d})^{1/2}`**, `γ_J = d/2`, `b ≠ J` any other jet coordinate, centred scores. -/
theorem cross_int_56d (hC : 0 ≤ C) (hγ0 : ∀ b, 0 ≤ γ b)
    (hsenv : ∀ b, b ∈ P.powS_55a → ∀ ω : E, |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)| ≤ C * (1 + ‖ω‖) ^ (-γ b)) (hd : 1 ≤ d)
    (hL : ∀ n, L n = Real.log (Nq_56d d K n)) {CA : ℝ} (hCA : 0 ≤ CA) (hkb : P.DensB_56d K xd CA)
    {J : Fin q} (hJτ : J ≠ P.iτ) (hJβ : J ≠ P.iβ) (hγJ : 2 * γ J = d)
    (b : Fin q) (hγb : b ≠ P.iτ → b ≠ P.iβ → 2 * γ b < d) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ n, 1 ≤ K n →
      |∫ ω, P.cs_55g L n J ω * P.cs_55g L n b ω * P.kN_56d K xd n ω| ≤
        C₁ * Real.sqrt (wtK_53d d P.powS_55a γ (Nq_56d d K n) b) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hJS : J ∈ P.powS_55a := P.mem_powS_55a.2 ⟨hJτ, hJβ⟩
  have hsJ : ∀ n ω, |P.cs_55g L n J ω| ≤ C * (1 + ‖ω‖) ^ (-((d : ℝ) / 2)) := fun n ω => by
    unfold cs_55g; rw [P.uncentre_pow_55a hJβ, show (d : ℝ) / 2 = γ J by linarith]
    exact hsenv J hJS ω
  -- `|∫F| ≤ ∫G` for a dominated integrand
  have hdom : ∀ n (G : E → ℝ), Integrable (fun ω => G ω * P.kN_56d K xd n ω) →
      (∀ ω, |P.cs_55g L n J ω * P.cs_55g L n b ω| ≤ G ω) →
      |∫ ω, P.cs_55g L n J ω * P.cs_55g L n b ω * P.kN_56d K xd n ω| ≤
        ∫ ω, G ω * P.kN_56d K xd n ω := fun n G hG hle => by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hG (Eventually.of_forall fun ω => ?_)
    have hk0 := P.kN_nonneg_56d K xd n ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
    exact mul_le_mul_of_nonneg_right (hle ω) hk0
  obtain ⟨C₀, hC₀, hbd⟩ := (show P.DensB_56d K xd CA from hkb)
  have hN1 : ∀ n, 1 ≤ K n → 1 ≤ Nq_56d d K n := fun n hn => by
    obtain ⟨-, -, h1, -⟩ := hbd n hn; exact h1
  by_cases hb : b ∈ P.powS_55a
  · obtain ⟨hbτ, hbβ⟩ := P.mem_powS_55a.1 hb
    have hγ0 := hγ0 b
    have hγd := hγb hbτ hbβ
    set g : ℝ := ((d : ℝ) / 2 + γ b) / 2 with hg
    have hg0 : 0 ≤ g := by positivity
    obtain ⟨C1, hC1, hm⟩ := P.pow_int_56d K xd hd hCA hkb hg0
    obtain ⟨C2, hC2, hU⟩ := powW_upper_55g (d := d) hd hg0 (by simp only [hg]; linarith)
    set cl : ℝ := 2 ^ (2 * γ b) / (volume : Measure E).real (ball (0 : E) 1)
    have hcl : 0 ≤ cl := by positivity
    refine ⟨C ^ 2 * (C1 * (C2 * Real.sqrt cl)), by positivity, fun n hn => ?_⟩
    have hN := hN1 n hn
    set N := Nq_56d d K n
    have hN0 : 0 < N := by linarith
    obtain ⟨hi, hle⟩ := hm n hn
    have hsb : ∀ ω, |P.cs_55g L n b ω| ≤ C * (1 + ‖ω‖) ^ (-γ b) := fun ω => by
      unfold cs_55g; rw [P.uncentre_pow_55a hbβ]; exact hsenv b hb ω
    have h1 := hdom n (fun ω => C ^ 2 * (1 + ‖ω‖) ^ (-(2 * g)))
      (by simpa only [mul_assoc] using hi.const_mul (C ^ 2)) (fun ω => by
        have hp : (0 : ℝ) < 1 + ‖ω‖ := by positivity
        rw [abs_mul]
        calc _ ≤ (C * (1 + ‖ω‖) ^ (-((d : ℝ) / 2))) * (C * (1 + ‖ω‖) ^ (-γ b)) :=
              mul_le_mul (hsJ n ω) (hsb ω) (abs_nonneg _) (by positivity)
          _ = C ^ 2 * ((1 + ‖ω‖) ^ (-((d : ℝ) / 2)) * (1 + ‖ω‖) ^ (-γ b)) := by ring
          _ = _ := by rw [← Real.rpow_add hp]; congr 2; simp only [hg]; ring)
    have hsq : N ^ ((d : ℝ) - 2 * g) ≤ Real.sqrt cl * Real.sqrt (powW_53d d (γ b) N) := by
      rw [← Real.sqrt_mul hcl]
      refine Real.le_sqrt_of_sq_le ?_
      have := rpow_le_powW_53g (d := d) hd hγ0 hN
      refine le_trans (le_of_eq ?_) this
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; simp only [hg]; push_cast; ring
    refine h1.trans ?_
    simp only [wtK_53d, if_pos hb, mul_assoc]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_left ((hU N hN).trans ?_) hC1)) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hsq hC2
  · have hb' : b = P.iτ ∨ b = P.iβ := by
      by_contra hne; push Not at hne; exact hb (P.mem_powS_55a.2 hne)
    obtain ⟨B, hB, hsy⟩ := P.hB_56d L K hL b hb'
    have g1 : (0 : ℝ) ≤ d / 8 := by positivity
    have g2 : (0 : ℝ) ≤ 3 * d / 8 := by positivity
    obtain ⟨C1, hC1, hm1⟩ := P.pow_int_56d K xd hd hCA hkb g1
    obtain ⟨C2, hC2, hm2⟩ := P.pow_int_56d K xd hd hCA hkb g2
    obtain ⟨U1, hU1, hV1⟩ := powW_upper_55g (d := d) hd g1 (by linarith)
    obtain ⟨U2, hU2, hV2⟩ := powW_upper_55g (d := d) hd g2 (by linarith)
    set A₁ : ℝ := C * B * (1 + ((d : ℝ) / 4)⁻¹)
    have hA₁ : 0 ≤ A₁ := by positivity
    refine ⟨A₁ * (C1 * U1 + C2 * U2), by positivity, fun n hn => ?_⟩
    have hN := hN1 n hn
    have hsym := hsy n hn
    set N := Nq_56d d K n
    have hN0 : 0 < N := by linarith
    obtain ⟨hi1, hle1⟩ := hm1 n hn
    obtain ⟨hi2, hle2⟩ := hm2 n hn
    set a₁ := N ^ (-((d : ℝ) / 4))
    set a₂ := N ^ ((d : ℝ) / 4)
    have ha₁ : 0 ≤ a₁ := by positivity
    have ha₂ : 0 ≤ a₂ := by positivity
    have hG : Integrable fun ω => (A₁ * (a₁ * (1 + ‖ω‖) ^ (-(2 * ((d : ℝ) / 8))) +
        a₂ * (1 + ‖ω‖) ^ (-(2 * (3 * (d : ℝ) / 8))))) * P.kN_56d K xd n ω := by
      refine (((hi1.const_mul a₁).add (hi2.const_mul a₂)).const_mul A₁).congr (Eventually.of_forall fun ω => ?_)
      simp only [Pi.add_apply]; ring
    have h1 := hdom n _ hG (fun ω => by
      have hp : (0 : ℝ) < 1 + ‖ω‖ := by positivity
      have ht : 0 < N⁻¹ * (1 + ‖ω‖) := by positivity
      have hlam : lamE N⁻¹ ω ≤ (1 + ((d : ℝ) / 4)⁻¹) *
          (a₁ * (1 + ‖ω‖) ^ ((d : ℝ) / 4) + a₂ * (1 + ‖ω‖) ^ (-((d : ℝ) / 4))) := by
        refine (one_add_abs_log_le_55g (by positivity : (0 : ℝ) < (d : ℝ) / 4) ht).trans (le_of_eq ?_)
        rw [Real.mul_rpow (by positivity) hp.le, Real.mul_rpow (by positivity) hp.le, Real.inv_rpow hN0.le,
          Real.inv_rpow hN0.le, ← Real.rpow_neg hN0.le, ← Real.rpow_neg hN0.le, neg_neg]
      rw [abs_mul]
      calc _ ≤ (C * (1 + ‖ω‖) ^ (-((d : ℝ) / 2))) * (B * ((1 + ((d : ℝ) / 4)⁻¹) *
              (a₁ * (1 + ‖ω‖) ^ ((d : ℝ) / 4) + a₂ * (1 + ‖ω‖) ^ (-((d : ℝ) / 4))))) :=
            mul_le_mul (hsJ n ω) ((hsym ω).trans (mul_le_mul_of_nonneg_left hlam hB)) (abs_nonneg _) (by positivity)
        _ = A₁ * (a₁ * ((1 + ‖ω‖) ^ (-((d : ℝ) / 2)) * (1 + ‖ω‖) ^ ((d : ℝ) / 4)) +
              a₂ * ((1 + ‖ω‖) ^ (-((d : ℝ) / 2)) * (1 + ‖ω‖) ^ (-((d : ℝ) / 4)))) := by simp only [A₁]; ring
        _ = _ := by
            rw [← Real.rpow_add hp, ← Real.rpow_add hp]
            congr 4 <;> ring_nf)
    have e1 : a₁ * N ^ ((d : ℝ) - 2 * ((d : ℝ) / 8)) = N ^ ((d : ℝ) / 2) := by
      simp only [a₁]; rw [← Real.rpow_add hN0]; congr 1; ring
    have e2 : a₂ * N ^ ((d : ℝ) - 2 * (3 * (d : ℝ) / 8)) = N ^ ((d : ℝ) / 2) := by
      simp only [a₂]; rw [← Real.rpow_add hN0]; congr 1; ring
    have hsq : Real.sqrt (N ^ d) = N ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; ring
    refine h1.trans ?_
    simp only [wtK_53d, if_neg hb]
    rw [hsq]
    have hsplit : ∫ ω, (A₁ * (a₁ * (1 + ‖ω‖) ^ (-(2 * ((d : ℝ) / 8))) +
        a₂ * (1 + ‖ω‖) ^ (-(2 * (3 * (d : ℝ) / 8))))) * P.kN_56d K xd n ω =
        A₁ * (a₁ * ∫ ω, (1 + ‖ω‖) ^ (-(2 * ((d : ℝ) / 8))) * P.kN_56d K xd n ω) +
        A₁ * (a₂ * ∫ ω, (1 + ‖ω‖) ^ (-(2 * (3 * (d : ℝ) / 8))) * P.kN_56d K xd n ω) := by
      have j1 : Integrable fun ω => A₁ * (a₁ * ((1 + ‖ω‖) ^ (-(2 * ((d : ℝ) / 8))) * P.kN_56d K xd n ω)) :=
        (hi1.const_mul a₁).const_mul A₁
      have j2 : Integrable fun ω => A₁ * (a₂ * ((1 + ‖ω‖) ^ (-(2 * (3 * (d : ℝ) / 8))) * P.kN_56d K xd n ω)) :=
        (hi2.const_mul a₂).const_mul A₁
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add j1 j2]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      ring
    rw [hsplit]
    have b1 : a₁ * ∫ ω, (1 + ‖ω‖) ^ (-(2 * ((d : ℝ) / 8))) * P.kN_56d K xd n ω ≤
        C1 * U1 * N ^ ((d : ℝ) / 2) := by
      calc _ ≤ a₁ * (C1 * (U1 * N ^ ((d : ℝ) - 2 * ((d : ℝ) / 8)))) :=
            mul_le_mul_of_nonneg_left (hle1.trans (mul_le_mul_of_nonneg_left (hV1 N hN) hC1)) ha₁
        _ = C1 * U1 * (a₁ * N ^ ((d : ℝ) - 2 * ((d : ℝ) / 8))) := by ring
        _ = _ := by rw [e1]
    have b2 : a₂ * ∫ ω, (1 + ‖ω‖) ^ (-(2 * (3 * (d : ℝ) / 8))) * P.kN_56d K xd n ω ≤
        C2 * U2 * N ^ ((d : ℝ) / 2) := by
      calc _ ≤ a₂ * (C2 * (U2 * N ^ ((d : ℝ) - 2 * (3 * (d : ℝ) / 8)))) :=
            mul_le_mul_of_nonneg_left (hle2.trans (mul_le_mul_of_nonneg_left (hV2 N hN) hC2)) ha₂
        _ = C2 * U2 * (a₂ * N ^ ((d : ℝ) - 2 * (3 * (d : ℝ) / 8))) := by ring
        _ = _ := by rw [e2]
    calc _ ≤ A₁ * (C1 * U1 * N ^ ((d : ℝ) / 2)) + A₁ * (C2 * U2 * N ^ ((d : ℝ) / 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left b1 hA₁) (mul_le_mul_of_nonneg_left b2 hA₁)
      _ = _ := by ring

end NlBetaFamily

end MLEJets.NlBeta
end

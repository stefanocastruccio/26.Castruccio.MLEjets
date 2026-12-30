import MLEJets.KLIntPaper
import GaussianLean.Lattice.PowerShells

/-!
# `lem:tv-sum`: the power-envelope clause (`K ≥ 2`)

For power envelopes `m = C₀∑_a B_a w_{γ_a}`, `o = C₀∑_a B_a w_{γ_a}w_1` (`w_γ(ω) = (1+|ω|)^{-γ}`, `γ_a ∈ [0,d/2]`,
`q` terms), with `b_a(K)² = ∫_{1≤|ω|≤K} w_{γ_a}²` (`bSqP`) and `ϑ_a(K) = ∫_{1≤|ω|≤2K} w_{γ_a}²w_1²` (`varthetaP`):

* `lem_tv_sum_power`: for `ρ ≥ 1`, `K ≥ 2`,
  `E_diag ≤ C'q∑_aB_a²{R²ϑ_a(K) + (τ_R²+ε'²)b_a(K)²}`, `C' = C C₀²(2^{d+2} + 1 + 2^d)` (`C` the constant of `E_diag`);
* `vartheta_bdd_crit`: `ϑ_a(K) ≤ 2d|B₁|` for `γ_a = d/2`;
* `vartheta_isLittleO`: `ϑ_a(K)/b_a(K)² → 0` as `K → ∞` for `γ_a < d/2`.

The proof is the paper's: Cauchy–Schwarz `m² ≤ C₀²q∑B_a²w_{γ_a}²`, `o² ≤ C₀²q∑B_a²w_{γ_a}²w_1²`, and the integral over
`{ρ/2 ≤ |ω| ≤ 2K} ⊆ {1/2 ≤ |ω| ≤ 2K}` compared with `{1 ≤ |ω| ≤ K}` resp. `{1 ≤ |ω| ≤ 2K}` by the scaling argument of
`GaussianLean.integral_wpow_enlarge_le`, `GaussianLean.integral_wpow_inner_enlarge_le`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.R1

open MeasureTheory Set GaussianLean GaussianLean.Taper Filter Topology

variable {d : ℕ}

/-- `w_γ(ω) = (1+|ω|)^{-γ}`. -/
def wP (γ : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ := (1 + ‖ω‖) ^ (-γ)

/-- Power envelope `m = C₀∑_a B_a w_{γ_a}`. -/
def powM {q : ℕ} (C₀ : ℝ) (B γ : Fin q → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ := C₀ * ∑ a, B a * wP (γ a) ω

/-- Power envelope `o = C₀∑_a B_a w_{γ_a}w_1`. -/
def powO {q : ℕ} (C₀ : ℝ) (B γ : Fin q → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  C₀ * ∑ a, B a * wP (γ a) ω * wP 1 ω

/-- `b_a(K)² = ∫_{1≤|ω|≤K} w_γ²`. -/
def bSqP (d : ℕ) (γ K : ℝ) : ℝ := ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), wP γ ω ^ 2

/-- `ϑ_a(K) = ∫_{1≤|ω|≤2K} w_γ²w_1²`. -/
def varthetaP (d : ℕ) (γ K : ℝ) : ℝ :=
  ∫ ω in (closedAnnulus 1 (2 * K) : Set (EuclideanSpace ℝ (Fin d))), wP γ ω ^ 2 * wP 1 ω ^ 2

lemma wP_sq (γ : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : wP γ ω ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ)) := by
  unfold wP
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; push_cast; ring

lemma wP_sq_mul (γ : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    wP γ ω ^ 2 * wP 1 ω ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ + 2)) := by
  rw [wP_sq, wP_sq, ← Real.rpow_add (by positivity)]
  congr 1; ring

lemma bSqP_eq (γ K : ℝ) :
    bSqP d γ K = ∫ ω in (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin d))), (1 + ‖ω‖) ^ (-(2 * γ)) := by
  simp only [bSqP, wP_sq]

lemma varthetaP_eq (γ K : ℝ) :
    varthetaP d γ K =
      ∫ ω in (closedAnnulus 1 (2 * K) : Set (EuclideanSpace ℝ (Fin d))), (1 + ‖ω‖) ^ (-(2 * γ + 2)) := by
  simp only [varthetaP, wP_sq_mul]

@[fun_prop]
lemma continuous_wP (γ : ℝ) : Continuous fun ω : EuclideanSpace ℝ (Fin d) => wP γ ω :=
  continuous_wpow (E := EuclideanSpace ℝ (Fin d)) γ

/-- **`lem:tv-sum`, power-envelope clause**: for `ρ ≥ 1` and `K ≥ 2`,
`E_diag ≤ C'q∑_aB_a²{R²ϑ_a(K) + (τ_R²+ε'²)b_a(K)²}`, with `C'` depending only on `C`, `C₀`, `d`. -/
theorem lem_tv_sum_power (C C₀ : ℝ) (hC : 0 ≤ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (q : ℕ) (B γ : Fin q → ℝ), (∀ a, 0 ≤ γ a ∧ γ a ≤ (d : ℝ) / 2) →
      ∀ (R τ ε' ρ K : ℝ), 1 ≤ ρ → 2 ≤ K →
      EdiagC d C R τ ε' ρ K (powM C₀ B γ) (powO C₀ B γ) ≤
        C' * q * ∑ a, B a ^ 2 * (R ^ 2 * varthetaP d (γ a) K + (τ ^ 2 + ε' ^ 2) * bSqP d (γ a) K) := by
  set D : ℝ := 2 ^ (d + 2) + 1 + 2 ^ d with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨C * C₀ ^ 2 * D, by positivity, fun q B γ hγ R τ ε' ρ K hρ hK => ?_⟩
  set T := τ ^ 2 + ε' ^ 2
  have hT : 0 ≤ T := by positivity
  set A : Set (EuclideanSpace ℝ (Fin d)) := closedAnnulus (ρ / 2) (2 * K)
  set A' : Set (EuclideanSpace ℝ (Fin d)) := closedAnnulus (1 / 2) (2 * K)
  have hAA' : A ⊆ A' := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hfin : (d : ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by rw [finrank_euclideanSpace_fin]
  -- pointwise Cauchy–Schwarz
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun ω =>
    C₀ ^ 2 * q * ∑ a, B a ^ 2 * (R ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a + 2)) + T * (1 + ‖ω‖) ^ (-(2 * γ a)))
  have hpt : ∀ ω, R ^ 2 * powO C₀ B γ ω ^ 2 + T * powM C₀ B γ ω ^ 2 ≤ F ω := by
    intro ω
    have h1 : (∑ a, B a * wP (γ a) ω * wP 1 ω) ^ 2 ≤ q * ∑ a, (B a * wP (γ a) ω * wP 1 ω) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q)))
        (f := fun a => B a * wP (γ a) ω * wP 1 ω)
    have h2 : (∑ a, B a * wP (γ a) ω) ^ 2 ≤ q * ∑ a, (B a * wP (γ a) ω) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q)))
        (f := fun a => B a * wP (γ a) ω)
    have e1 : ∀ a, (B a * wP (γ a) ω * wP 1 ω) ^ 2 = B a ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a + 2)) := fun a => by
      rw [← wP_sq_mul]; ring
    have e2 : ∀ a, (B a * wP (γ a) ω) ^ 2 = B a ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a)) := fun a => by
      rw [← wP_sq]; ring
    simp only [e1, e2] at h1 h2
    have hF : F ω = C₀ ^ 2 * (R ^ 2 * (q * ∑ a, B a ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a + 2)))) +
        C₀ ^ 2 * (T * (q * ∑ a, B a ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a)))) := by
      simp only [F, mul_add, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hF]
    simp only [powO, powM, mul_pow]
    have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
    have hC02 : 0 ≤ C₀ ^ 2 := sq_nonneg C₀
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hC02 hR2), mul_le_mul_of_nonneg_left h2 (mul_nonneg hC02 hT)]
  -- integrability
  have hcont : Continuous fun ω : EuclideanSpace ℝ (Fin d) =>
      R ^ 2 * powO C₀ B γ ω ^ 2 + T * powM C₀ B γ ω ^ 2 := by
    unfold powO powM
    fun_prop
  have hFcont : Continuous F := by
    exact continuous_const.mul (continuous_finsetSum Finset.univ
      (f := fun a (ω : EuclideanSpace ℝ (Fin d)) =>
        B a ^ 2 * (R ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a + 2)) + T * (1 + ‖ω‖) ^ (-(2 * γ a))))
      fun a _ => continuous_const.mul
      ((continuous_const.mul (continuous_wpow _)).add (continuous_const.mul (continuous_wpow _))))
  have hF0 : ∀ ω, 0 ≤ F ω := fun ω => le_trans (by positivity) (hpt ω)
  have hiA : IntegrableOn F A' := hFcont.continuousOn.integrableOn_compact (closedAnnulus_isCompact _ _)
  have s1 : ∫ ω in A, (R ^ 2 * powO C₀ B γ ω ^ 2 + T * powM C₀ B γ ω ^ 2) ≤ ∫ ω in A, F ω :=
    setIntegral_mono_on (hcont.continuousOn.integrableOn_compact (closedAnnulus_isCompact _ _))
      (hiA.mono_set hAA') (closedAnnulus_measurableSet _ _) fun ω _ => hpt ω
  have s2 : ∫ ω in A, F ω ≤ ∫ ω in A', F ω :=
    setIntegral_mono_set hiA (Eventually.of_forall hF0) (Eventually.of_forall hAA')
  have hw := fun s => integrableOn_wpow_closedAnnulus (volume : Measure (EuclideanSpace ℝ (Fin d))) s (1 / 2) (2 * K)
  have s3 : ∫ ω in A', F ω = C₀ ^ 2 * q * ∑ a, B a ^ 2 * (R ^ 2 * (∫ ω in A', (1 + ‖ω‖) ^ (-(2 * γ a + 2))) +
      T * ∫ ω in A', (1 + ‖ω‖) ^ (-(2 * γ a))) := by
    simp only [F]
    rw [integral_const_mul, integral_finsetSum Finset.univ
      (f := fun a (ω : EuclideanSpace ℝ (Fin d)) =>
        B a ^ 2 * (R ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a + 2)) + T * (1 + ‖ω‖) ^ (-(2 * γ a)))) fun a _ =>
      (((hw _).const_mul _).add ((hw _).const_mul _)).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, integral_add ((hw _).const_mul _) ((hw _).const_mul _), integral_const_mul,
      integral_const_mul]
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have s4 : ∀ a, B a ^ 2 * (R ^ 2 * (∫ ω in A', (1 + ‖ω‖) ^ (-(2 * γ a + 2))) +
      T * ∫ ω in A', (1 + ‖ω‖) ^ (-(2 * γ a))) ≤
      D * (B a ^ 2 * (R ^ 2 * varthetaP d (γ a) K + T * bSqP d (γ a) K)) := by
    intro a
    obtain ⟨hγ0, hγd⟩ := hγ a
    have hv := integral_wpow_inner_enlarge_le (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (s := 2 * γ a + 2) (T := 2 * K) (by positivity) (by linarith)
    have hb := integral_wpow_enlarge_le (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (s := 2 * γ a) (K := K) (by positivity) hK
    rw [hfr] at hb
    rw [← varthetaP_eq] at hv
    rw [← bSqP_eq] at hb
    have hp1 : (2 : ℝ) ^ (2 * γ a + 2) ≤ 2 ^ (d + 2) := by
      rw [← Real.rpow_natCast]; push_cast
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hp2 : (2 : ℝ) ^ (2 * γ a) ≤ 2 ^ d := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hv0 : 0 ≤ varthetaP d (γ a) K := by
      rw [varthetaP_eq]; exact setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun x _ => wpow_nonneg _ x
    have hb0 : 0 ≤ bSqP d (γ a) K := by
      rw [bSqP_eq]; exact setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun x _ => wpow_nonneg _ x
    have hv' : ∫ ω in A', (1 + ‖ω‖) ^ (-(2 * γ a + 2)) ≤ D * varthetaP d (γ a) K := by
      refine hv.trans (mul_le_mul_of_nonneg_right ?_ hv0)
      have : (0 : ℝ) ≤ 2 ^ d := by positivity
      simp only [D]; linarith
    have hb' : ∫ ω in A', (1 + ‖ω‖) ^ (-(2 * γ a)) ≤ D * bSqP d (γ a) K := by
      refine hb.trans (mul_le_mul_of_nonneg_right ?_ hb0)
      have : (2 : ℝ) ^ d ≤ 2 ^ (d + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      simp only [D]; linarith
    have hB2 : 0 ≤ B a ^ 2 := sq_nonneg _
    have hR2 : 0 ≤ R ^ 2 := sq_nonneg _
    have := add_le_add (mul_le_mul_of_nonneg_left hv' hR2) (mul_le_mul_of_nonneg_left hb' hT)
    have := mul_le_mul_of_nonneg_left this hB2
    linarith
  have s5 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => s4 a
  rw [← Finset.mul_sum] at s5
  have hq : 0 ≤ C₀ ^ 2 * (q : ℝ) := by positivity
  unfold EdiagC
  calc C * ∫ ω in A, (R ^ 2 * powO C₀ B γ ω ^ 2 + T * powM C₀ B γ ω ^ 2)
      ≤ C * (C₀ ^ 2 * q * ∑ a, B a ^ 2 * (R ^ 2 * (∫ ω in A', (1 + ‖ω‖) ^ (-(2 * γ a + 2))) +
          T * ∫ ω in A', (1 + ‖ω‖) ^ (-(2 * γ a)))) := by
        rw [← s3]; exact mul_le_mul_of_nonneg_left (s1.trans s2) hC
    _ ≤ C * (C₀ ^ 2 * q * (D * ∑ a, B a ^ 2 * (R ^ 2 * varthetaP d (γ a) K + T * bSqP d (γ a) K))) := by
        gcongr
    _ = _ := by ring

/-- **Order of `ϑ_a`, critical case**: `ϑ_a(K) ≤ 2d|B₁|` for `γ_a = d/2` (bounded). -/
theorem vartheta_bdd_crit (hd : 0 < d) (K : ℝ) :
    varthetaP d ((d : ℝ) / 2) K ≤ 2 * d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h := integral_wpow_crit_bdd (volume : Measure (EuclideanSpace ℝ (Fin d))) (2 * K)
  rw [finrank_euclideanSpace_fin] at h
  rw [varthetaP_eq, show 2 * ((d : ℝ) / 2) + 2 = d + 2 by ring]
  exact h

/-- **Order of `ϑ_a`, subcritical case**: `ϑ_a(K) = o(b_a(K)²)` as `K → ∞` for `0 ≤ γ_a < d/2`. -/
theorem vartheta_isLittleO {γ : ℝ} (hγ : 0 ≤ γ) (hγd : γ < (d : ℝ) / 2) :
    Tendsto (fun K => varthetaP d γ K / bSqP d γ K) atTop (𝓝 0) := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hγd; linarith
    · exact h
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h := tendsto_integral_wpow_ratio (volume : Measure (EuclideanSpace ℝ (Fin d))) hγ
    (by rw [finrank_euclideanSpace_fin]; linarith)
  simpa only [varthetaP_eq, bSqP_eq] using h


lemma continuous_powM {q : ℕ} (C₀ : ℝ) (B γ : Fin q → ℝ) :
    Continuous fun ω : EuclideanSpace ℝ (Fin d) => powM C₀ B γ ω := by
  unfold powM; fun_prop

lemma continuous_powO {q : ℕ} (C₀ : ℝ) (B γ : Fin q → ℝ) :
    Continuous fun ω : EuclideanSpace ℝ (Fin d) => powO C₀ B γ ω := by
  unfold powO; fun_prop

/-- **`lem:tv-sum`(b) for power envelopes** (`K ≥ 2`): `lem_tv_sum_b` combined with the power-envelope clause,
`ϖ∑_{k∈𝒦}(σ_k(g) - g(k))² ≤ C q∑_aB_a²{R²ϑ_a(K) + (τ_R²+ε'²)b_a(K)²}`. -/
theorem lem_tv_sum_b_power {f : EuclideanSpace ℝ (Fin d) → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {aτ : ℝ}
    (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs C₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L ρ K R : ℝ), 0 < L → 0 ≤ R → 2 * R ≤ ρ → 2 * (√d * (2 * Real.pi / L)) ≤ ρ → 1 ≤ ρ →
      2 ≤ K → ∀ (q : ℕ) (B γ : Fin q → ℝ), (∀ a, 0 ≤ γ a ∧ γ a ≤ (d : ℝ) / 2) →
      ∀ (c : ℝ) (g' : EuclideanSpace ℝ (Fin d) → ℝ),
      EnvSys (latK d (2 * Real.pi / L) ρ K) g' (powM C₀ B γ) (powO C₀ B γ) Cs →
      ∀ (σ : (Fin d → ℤ) → ℝ) (dk : EuclideanSpace ℝ (Fin d) → ℝ) (ε' : ℝ),
      (∀ n ∈ annIdx d (2 * Real.pi / L) ρ K, |σ n - (c + g' (lcPt d (2 * Real.pi / L) n))| ≤
        ekC f χ (fun ω => c + g' ω) (lcPt d (2 * Real.pi / L) n) + dk (lcPt d (2 * Real.pi / L) n)) →
      (∀ k ∈ latK d (2 * Real.pi / L) ρ K, dk k ≤ ε' * powM C₀ B γ k) →
      (2 * Real.pi / L) ^ d * ∑ n ∈ annIdx d (2 * Real.pi / L) ρ K,
          (σ n - (c + g' (lcPt d (2 * Real.pi / L) n))) ^ 2 ≤
        C * q * ∑ a, B a ^ 2 * (R ^ 2 * varthetaP d (γ a) K +
          (tauR (angFT (cplx χ)) aτ R ^ 2 + ε' ^ 2) * bSqP d (γ a) K) := by
  obtain ⟨Cb, hCb, hb⟩ := lem_tv_sum_b hf hχ hne ha Cs
  obtain ⟨C', hC', hp⟩ := lem_tv_sum_power (d := d) Cb C₀ hCb
  refine ⟨C', hC', fun L ρ K R hL hR hRρ hrρ hρ1 hK q B γ hγ c g' henv σ dk ε' hσ hdk => ?_⟩
  exact (hb L ρ K R hL hR hRρ hrρ hρ1 c g' _ _ (continuous_powM C₀ B γ).measurable
    (continuous_powO C₀ B γ).measurable henv σ dk ε' hσ hdk).trans (hp q B γ hγ R _ ε' ρ K hρ1 hK)

end GaussianLean.R1

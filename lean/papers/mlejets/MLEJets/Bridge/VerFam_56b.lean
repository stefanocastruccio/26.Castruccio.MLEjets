import MLEJets.Bridge.VerMain_56b
import MLEJets.Bridge.VerChain_56b
import MLEJets.Bridge.VerKL_56b
import MLEJets.Skeleton.Tools

/-!
# The family of `pa-lem:verify`: `ass:ellip`, `ass:score`(a), and the passage to `verify_core_56b`

* `ScoreFam_56b`: `ass:ellip` at the truth and the part of `ass:score`(a) common to known and unknown smoothness on
  `U × H'` (bounded open convex sets), for `ℓ θ η ω = log f_{θ,η}(ω)`; derivatives are Mathlib's `fderiv`
  (`du_56b`, `duu_56b`, `dn_56b`, `dnn_56b`, `dun_56b`);
* `KnownB_56b` (known smoothness) and `UnknownB_56b` (unknown smoothness, `β = θ_{iβ}`, `τ = θ_{iτ}`) : the bounds of the
  jet coordinates;
* `mass_env_56b`: `∫w_γ²dμ_T ≤ C∫_{|ω|≤n^{1/d}}w_γ²` (`lem:gdhs`(d)).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Verify56b

open MeasureTheory Filter Topology Set GaussianLean MLEJets.Wendland MLEJets.TrSigmaR55e Metric
open scoped ENNReal

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`ass:ellip` and the common part of `ass:score`(a)** on `U × H'`: `ℓ θ η ω = log f_{θ,η}(ω)`; `θ₀ ∈ U`, `η₀ ∈ H'`,
`U`, `H'` bounded, open, convex; `f_{θ₀,η₀} ≍ (1+|ω|)^{-2β₀}`, `2β₀ > d`; the spectral densities are even and continuous;
`log f` is `C²` in `(θ,η)`; `|∂_η log f|, |∂_η² log f| ≤ Cw_{γ'}`, `2γ' > d`. -/
structure ScoreFam_56b (q : ℕ) (N : Type*) [NormedAddCommGroup N] [NormedSpace ℝ N] (d : ℕ) where
  ℓ : (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ
  θ0 : Fin q → ℝ
  η0 : N
  U : Set (Fin q → ℝ)
  H' : Set N
  β0 : ℝ
  γ' : ℝ
  C : ℝ
  c0 : ℝ
  C0 : ℝ
  U_open : IsOpen U
  U_convex : Convex ℝ U
  U_bdd : Bornology.IsBounded U
  H'_open : IsOpen H'
  H'_convex : Convex ℝ H'
  H'_bdd : Bornology.IsBounded H'
  θ0_mem : θ0 ∈ U
  η0_mem : η0 ∈ H'
  β0_gt : (d : ℝ) < 2 * β0
  γ'_gt : (d : ℝ) < 2 * γ'
  C_nonneg : 0 ≤ C
  c0_pos : 0 < c0
  cont : ∀ θ ∈ U, ∀ η ∈ H', Continuous (ℓ θ η)
  even : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, ℓ θ η (-ω) = ℓ θ η ω
  lo : ∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β0)) ≤ Real.exp (ℓ θ0 η0 ω)
  hi : ∀ ω, Real.exp (ℓ θ0 η0 ω) ≤ C0 * (1 + ‖ω‖) ^ (-(2 * β0))
  C2 : ∀ ω, ContDiffOn ℝ 2 (fun p : (Fin q → ℝ) × N => ℓ p.1 p.2 ω) (U ×ˢ H')
  bη : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, ‖dn_56b (fun v e => ℓ v e ω) θ η‖ ≤ C * (1 + ‖ω‖) ^ (-γ')
  bηη : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, ‖dnn_56b (fun v e => ℓ v e ω) θ η‖ ≤ C * (1 + ‖ω‖) ^ (-γ')

namespace ScoreFam_56b

variable (P : ScoreFam_56b q N d)

/-- **`ass:score`(a), known smoothness**: `|∂_a log f| ≤ Cw_{γ_a}`, `|∂_a∂_b log f| ≤ Cw_{γ_a}w_{γ_b}`,
`|∂_a∂_η log f| ≤ Cw_{γ_a}w_{γ'}` (`γ_τ = 0` for the leading term). -/
structure KnownB_56b (γ : Fin q → ℝ) : Prop where
  γ_nonneg : ∀ a, 0 ≤ γ a
  b1 : ∀ θ ∈ P.U, ∀ η ∈ P.H', ∀ a ω, |du_56b (fun v e => P.ℓ v e ω) a θ η| ≤ P.C * (1 + ‖ω‖) ^ (-γ a)
  b2 : ∀ θ ∈ P.U, ∀ η ∈ P.H', ∀ a b ω, |duu_56b (fun v e => P.ℓ v e ω) a b θ η| ≤
    P.C * ((1 + ‖ω‖) ^ (-γ a) * (1 + ‖ω‖) ^ (-γ b))
  b3 : ∀ θ ∈ P.U, ∀ η ∈ P.H', ∀ a ω, ‖dun_56b (fun v e => P.ℓ v e ω) a θ η‖ ≤
    P.C * ((1 + ‖ω‖) ^ (-γ a) * (1 + ‖ω‖) ^ (-P.γ'))

/-- **`ass:score`(a), unknown smoothness**: `β = θ_{iβ}`, `τ = θ_{iτ}`, `log f = τ + log g` (`∂_τ log f = 1`),
`|∂_β log f + log(1+|ω|²)| ≤ C`, the other bounds as before with `w_β = w_τ = 1` (`γ_β = γ_τ = 0`). -/
structure UnknownB_56b (iτ iβ : Fin q) (γ : Fin q → ℝ) : Prop where
  ne : iτ ≠ iβ
  γ_nonneg : ∀ a, 0 ≤ γ a
  γβ : γ iβ = 0
  γτ : γ iτ = 0
  tau : ∀ θ ∈ P.U, ∀ η ∈ P.H', ∀ ω, du_56b (fun v e => P.ℓ v e ω) iτ θ η = 1
  bβ : ∀ θ ∈ P.U, ∀ η ∈ P.H', ∀ ω, |du_56b (fun v e => P.ℓ v e ω) iβ θ η + Real.log (1 + ‖ω‖ ^ 2)| ≤ P.C
  b1 : ∀ θ ∈ P.U, ∀ η ∈ P.H', ∀ a, a ≠ iβ → ∀ ω, |du_56b (fun v e => P.ℓ v e ω) a θ η| ≤ P.C * (1 + ‖ω‖) ^ (-γ a)
  b2 : ∀ θ ∈ P.U, ∀ η ∈ P.H', ∀ a b ω, |duu_56b (fun v e => P.ℓ v e ω) a b θ η| ≤
    P.C * ((1 + ‖ω‖) ^ (-γ a) * (1 + ‖ω‖) ^ (-γ b))
  b3 : ∀ θ ∈ P.U, ∀ η ∈ P.H', ∀ a ω, ‖dun_56b (fun v e => P.ℓ v e ω) a θ η‖ ≤
    P.C * ((1 + ‖ω‖) ^ (-γ a) * (1 + ‖ω‖) ^ (-P.γ'))

/-- `f_{θ,η}`. -/
def f (θ : Fin q → ℝ) (η : N) (ω : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (P.ℓ θ η ω)

lemma f_pos (θ : Fin q → ℝ) (η : N) (ω : EuclideanSpace ℝ (Fin d)) : 0 < P.f θ η ω := Real.exp_pos _

lemma f_meas {θ : Fin q → ℝ} (hθ : θ ∈ P.U) {η : N} (hη : η ∈ P.H') : Measurable (P.f θ η) :=
  (P.cont θ hθ η hη).measurable.exp

lemma f0_int : Integrable (P.f P.θ0 P.η0) :=
  MLEJets.TrSigmaR53y.integrable_of_powBound_53y P.β0_gt (P.f_meas P.θ0_mem P.η0_mem) (fun ω => (P.f_pos _ _ ω).le) P.hi

lemma γ'_pos : 0 ≤ P.γ' := by have := P.γ'_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith

/-- `|ℓ(θ₀,η) - ℓ(θ₀,η₀)| ≤ C R`. -/
lemma eta_bound : ∃ R : ℝ, 0 ≤ R ∧ ∀ θ ∈ P.U, ∀ η ∈ P.H', ∀ ω, |P.ℓ θ η ω - P.ℓ θ P.η0 ω| ≤ P.C * R := by
  obtain ⟨R, hR⟩ := P.H'_bdd.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR _ P.η0_mem)
  refine ⟨2 * R, by positivity, fun θ hθ η hη ω => ?_⟩
  have hw : (1 + ‖ω‖) ^ (-P.γ') ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [P.γ'_pos])
  have h := mv_eta_56b (F := fun v e => P.ℓ v e ω) P.U_open P.H'_open P.H'_convex (P.C2 ω) hθ P.η0_mem hη (B := P.C)
    (fun e he => (P.bη θ hθ e he ω).trans (mul_le_of_le_one_right P.C_nonneg hw))
  refine h.trans (mul_le_mul_of_nonneg_left ?_ P.C_nonneg)
  calc ‖η - P.η0‖ ≤ ‖η‖ + ‖P.η0‖ := norm_sub_le _ _
    _ ≤ 2 * R := by linarith [hR _ hη, hR _ P.η0_mem]

lemma U_bound : ∃ R : ℝ, 0 ≤ R ∧ ∀ θ ∈ P.U, ∀ a, |θ a - P.θ0 a| ≤ R := by
  obtain ⟨R, hR⟩ := P.U_bdd.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR _ P.θ0_mem)
  refine ⟨2 * R, by positivity, fun θ hθ a => ?_⟩
  have h1 := (norm_le_pi_norm θ a).trans (hR _ hθ)
  have h2 := (norm_le_pi_norm P.θ0 a).trans (hR _ P.θ0_mem)
  rw [Real.norm_eq_abs] at h1 h2
  calc _ ≤ |θ a| + |P.θ0 a| := abs_sub _ _
    _ ≤ _ := by linarith

end ScoreFam_56b

/-! ### Subtracting a constant does not change the derivatives -/

lemma du_sub_56b (F : (Fin q → ℝ) → N → ℝ) (c : ℝ) : du_56b (fun v e => F v e - c) = du_56b F := by
  funext a u η; unfold du_56b; rw [fderiv_sub_const]
lemma duu_sub_56b (F : (Fin q → ℝ) → N → ℝ) (c : ℝ) : duu_56b (fun v e => F v e - c) = duu_56b F := by
  funext a b u η; unfold duu_56b; rw [du_sub_56b]
lemma dun_sub_56b (F : (Fin q → ℝ) → N → ℝ) (c : ℝ) : dun_56b (fun v e => F v e - c) = dun_56b F := by
  funext a u η; unfold dun_56b; rw [du_sub_56b]
lemma dn_sub_56b (F : (Fin q → ℝ) → N → ℝ) (c : ℝ) : dn_56b (fun v e => F v e - c) = dn_56b F := by
  funext u η; unfold dn_56b; rw [fderiv_sub_const]
lemma dnn_sub_56b (F : (Fin q → ℝ) → N → ℝ) (c : ℝ) : dnn_56b (fun v e => F v e - c) = dnn_56b F := by
  funext u η; unfold dnn_56b; rw [dn_sub_56b]

/-! ### `lem:gdhs`(d) for `μ_T` -/

/-- `∫w_γ²dμ_T ≤ C∫_{|ω|≤n^{1/d}}w_γ²`, `C` not depending on `n`, the design in `D` and `γ ≥ 0`. -/
theorem mass_env_56b [Nontrivial (EuclideanSpace ℝ (Fin d))] {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (P : ScoreFam_56b q N d) : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : Fin n → EuclideanSpace ℝ (Fin d), Function.Injective t →
      (∀ j, t j ∈ D) → ∀ γ : ℝ, 0 ≤ γ → ∫⁻ ω, ENNReal.ofReal (((1 + ‖ω‖) ^ (-γ)) ^ 2) ∂(muT_55e (P.f P.θ0 P.η0) 0 t) ≤
        ENNReal.ofReal (Cg * ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) ^ (1 / (d : ℝ))), ((1 + ‖ω‖) ^ (-γ)) ^ 2) := by
  have hfm := P.f_meas P.θ0_mem P.η0_mem
  have hC0 : 0 < P.C0 := by
    have h := (P.lo 0).trans (P.hi 0)
    simp only [norm_zero, add_zero, Real.one_rpow, mul_one] at h; linarith [P.c0_pos]
  have hc0 := P.c0_pos
  obtain ⟨Cd, hCd0, hCd⟩ := dens_56b hD (P.C0 / P.c0) |2 * P.β0| (by positivity)
  set v := volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hv0 : v ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  set X : ℝ≥0∞ := max (ENNReal.ofReal Cd) v⁻¹
  have hX : X ≠ ∞ := max_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hv0)
  refine ⟨X.toReal, ENNReal.toReal_nonneg, fun n hn t ht htD γ hγ => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set φ : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (((1 + max s 0) ^ (-γ)) ^ 2)
  have hφ : Antitone φ := fun s s' hs => by
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
  have hφn : ∀ ω : EuclideanSpace ℝ (Fin d), φ ‖ω‖ = ENNReal.ofReal (((1 + ‖ω‖) ^ (-γ)) ^ 2) := fun ω => by
    simp only [φ]; rw [max_eq_left (norm_nonneg ω)]
  have hev : ∀ ω, P.f P.θ0 P.η0 (-ω) = P.f P.θ0 P.η0 ω := fun ω => by
    unfold ScoreFam_56b.f; rw [P.even _ P.θ0_mem _ P.η0_mem]
  have h := gdhs_d_ball (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (fun ω => ENNReal.ofReal (P.f P.θ0 P.η0 ω) * christK_55e (P.f P.θ0 P.η0) 0 t ω)
    ((by fun_prop : Measurable fun ω => ENNReal.ofReal (P.f P.θ0 P.η0 ω)).mul measurable_christK_55e) hφ
    (ENNReal.ofReal Cd) ENNReal.ofReal_ne_top hn0
    (fun ω => hCd _ hfm P.f0_int (P.f_pos _ _) hev (fun ω ζ => by
      have := peetre_upper_abs hc0 P.lo P.hi ω (ω - ζ); rwa [sub_sub_cancel] at this) ht htD ω)
    (mass_56b hfm P.f0_int (P.f_pos _ _) hev ht)
  rw [← muT_eq_56b hfm, finrank_euclideanSpace_fin] at h
  simp only [hφn] at h
  refine h.trans ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hX, one_div]
  refine mul_le_mul_right ?_ _
  have hc : Continuous fun ω : EuclideanSpace ℝ (Fin d) => ((1 + ‖ω‖) ^ (-γ)) ^ 2 :=
    ((continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by linarith [norm_nonneg ω] : (0 : ℝ) < 1 + ‖ω‖).ne').pow 2
  rw [ofReal_integral_eq_lintegral_ofReal (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (Eventually.of_forall fun ω => sq_nonneg _)]
  exact lintegral_mono_set ball_subset_closedBall

/-! ### Monotonicity in the sets -/

lemma F1_mono_56b {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {t : ∀ n : ℕ, Fin n → EuclideanSpace ℝ (Fin d)}
    {r : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ} {𝒰 𝒱 : ℕ → Set (Fin q → ℝ)} {H K : Set N} {c C : ℝ}
    (h : F1_56b f₀ t r 𝒰 H c C) (h1 : ∀ᶠ n in atTop, 𝒱 n ⊆ 𝒰 n) (h2 : K ⊆ H) : F1_56b f₀ t r 𝒱 K c C := by
  filter_upwards [h, h1] with n hn hs u hu η hη using hn u (hs hu) η (h2 hη)
lemma F2_mono_56b {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {t : ∀ n : ℕ, Fin n → EuclideanSpace ℝ (Fin d)}
    {r : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ} {H K : Set N}
    (h : F2_56b f₀ t r H) (h2 : K ⊆ H) : F2_56b f₀ t r K := fun T ε hε => by
  filter_upwards [h T ε hε] with n hn u hu η hη a using hn u hu η (h2 hη) a
lemma E_mono_56b {r : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ} {𝒰 𝒱 : ℕ → Set (Fin q → ℝ)} {H K H' : Set N}
    {M : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ} (h : E_56b r 𝒰 H H' M) (h1 : ∀ᶠ n in atTop, 𝒱 n ⊆ 𝒰 n) (h2 : K ⊆ H) :
    E_56b r 𝒱 K H' M := by
  filter_upwards [h, h1] with n hn hs
  exact ⟨fun ω => (hn.1 ω).mono (prod_mono_left hs), fun u hu η hη => hn.2 u (hs hu) η (h2 hη)⟩
lemma N_mono_56b {r : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ} {𝒰 𝒱 : ℕ → Set (Fin q → ℝ)} {H K : Set N}
    {M : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {γ C : ℝ} (h : N_56b r 𝒰 H M γ C) (h1 : ∀ᶠ n in atTop, 𝒱 n ⊆ 𝒰 n)
    (h2 : K ⊆ H) : N_56b r 𝒱 K M γ C := by
  filter_upwards [h, h1] with n hn hs u hu η hη using hn u (hs hu) η (h2 hη)

end MLEJets.Verify56b

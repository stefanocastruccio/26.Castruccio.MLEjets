import MLEJets.Bridge.VerPK_56b
import MLEJets.Bridge.VerUnknown_56b

/-!
# `pa-lem:verify` (supp/part1.tex), every clause

`ScoreFam_56b` = `ass:ellip` and the parts of `ass:score`(a) common to both cases, on `U × H'` bounded open convex;
`KnownB_56b`, `UnknownB_56b` = the bounds for the jet coordinates. The design `T_n` consists of `n` distinct points of the
bounded set `D`; `I_n` is the Fisher information about `ϑ` at `(ϑ₀,η₀)` (`infoK_56b`), in centred coordinates when the
smoothness is unknown (`infoU_56b`, score `s_β + 2L_n`); `Δ` is diagonal and positive, given by its diagonal.

* **`pa_lem_verify_known_paper_56b`** (smoothness known):
  1. (i), (ii) ⇒ (F1)-(F5), (E), (N), (B) on `Δ⁻¹(U-ϑ₀) × H_∘`, `μ = μ_T`, `M_a = C_*Δ_{aa}m_a`, `w' = w_{γ'}`;
  2. with `ass:ident` for the norming `Δ`: (P), (K), and again (F1)-(F5), (E), (N), (B), with `Uₙ = Δ⁻¹(Θ-ϑ₀)`,
     `𝒰ₙ = Δ⁻¹(Θ₁-ϑ₀)`, `H_∘ = H`;
  3. `ass:info` ⇒ (i), (ii) for `Δ = diag(I_n)^{-1/2}`.
* **`pa_lem_verify_unknown_paper_56b`** (smoothness unknown):
  1. (i)-(iii) ⇒ (F1)-(F5), (E), (N), (B) on `𝒰ₙ × H_∘`, `𝒰ₙ` the image of `{ϑ ∈ U : |β-β₀| < C₀/L_n}`,
     `M_a = C_*Δ_{aa}m_a(1+|ω|)^{κ_n}`, `κ_n = C_*C₀/L_n`, `w' = w_{γ''}`, any `γ'' ∈ (d/2,γ')`;
  2. `ass:info` ⇒ (i)-(iii) for `Δ = diag(I_n)^{-1/2}`.

The orders of the jet coordinates satisfy `γ_a ≤ d/2` (the definition of a jet coordinate); this is used only for `ass:info`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Verify56b

open MeasureTheory Filter Topology Set GaussianLean MLEJets.Wendland MLEJets.TrSigmaR55e Metric Matrix
open GaussianLean.Skeleton.LK (EigBdd quad HypP cubeHull)
open scoped ENNReal

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `I_n`, known smoothness: the scores are `∂_a log f` at `(ϑ₀,η₀)`. -/
def infoK_56b (P : ScoreFam_56b q N d) (t : ∀ n : ℕ, Fin n → E) (n : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  infoMat_56b (P.f P.θ0 P.η0) (fun a ω => du_56b (fun v e => P.ℓ v e ω) a P.θ0 P.η0) (t n)

/-- `I_n` in centred coordinates: the scores are `∂_a log f` (`a ≠ β`) and `∂_β log f + 2L_n`. -/
def infoU_56b (P : ScoreFam_56b q N d) (iβ : Fin q) (t : ∀ n : ℕ, Fin n → E) (n : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  infoMat_56b (P.f P.θ0 P.η0) (fun a ω => du_56b (fun v e => P.ℓ v e ω) a P.θ0 P.η0 +
    if a = iβ then 2 * Lsc_56b d n else 0) (t n)

/-- `ΔIΔ`, `Δ` diagonal. -/
def normed_56b (Δ : Fin q → ℝ) (I : Matrix (Fin q) (Fin q) ℝ) : Matrix (Fin q) (Fin q) ℝ := diagonal Δ * I * diagonal Δ

/-- (F1), (E), (N) pass to smaller `𝒰ₙ`. -/
lemma LkBase_mono_56b {P : ScoreFam_56b q N d} {t : ∀ n : ℕ, Fin n → E} {par : ℕ → (Fin q → ℝ) → (Fin q → ℝ)}
    {𝒰 𝒱 : ℕ → Set (Fin q → ℝ)} {Hc : Set N} {M : ℕ → Fin q → E → ℝ} {γ : ℝ} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    {c₁ C₁ C₄ C₅ : ℝ} (h : LkBase_56b P t par 𝒰 Hc M γ Γ c₁ C₁ C₄ C₅) (hs : ∀ n, 𝒱 n ⊆ 𝒰 n) :
    LkBase_56b P t par 𝒱 Hc M γ Γ c₁ C₁ C₄ C₅ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hs' := Eventually.of_forall (f := atTop) hs
  exact ⟨F1_mono_56b h1 hs' subset_rfl, h2, h3, h4, h5, E_mono_56b h6 hs' subset_rfl, N_mono_56b h7 hs' subset_rfl, h8⟩

/-- **`pa-lem:verify`, smoothness known**; see the module docstring. -/
theorem pa_lem_verify_known_paper_56b [Nontrivial E] (P : ScoreFam_56b q N d) {γ : Fin q → ℝ} (hB : P.KnownB_56b γ)
    {D : Set E} (hD : Bornology.IsBounded D) {t : ∀ n : ℕ, Fin n → E} (ht : ∀ n, Function.Injective (t n))
    (htD : ∀ n j, t n j ∈ D) :
    -- 1. (F1)-(F5), (E), (N), (B)
    (∀ (Hc : Set N), Hc ⊆ P.H' → IsCompact Hc → Convex ℝ Hc → P.η0 ∈ Hc →
      ∀ Δ : ℕ → Fin q → ℝ, (∀ᶠ n in atTop, ∀ a, 0 < Δ n a) →
      EigBdd (fun n => normed_56b (Δ n) (infoK_56b P t n)) → (∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) →
      (∃ C, ∀ᶠ n : ℕ in atTop, ∀ a, Δ n a ^ 2 *
        ∫ ω in closedBall (0 : E) ((n : ℝ) ^ (1 / (d : ℝ))), ((1 + ‖ω‖) ^ (-γ a)) ^ 2 ≤ C) →
      ∃ Cs c₁ C₁ C₄ C₅ : ℝ, 0 < Cs ∧ 0 < c₁ ∧
        LkBase_56b P t (fun n => locK_56b P.θ0 (Δ n)) (fun n => {u | locK_56b P.θ0 (Δ n) u ∈ P.U}) Hc
          (fun n a ω => Cs * (Δ n a * (1 + ‖ω‖) ^ (-γ a))) P.γ' (fun n => normed_56b (Δ n) (infoK_56b P t n)) c₁ C₁ C₄ C₅) ∧
    -- 2. (P), (K) under `ass:ident`
    (∀ [FiniteDimensional ℝ N] (Δ : ℕ → Fin q → ℝ), (∀ᶠ n in atTop, ∀ a, 0 < Δ n a) →
      EigBdd (fun n => normed_56b (Δ n) (infoK_56b P t n)) → (∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) →
      (∃ C, ∀ᶠ n : ℕ in atTop, ∀ a, Δ n a ^ 2 *
        ∫ ω in closedBall (0 : E) ((n : ℝ) ^ (1 / (d : ℝ))), ((1 + ‖ω‖) ^ (-γ a)) ^ 2 ≤ C) →
      ∀ (Θ Θ₁ : Set (Fin q → ℝ)), IsCompact Θ → Θ ∈ 𝓝 P.θ0 → Θ ⊆ interior Θ₁ → IsCompact Θ₁ → Convex ℝ Θ₁ → Θ₁ ⊆ P.U →
      ∀ (H H₁ : Set N), H ⊆ P.H' → IsCompact H → Convex ℝ H → P.η0 ∈ H → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty →
      (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ,
        c * ‖fun a => (θ a - P.θ0 a) / Δ n a‖ ^ 2 - C ≤ klD_56b P (t n) θ P.θ0) →
      HypP (fun n => {u | locK_56b P.θ0 (Δ n) u ∈ Θ}) (fun n => {u | locK_56b P.θ0 (Δ n) u ∈ Θ₁}) H H₁ P.η0 ∧
      (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ {u | locK_56b P.θ0 (Δ n) u ∈ Θ},
        c * ‖u‖ ^ 2 - C ≤ klD_56b P (t n) (locK_56b P.θ0 (Δ n) u) P.θ0 ∧
        c * ‖u‖ ^ 2 - C ≤ klD_56b P (t n) P.θ0 (locK_56b P.θ0 (Δ n) u)) ∧
      ∃ Cs c₁ C₁ C₄ C₅ : ℝ, 0 < Cs ∧ 0 < c₁ ∧
        LkBase_56b P t (fun n => locK_56b P.θ0 (Δ n)) (fun n => {u | locK_56b P.θ0 (Δ n) u ∈ Θ₁}) H
          (fun n a ω => Cs * (Δ n a * (1 + ‖ω‖) ^ (-γ a))) P.γ' (fun n => normed_56b (Δ n) (infoK_56b P t n)) c₁ C₁ C₄ C₅) ∧
    -- 3. `ass:info ⇒ (i), (ii)`
    ((∀ a, 2 * γ a ≤ d) →
      (∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ a,
        c * ∫ ω in closedBall (0 : E) ((n : ℝ) ^ (1 / (d : ℝ))), ((1 + ‖ω‖) ^ (-γ a)) ^ 2 ≤ infoK_56b P t n a a) →
      (∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : Fin q → ℝ,
        c * (x ⬝ᵥ x) ≤ quad (normed_56b (fun a => 1 / √(infoK_56b P t n a a)) (infoK_56b P t n)) x) →
      (∀ᶠ n in atTop, ∀ a, 0 < 1 / √(infoK_56b P t n a a)) ∧
      EigBdd (fun n => normed_56b (fun a => 1 / √(infoK_56b P t n a a)) (infoK_56b P t n)) ∧
      (∀ a, Tendsto (fun n => 1 / √(infoK_56b P t n a a)) atTop (𝓝 0)) ∧
      ∃ C, ∀ᶠ n : ℕ in atTop, ∀ a, (1 / √(infoK_56b P t n a a)) ^ 2 *
        ∫ ω in closedBall (0 : E) ((n : ℝ) ^ (1 / (d : ℝ))), ((1 + ‖ω‖) ^ (-γ a)) ^ 2 ≤ C) := by
  refine ⟨fun Hc hHc _ _ hη0 Δ hΔ0 hΓ hΔt hΔ2 => verify_known_56b P hB hD ht htD hHc hη0 hΔ0 hΓ hΔt hΔ2, ?_, ?_⟩
  · intro _ Δ hΔ0 hΓ hΔt hΔ2 Θ Θ₁ hΘc hΘ hΘ1 _ hΘ1v hΘ1U H H₁ hHH hHc hHv hη0 hH₁ hH₁c hH₁n hKL
    obtain ⟨Cs, c₁, C₁, C₄, C₅, hCs, hc₁, h⟩ := verify_known_56b P hB hD ht htD hHH hη0 hΔ0 hΓ hΔt hΔ2
    obtain ⟨h1, h2⟩ := verify_PK_56b P hB ht hΔ0 hΔt hΘc hΘ hΘ1 hΘ1v hΘ1U hHc hHv hη0 hH₁ hH₁c hH₁n hKL hc₁ h.1
    exact ⟨h1, h2, Cs, c₁, C₁, C₄, C₅, hCs, hc₁, LkBase_mono_56b h fun n u hu => hΘ1U hu⟩
  · intro hγ h1 h2
    obtain ⟨k1, k2, k3, C, -, k4⟩ := info_gen_56b (I := infoK_56b P t)
      (fun n => infoMat_psd_56b P.f0_int (P.f_pos _ _) (ht n)) (fun a => env_tendsto_56b (hB.γ_nonneg a) (hγ a)) h1 h2
    exact ⟨k1, k2, k3, C, k4⟩

/-- `∫_{|ω|≤n^{1/d}}m_β² ≥ |B₁|n`. -/
lemma envβ_lower_56b [Nontrivial E] (iβ : Fin q) (γ : Fin q → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    volume.real (ball (0 : E) 1) * n ≤
      ∫ ω in closedBall (0 : E) ((n : ℝ) ^ (1 / (d : ℝ))), mU_56b iβ γ n iβ ω ^ 2 := by
  have hd : (0 : ℝ) < d := by
    have := Module.finrank_pos (R := ℝ) (M := E)
    rw [finrank_euclideanSpace_fin] at this; exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmc : Continuous fun ω : E => mU_56b iβ γ n iβ ω ^ 2 := by
    unfold mU_56b
    simp only [ite_true]
    refine (continuous_const.add (Continuous.abs (Continuous.log ((continuous_const.add continuous_norm).mul continuous_const)
      fun ω => ?_))).pow 2
    have : (0 : ℝ) < 1 + ‖ω‖ := by linarith [norm_nonneg ω]
    exact (mul_pos this (Real.rpow_pos_of_pos hn0 _)).ne'
  have h1 : ∀ ω : E, 1 ≤ mU_56b iβ γ n iβ ω ^ 2 := fun ω => by
    unfold mU_56b
    simp only [ite_true]
    exact one_le_pow₀ (by linarith [abs_nonneg (Real.log ((1 + ‖ω‖) * (n : ℝ) ^ (-(1 / (d : ℝ)))))])
  have h2 : volume.real (closedBall (0 : E) ((n : ℝ) ^ (1 / (d : ℝ)))) = volume.real (ball (0 : E) 1) * n := by
    rw [Measure.real, Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, one_div_mul_cancel hd.ne',
      Real.rpow_one, mul_comm]
    rfl
  rw [← h2]
  have h3 : ∫ _ω in closedBall (0 : E) ((n : ℝ) ^ (1 / (d : ℝ))), (1 : ℝ) =
      volume.real (closedBall (0 : E) ((n : ℝ) ^ (1 / (d : ℝ)))) := by simp
  rw [← h3]
  exact setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (hmc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) measurableSet_closedBall fun ω _ => h1 ω

/-- **`pa-lem:verify`, smoothness unknown**; see the module docstring. -/
theorem pa_lem_verify_unknown_paper_56b [Nontrivial E] (P : ScoreFam_56b q N d) {iτ iβ : Fin q} {γ : Fin q → ℝ}
    (hB : P.UnknownB_56b iτ iβ γ) {D : Set E} (hD : Bornology.IsBounded D) {t : ∀ n : ℕ, Fin n → E}
    (ht : ∀ n, Function.Injective (t n)) (htD : ∀ n j, t n j ∈ D) :
    -- 1. (F1)-(F5), (E), (N), (B)
    (∀ (Hc : Set N), Hc ⊆ P.H' → IsCompact Hc → Convex ℝ Hc → P.η0 ∈ Hc →
      ∀ Δ : ℕ → Fin q → ℝ, (∀ᶠ n in atTop, ∀ a, 0 < Δ n a) →
      EigBdd (fun n => normed_56b (Δ n) (infoU_56b P iβ t n)) → (∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) →
      (∃ C, ∀ᶠ n : ℕ in atTop, ∀ a, Δ n a ^ 2 *
        ∫ ω in closedBall (0 : E) ((n : ℝ) ^ (1 / (d : ℝ))), mU_56b iβ γ n a ω ^ 2 ≤ C) →
      (∃ C, ∀ᶠ n : ℕ in atTop, Δ n iβ ≤ C * (n : ℝ) ^ (-(1 / 2) : ℝ)) →
      (∃ C, ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (mU_56b iβ γ n iβ ω ^ 4) ∂(muT_55e (P.f P.θ0 P.η0) 0 (t n)) ≤
        ENNReal.ofReal (C * n)) →
      (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ j k, j ≠ k → (n : ℝ) ^ (-C) ≤ dist (t n j) (t n k)) →
      ∀ C0' : ℝ, 0 < C0' → ∀ γ'' : ℝ, (d : ℝ) / 2 < γ'' → γ'' < P.γ' →
      ∃ Cs c₁ C₁ C₄ C₅ : ℝ, 0 < Cs ∧ 0 < c₁ ∧
        LkBase_56b P t (fun n => locC_56b iτ iβ (Lsc_56b d n) P.θ0 (Δ n))
          (fun n => {u | locC_56b iτ iβ (Lsc_56b d n) P.θ0 (Δ n) u ∈
            {θ | θ ∈ P.U ∧ |θ iβ - P.θ0 iβ| < C0' / Lsc_56b d n}}) Hc
          (fun n a ω => Cs * (Δ n a * mU_56b iβ γ n a ω * (1 + ‖ω‖) ^ (Cs * C0' / Lsc_56b d n))) γ''
          (fun n => normed_56b (Δ n) (infoU_56b P iβ t n)) c₁ C₁ C₄ C₅) ∧
    -- 2. `ass:info ⇒ (i)-(iii)`
    ((∀ a, 2 * γ a ≤ d) →
      (∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ a,
        c * ∫ ω in closedBall (0 : E) ((n : ℝ) ^ (1 / (d : ℝ))), mU_56b iβ γ n a ω ^ 2 ≤ infoU_56b P iβ t n a a) →
      (∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : Fin q → ℝ,
        c * (x ⬝ᵥ x) ≤ quad (normed_56b (fun a => 1 / √(infoU_56b P iβ t n a a)) (infoU_56b P iβ t n)) x) →
      (∃ C, ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (mU_56b iβ γ n iβ ω ^ 4) ∂(muT_55e (P.f P.θ0 P.η0) 0 (t n)) ≤
        ENNReal.ofReal (C * n)) →
      (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ j k, j ≠ k → (n : ℝ) ^ (-C) ≤ dist (t n j) (t n k)) →
      (∀ᶠ n in atTop, ∀ a, 0 < 1 / √(infoU_56b P iβ t n a a)) ∧
      EigBdd (fun n => normed_56b (fun a => 1 / √(infoU_56b P iβ t n a a)) (infoU_56b P iβ t n)) ∧
      (∀ a, Tendsto (fun n => 1 / √(infoU_56b P iβ t n a a)) atTop (𝓝 0)) ∧
      (∃ C, ∀ᶠ n : ℕ in atTop, ∀ a, (1 / √(infoU_56b P iβ t n a a)) ^ 2 *
        ∫ ω in closedBall (0 : E) ((n : ℝ) ^ (1 / (d : ℝ))), mU_56b iβ γ n a ω ^ 2 ≤ C) ∧
      (∃ C, ∀ᶠ n : ℕ in atTop, 1 / √(infoU_56b P iβ t n iβ iβ) ≤ C * (n : ℝ) ^ (-(1 / 2) : ℝ)) ∧
      (∃ C, ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (mU_56b iβ γ n iβ ω ^ 4) ∂(muT_55e (P.f P.θ0 P.η0) 0 (t n)) ≤
        ENNReal.ofReal (C * n)) ∧
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ j k, j ≠ k → (n : ℝ) ^ (-C) ≤ dist (t n j) (t n k)) := by
  refine ⟨?_, ?_⟩
  · intro Hc hHc _ _ hη0 Δ hΔ0 hΓ hΔt ⟨C, hC⟩ hΔβ hm4 hsep C0' hC0' γ'' h1 h2
    refine verify_unknown_56b P hB hD ht htD hHc hη0 hΔ0 hΓ hΔt ⟨C, ?_⟩ hΔβ hm4 hsep hC0' h1 h2
    filter_upwards [hC] with n hn a ha
    have := hn a
    simpa only [mU_56b, ite_eq_right ha] using this
  · intro hγ h1 h2 hm4 hsep
    have hv : 0 < volume.real (ball (0 : E) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    have hJ : ∀ a, Tendsto (fun n : ℕ => ∫ ω in closedBall (0 : E) ((n : ℝ) ^ (1 / (d : ℝ))), mU_56b iβ γ n a ω ^ 2)
        atTop atTop := fun a => by
      by_cases ha : a = iβ
      · subst ha
        exact tendsto_atTop_mono' _ ((eventually_ge_atTop 1).mono fun n hn => envβ_lower_56b a γ hn)
          (tendsto_natCast_atTop_atTop.const_mul_atTop hv)
      · simp only [mU_56b, ite_eq_right ha]
        exact env_tendsto_56b (hB.γ_nonneg a) (hγ a)
    obtain ⟨k1, k2, k3, C, -, k4⟩ := info_gen_56b (I := infoU_56b P iβ t)
      (fun n => infoMat_psd_56b P.f0_int (P.f_pos _ _) (ht n)) hJ h1 h2
    refine ⟨k1, k2, k3, ⟨C, k4⟩, ?_, hm4, hsep⟩
    obtain ⟨c, hc, h1⟩ := h1
    have hcv := mul_pos hc hv
    refine ⟨1 / √(c * volume.real (ball (0 : E) 1)), ?_⟩
    filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h3 : c * volume.real (ball (0 : E) 1) * n ≤ infoU_56b P iβ t n iβ iβ := by
      refine le_trans ?_ (hn iβ)
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (envβ_lower_56b iβ γ hn1) hc.le
    rw [Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow, ← one_div, one_div_mul_one_div, ← Real.sqrt_mul hcv.le]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (mul_pos hcv hn0)) (Real.sqrt_le_sqrt h3)

end MLEJets.Verify56b

#print axioms MLEJets.Verify56b.pa_lem_verify_known_paper_56b
#print axioms MLEJets.Verify56b.pa_lem_verify_unknown_paper_56b

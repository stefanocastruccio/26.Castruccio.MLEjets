import MLEJets.Bridge.SemiparNoiseBundle_52f
import AsymptoticStats.Rates.Slutsky

/-!
# `thm:semipar`(a) with measurement error: the same norming `Δₙ`

`thm:semipar`(a): "the model is locally asymptotically normal in `ϑ` with the same `Δₙ` and, to first order, the same
`Γₙ` as the working family at `(ϑ₀,η₀)`". The 52f noisy semipar statements use the natural norming of the `h*`-model,
`Δ⋆ₙ = diag(I⋆ₙ)^{-1/2}`. Here:

* `augN_c1_raw_52f`: `ΔₐΔ_b(I⋆ - I)_{ab} → 0` with the working family's natural norming `Δ` (`thm:lk-main`(c1));
* `semipar_noisy_law_working_52f`: the limit law of the working ML on the working scale `Δₙ`, along subsequences
  with the working `Γₙ → Γ` (Slutsky with `diag(Δ⋆/Δ) → I`); bundle `semipar_noise_paper_full_52f`;
* **`augN_natΔ_ratio_52f`**: `Δ⋆ₙₐ/Δₙₐ → 1` for every coordinate (jet terms and noise variance), so the two normings
  agree to first order (the limit law is restated on the scale `Δ` in `semipar_noisy_law_working_52f`; the
  expansion is not restated on that scale). `augN_c1_raw_52f` is the "same `Γₙ` to first order": `Δ I⋆ Δ − Δ I Δ → 0` entrywise.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {r' : ℕ} (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')

include hσ in
/-- **`thm:lk-main`(c1) for the `h*`-model against the working family, raw form**: with the working family's natural
norming `Δ`, `ΔₐΔ_b(I⋆ₙ - Iₙ)_{ab} → 0` (`I⋆` the information of `ϑ ↦ f_{ϑ,η₀}(1+h*)` at the truth). -/
theorem augN_c1_raw_52f (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hjet : P.JetInfoLower K x σ0sq) :
    ∀ a b, Tendsto (fun n => P.natΔ K x σ0sq n a * P.natΔ K x σ0sq n b *
      ((P.augN A hs).rawInfo K x σ0sq n a b - P.rawInfo K x σ0sq n a b)) atTop (𝓝 0) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  set PA := P.augN A hs
  set P' := PA.rebase (P.augN_slice_mem A hs)
  have hraw : P'.rawInfo K x σ0sq = P.rawInfo K x σ0sq := P.augN_rebase_rawInfo K x σ0sq A hs
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  set Δ := P.natΔ K x σ0sq
  have hΔp := P.natΔ_pos K x σ0sq
  have hst := P'.noisy_stab_eta_52f K x Δ hΔp σ0sq hσ (P2Atoms.triv (q + 1) r' K) hU hd hD hxD hK1 hΔ0 hnJ hnE
    (η := PA.η0) PA.η0_mem
  have hc1 := hst.1
  set C' := P'.noisyCov K x Δ hΔp σ0sq hσ
  set CA := PA.noisyCov K x Δ hΔp σ0sq hσ
  have hinfo1 : ∀ n a b, (C'.toModel (P2Atoms.triv (q + 1) r' K)).Γn n PA.η0 a b =
      Δ n a * Δ n b * PA.rawInfo K x σ0sq n a b := fun n a b => by
    rw [(C'.isCovModel (P2Atoms.triv (q + 1) r' K)).Γn_eq_info n PA.η0]
    show C'.covData.info n PA.η0 a b = _
    rw [PA.covData_rebase_info K x Δ hΔp σ0sq hσ (P.augN_slice_mem A hs) n PA.η0]
    have h := CA.covData_info (P2Atoms.triv (q + 1) r' K) n a b
    rw [PA.noisy_info_eq K x σ0sq hσ Δ hΔp (P2Atoms.triv (q + 1) r' K) n] at h
    exact h
  have hinfo0 : ∀ n a b, (C'.toModel (P2Atoms.triv (q + 1) r' K)).Γn n
      (C'.toModel (P2Atoms.triv (q + 1) r' K)).η0 a b = Δ n a * Δ n b * P.rawInfo K x σ0sq n a b := fun n a b => by
    rw [(C'.isCovModel (P2Atoms.triv (q + 1) r' K)).Γn_eq_info n _]
    have h := C'.covData_info (P2Atoms.triv (q + 1) r' K) n a b
    rw [P'.noisy_info_eq K x σ0sq hσ Δ hΔp (P2Atoms.triv (q + 1) r' K) n, hraw] at h
    exact h
  have h3 : ∀ a b, Tendsto (fun n => Δ n a * Δ n b * (PA.rawInfo K x σ0sq n a b - P.rawInfo K x σ0sq n a b))
      atTop (𝓝 0) := fun a b => by
    have h : Tendsto (fun n => (C'.toModel (P2Atoms.triv (q + 1) r' K)).Γn n PA.η0 a b -
        (C'.toModel (P2Atoms.triv (q + 1) r' K)).Γn n (C'.toModel (P2Atoms.triv (q + 1) r' K)).η0 a b)
        atTop (𝓝 0) := by
      simpa using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hc1 a) b
    refine h.congr fun n => ?_
    show (C'.toModel (P2Atoms.triv (q + 1) r' K)).Γn n PA.η0 a b -
      (C'.toModel (P2Atoms.triv (q + 1) r' K)).Γn n (C'.toModel (P2Atoms.triv (q + 1) r' K)).η0 a b = _
    rw [hinfo1, hinfo0]; ring
  exact h3

include hσ in
/-- **The same norming to first order**: `Δ⋆ₙₐ/Δₙₐ → 1` for every coordinate `a` (jet terms and noise variance), where
`Δ⋆ = diag(I⋆)^{-1/2}` is the natural norming of the `h*`-model and `Δ = diag(I)^{-1/2}` that of the working family. -/
theorem augN_natΔ_ratio_52f (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hjet : P.JetInfoLower K x σ0sq) (a : Fin (q + 1)) :
    Tendsto (fun n => (P.augN A hs).natΔ K x σ0sq n a / P.natΔ K x σ0sq n a) atTop (𝓝 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have h3 := P.augN_c1_raw_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK hjet a a
  -- `I_{aa} > 0` eventually
  have hpos : ∀ᶠ n in atTop, 0 < P.rawInfo K x σ0sq n a a := by
    refine Fin.lastCases ?_ (fun j => ?_) a
    · have hee := P.rawInfo_ee_tendsto K x σ0sq hσ hD hxD hK
      have hKp : ∀ᶠ n in atTop, 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) :=
        (hK.eventually_gt_atTop 0).mono fun n hn => by positivity
      filter_upwards [hee.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), hKp] with n h1 h2
      have := (div_pos_iff.1 h1)
      rcases this with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exact absurd h2 (not_lt.2 h.le)
    · obtain ⟨cl, hcl, hlow⟩ := P.hinfo_of_jetInfoLower K x σ0sq hjet
      filter_upwards [hlow, (P.Jε_tendsto K hK j (hγd j)).eventually_gt_atTop 0] with n h1 h2
      exact lt_of_lt_of_le (mul_pos hcl h2) (h1 j)
  -- `I⋆_{aa}/I_{aa} → 1`
  have hrat : Tendsto (fun n => (P.augN A hs).rawInfo K x σ0sq n a a / P.rawInfo K x σ0sq n a a) atTop (𝓝 1) := by
    have h := h3.add_const 1
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [hpos] with n hn
    have hsq := P.natΔ_sq K x σ0sq hn
    rw [← sq, hsq]
    field_simp
    ring
  have hposA : ∀ᶠ n in atTop, 0 < (P.augN A hs).rawInfo K x σ0sq n a a := by
    filter_upwards [hrat.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), hpos] with n h1 h2
    have := mul_pos h1 h2
    rwa [div_mul_cancel₀ _ h2.ne'] at this
  have hsqrt : Tendsto (fun n => (Real.sqrt ((P.augN A hs).rawInfo K x σ0sq n a a / P.rawInfo K x σ0sq n a a))⁻¹)
      atTop (𝓝 1) := by
    have := ((Real.continuous_sqrt.tendsto 1).comp hrat).inv₀ (by simp)
    simpa using this
  refine hsqrt.congr' ?_
  filter_upwards [hpos, hposA] with n h1 h2
  simp only [natΔ, h1, h2, ↓reduceIte]
  rw [Real.sqrt_div' _ h1.le]
  field_simp

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(c), limit law on the WORKING family's scale**: under the hypotheses of `semipar_noisy_full_52f` and
`ass:infoeps` of the working family at its truth (`hjet`), every working maximum likelihood estimator
(`H₁ = {ι(η*,0)}` or `ι(H × {0})`, `σ_ε² ∈ S`) with a measurable `ϑ̂^ε` satisfies
`Δₙ⁻¹(ϑ̂^ε − ϑ^ε₀) ⇒ N(0,Γ⁻¹)` under `P⋆` along every subsequence on which the working family's
`Γₙ = Γₙ(ϑ₀,η₀)` (natural norming `Δₙ`) converges to `Γ`. Here `Δₙ⁻¹(ϑ̂^ε − ϑ^ε₀)` is
`(Δ⋆ₙₐ/Δₙₐ)·(ϑ̂ in the local coordinates of the h*-model)`, coordinatewise. -/
theorem semipar_noisy_law_working_52f (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.JetInfoLower K x σ0sq)
    (hjetA : (P.augN A hs).JetInfoLower K x σ0sq)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') {ηs : P2Vec r} (hηs : ηs ∈ H)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ u ∈ (P.augN A hs).noisyLocSetS ((P.augN A hs).natΔ K x σ0sq) σ0sq Θ Sσ n, c * ‖u‖ ^ 2 - C₀ ≤
        ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
          hσ).covData.klM n u (P.augN A hs).η0) :
    let X := ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
      hσ).covData.toExper
    let XP := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ∀ H₁ ∈ ({{A.ι (ηs, 0)}, A.ι '' (H ×ˢ {0})} : Set (Set (P2Vec r'))),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq)
          ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ).K n)) → (Fin (q + 1) → ℝ) × P2Vec r',
      MaxSel X.L (Pb X (P.augN A hs).η0) ((P.augN A hs).noisyLocSetS ((P.augN A hs).natΔ K x σ0sq) σ0sq Θ Sσ) H₁ S →
      (∀ n, Measurable fun ω => (S n ω).1) →
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
        Tendsto (fun k => XP.Γ (φ k) P.η0) atTop (𝓝 Γ) →
        TendstoInDistribution (fun k ω => WithLp.toLp 2 (fun a => (P.augN A hs).natΔ K x σ0sq (φ k) a /
            P.natΔ K x σ0sq (φ k) a * (S (φ k) ω).1 a)) atTop id
          (fun k => Pb ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq)
            ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper (P.augN A hs).η0 (φ k))
          (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  intro X XP H₁ hH₁ S hS hSm φ Γ hφ hΓ
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hρ1 : ∀ a, Tendsto (fun n => (P.augN A hs).natΔ K x σ0sq n a / P.natΔ K x σ0sq n a) atTop (𝓝 1) :=
    fun a => P.augN_natΔ_ratio_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK hjet a
  have hc1 := P.augN_c1_raw_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK hjet
  have eA : ∀ n a b, X.Γ n (P.augN A hs).η0 a b = (P.augN A hs).natΔ K x σ0sq n a *
      (P.augN A hs).natΔ K x σ0sq n b * (P.augN A hs).rawInfo K x σ0sq n a b := fun n a b => by
    have h := ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
      hσ).covData_info (P2Atoms.triv (q + 1) r' K) n a b
    rw [(P.augN A hs).noisy_info_eq K x σ0sq hσ _ _ (P2Atoms.triv (q + 1) r' K) n] at h
    exact h
  have eP : ∀ n a b, XP.Γ n P.η0 a b =
      P.natΔ K x σ0sq n a * P.natΔ K x σ0sq n b * P.rawInfo K x σ0sq n a b := fun n a b => by
    have h := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData_info
      (P2Atoms.triv (q + 1) r K) n a b
    rw [P.noisy_info_eq K x σ0sq hσ _ _ (P2Atoms.triv (q + 1) r K) n] at h
    exact h
  have alg : ∀ u v u' v' t : ℝ, u ≠ 0 → v ≠ 0 → u' * v' * t = u' / u * (v' / v) * (u * v * t) :=
    fun u v u' v' t hu hv => by
      rw [show u' / u * (v' / v) * (u * v * t) = u' * v' * t * (u * u⁻¹) * (v * v⁻¹) by ring,
        mul_inv_cancel₀ hu, mul_inv_cancel₀ hv]; ring
  have hΓA : Tendsto (fun k => X.Γ (φ k) (P.augN A hs).η0) atTop (𝓝 Γ) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have hP : Tendsto (fun k => P.natΔ K x σ0sq (φ k) a * P.natΔ K x σ0sq (φ k) b *
        P.rawInfo K x σ0sq (φ k) a b) atTop (𝓝 (Γ a b)) := by
      have h := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hΓ a) b
      exact h.congr fun k => eP (φ k) a b
    have hc := (hc1 a b).comp hφ.tendsto_atTop
    have hsum := hP.add hc
    rw [add_zero] at hsum
    have hr := ((hρ1 a).comp hφ.tendsto_atTop).mul ((hρ1 b).comp hφ.tendsto_atTop)
    rw [one_mul] at hr
    have hall := hr.mul hsum
    rw [one_mul] at hall
    refine hall.congr fun k => ?_
    show _ = X.Γ (φ k) (P.augN A hs).η0 a b
    rw [eA, alg (P.natΔ K x σ0sq (φ k) a) (P.natΔ K x σ0sq (φ k) b) ((P.augN A hs).natΔ K x σ0sq (φ k) a)
      ((P.augN A hs).natΔ K x σ0sq (φ k) b) ((P.augN A hs).rawInfo K x σ0sq (φ k) a b)
      (P.natΔ_pos K x σ0sq _ a).ne' (P.natΔ_pos K x σ0sq _ b).ne']
    simp only [Function.comp_apply]
    ring
  have hfull := P.semipar_noisy_full_52f K x σ0sq hσ A hs hU hd hγd hK hD hxD hjetA hJ hHc hHv hη₀ hH hηs hΘ hΘU
    hSc hSpos hS0 hkl
  have hlaw := ((hfull.2.2 H₁ hH₁ S hS).2.2 hSm) φ Γ hφ hΓA
  have hdiag : Tendsto (fun k => Matrix.diagonal (fun a => (P.augN A hs).natΔ K x σ0sq (φ k) a /
      P.natΔ K x σ0sq (φ k) a)) atTop (𝓝 (Matrix.diagonal (fun _ => (1 : ℝ)))) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    by_cases hab : a = b
    · subst hab; simpa [Function.comp_def] using (hρ1 a).comp hφ.tendsto_atTop
    · simp [Matrix.diagonal_apply_ne _ hab]
  have h2 := AsymptoticStats.TendstoInDistribution.matrix_mulVec_of_tendsto hlaw hdiag
  have e1 : (fun k ω => WithLp.toLp 2 (fun a => (P.augN A hs).natΔ K x σ0sq (φ k) a /
      P.natΔ K x σ0sq (φ k) a * (S (φ k) ω).1 a)) = fun k ω => Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal (fun a => (P.augN A hs).natΔ K x σ0sq (φ k) a / P.natΔ K x σ0sq (φ k) a))
      (WithLp.toLp 2 ((S (φ k) ω).1)) := by
    funext k ω
    rw [Matrix.toEuclideanCLM_toLp]
    congr 1
    funext a
    rw [Matrix.mulVec_diagonal]
  have e2 : (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (fun _ : Fin (q + 1) => (1 : ℝ)))
      (id ω)) = (id : EuclideanSpace ℝ (Fin (q + 1)) → EuclideanSpace ℝ (Fin (q + 1))) := by
    funext ω
    rw [Matrix.diagonal_one, map_one]
    rfl
  rw [e1]
  rw [e2] at h2
  exact h2

end P1ScoreFamily

end

end MLEJets.Bridge

namespace MLEJets.Bridge

/-- **`thm:semipar`, measurement-error branches (ii), (iii)**: `semipar_noise_paper_52f` and the
working-family norming: (c1) against the working family (`augN_c1_raw_52f`), `Δ⋆/Δ → 1` (`augN_natΔ_ratio_52f`), and
the limit law of the working ML on the working family's scale `Δₙ`, along subsequences with the working family's
`Γₙ → Γ` (`semipar_noisy_law_working_52f`). The posterior clause is not included. -/
theorem semipar_noise_paper_full_52f :
    (type_of% @semipar_noise_paper_52f) ∧
    (type_of% @P1ScoreFamily.augN_c1_raw_52f) ∧
    (type_of% @P1ScoreFamily.augN_natΔ_ratio_52f) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_law_working_52f) :=
  ⟨@semipar_noise_paper_52f, @P1ScoreFamily.augN_c1_raw_52f, @P1ScoreFamily.augN_natΔ_ratio_52f,
    @P1ScoreFamily.semipar_noisy_law_working_52f⟩

end MLEJets.Bridge

import MLEJets.Bridge.DensityLower_56f
import MLEJets.Bridge.DensityJitter_56f
import MLEJets.Bridge.DensityRandom_56f
import MLEJets.Bridge.PropNl_53x

/-!
# `prop:density` (`supp/part2.tex`)

* `density_two_sided_56f`: (c), first sentence.
* `noisyBar_56f`: `Ī̃_n`, jet block `Ĩ^ρ_n`, noise entry `n/(2σ_ε⁴)`, zero cross entries; **`density_uniform_56f`**: (c), second sentence,
  `Δ_n(I_n-Ī̃_n)Δ_n → 0`, `Δ_n = diag(I_n)^{-1/2}`, for `ρ ≡ 1/|D|`.
* **`prop_density_paper_56f`**: parts (a)–(c). (Part (d): `jitter_nlequi_56f`, `random_nlequi_56f`; `prop_density_jitter_56f` and
  `prop_density_random_56f` put them together with (c).)

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.P1ScoreLocal'

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.R1 GaussianLean.Taper MLEJets.NlMass MLEJets.Part1Lower MLEJets.DensCounterR56f MLEJets.DensityR56f

variable {q r d : ℕ} (P : P1ScoreLocal' q (P2Vec r) d) (σ0sq : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `Ī̃_n`: jet block `Ĩ^ρ_n`, noise entry `n/(2σ_ε⁴)`, zero cross entries. -/
def noisyBar_56f (D : Set E) (ρ : E → ℝ) (n : ℕ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := Matrix.of fun a b =>
  Fin.lastCases (motive := fun _ => ℝ) (Fin.lastCases (motive := fun _ => ℝ) ((n : ℝ) / (2 * σ0sq ^ 2)) (fun _ => 0) b)
    (fun i => Fin.lastCases (motive := fun _ => ℝ) 0 (fun j => P.whittleRho_56f σ0sq D ρ n i j) b) a

lemma max_rho_pos_56f {s : ℝ} {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume D).toReal) {ρ : E → ℝ} {m : ℕ} {rr : ℕ → ℝ}
    {Kn : ℕ → ℕ} {x : ∀ n : ℕ, Fin (Kn n) → E} (h : AssNlequi_56f s D ρ m rr x) :
    0 < sSup (ρ '' closure D) ∧ ∀ y ∈ closure D, ρ y ≤ sSup (ρ '' closure D) := by
  obtain ⟨cρ, hcρ, hρ⟩ := h.rho_pos
  have hDne : (closure D).Nonempty := by
    rw [closure_nonempty_iff, ← Set.ne_empty_iff_nonempty]
    rintro rfl; simp at hvol
  have hρp : ∀ y ∈ closure D, ρ y ≤ sSup (ρ '' closure D) := fun y hy =>
    le_csSup (hD.isCompact_closure.image_of_continuousOn h.rho_cont).bddAbove (mem_image_of_mem _ hy)
  obtain ⟨y, hy⟩ := hDne
  exact ⟨hcρ.trans_le ((hρ y hy).trans (hρp y hy)), hρp⟩

/-- **`prop:density`(c), first sentence.** -/
theorem density_two_sided_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d) (hnd : P.NlNondegAt_53x) (hlg : P.LogGrad_56f) {D : Set E}
    (hD : Bornology.IsBounded D) (hvol : 0 < (volume D).toReal) (hfr : volume (frontier D) = 0)
    {ρ : E → ℝ} {m : ℕ} {rr : ℕ → ℝ} {Kn : ℕ → ℕ} {x : ∀ n : ℕ, Fin (Kn n) → E}
    (hKn : Tendsto Kn atTop atTop) (h : AssNlequi_56f P.s D ρ m rr x) :
    ∀ θ > (0 : ℝ), ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
      (1 - θ) * (v ⬝ᵥ (P.whittleRho_56f σ0sq D ρ (Kn n) *ᵥ v)) ≤ v ⬝ᵥ (P.jetInfo_53x Kn x σ0sq n *ᵥ v) ∧
      v ⬝ᵥ (P.jetInfo_53x Kn x σ0sq n *ᵥ v) ≤ (1 + θ) * (v ⬝ᵥ (P.whittleLevel_56f σ0sq D (sSup (ρ '' closure D)) (Kn n) *ᵥ v)) := by
  intro θ hθ
  have hNr := (band_56f h hKn hd P.s_gt one_pos).2.1
  simp only [one_mul] at hNr
  filter_upwards [P.density_lower_56f σ0sq hσ hd hγd hnd hlg hD hvol hfr hKn h θ hθ,
    P.density_upper_56f hσ hd hγd hnd hD hvol hfr hKn x h.mem h.r_pos hNr (max_rho_pos_56f hD hvol h).1 h.E2 θ hθ] with n h1 h2 v
  exact ⟨h1 v, h2 v⟩

/-- The jet diagonal of `I_n` has the order of `ass:infoeps` under `ass:nlequi`. -/
theorem jetDiag_ge_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d) (hnd : P.NlNondegAt_53x) (hlg : P.LogGrad_56f) {D : Set E}
    (hD : Bornology.IsBounded D) (hvol : 0 < (volume D).toReal) (hfr : volume (frontier D) = 0)
    {ρ : E → ℝ} {m : ℕ} {rr : ℕ → ℝ} {Kn : ℕ → ℕ} {x : ∀ n : ℕ, Fin (Kn n) → E}
    (hKn : Tendsto Kn atTop atTop) (h : AssNlequi_56f P.s D ρ m rr x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ a, 0 < P.Jε_53x Kn n a ∧
      c * P.Jε_53x Kn n a ≤ P.rawInfo_53x Kn x σ0sq n (Fin.castSucc a) (Fin.castSucc a) := by
  classical
  obtain ⟨cρ, hcρ, hρ⟩ := h.rho_pos
  obtain ⟨hϱ, hρp⟩ := max_rho_pos_56f hD hvol h
  set ϱ := sSup (ρ '' closure D)
  obtain ⟨CM, hCM, hb⟩ := P.sumb_le_56f σ0sq hσ hd hγd hnd hϱ (M := 1) one_pos
  set V := volume.real (closedBall (0 : E) 1) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set cD := (volume D).toReal * (cρ / ϱ) ^ 2 with hcD
  have hcD0 : 0 < cD := by positivity
  set c := 1 / 2 * (1 / (2 * (2 * Real.pi) ^ d) * cD) * (V + CM)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c, hc0, ?_⟩
  have hNt : Tendsto (fun n => (Kn n : ℝ) ^ P.s⁻¹) atTop atTop :=
    ((tendsto_rpow_atTop (inv_pos.2 (P.s_pos_56f hd))).comp tendsto_natCast_atTop_atTop).comp hKn
  filter_upwards [hKn.eventually hb, hKn.eventually (P.sumsq_small_56f σ0sq hσ hd hγd hnd hϱ 1 one_pos),
    P.density_lower_56f σ0sq hσ hd hγd hnd hlg hD hvol hfr hKn h (1 / 2) (by norm_num), hKn.eventually_ge_atTop 1,
    hNt.eventually_ge_atTop 1] with n h1 h2 h3 hn1 hN1 a
  set N := (Kn n : ℝ) ^ P.s⁻¹
  have hwc : Continuous fun ω : E => (1 + ‖ω‖) ^ (-(2 * P.γ a)) :=
    (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'
  have hwi : ∀ R : ℝ, IntegrableOn (fun ω : E => (1 + ‖ω‖) ^ (-(2 * P.γ a))) (closedBall 0 R) := fun R =>
    hwc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have e0 : P.Jε_53x Kn n a = ∫ ω in closedBall (0 : E) N, (1 + ‖ω‖) ^ (-(2 * P.γ a)) := by
    unfold Jε_53x
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => by positivity) hwc.aestronglyMeasurable]
  have hpos : 0 < P.Jε_53x Kn n a := by
    rw [e0, setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun ω => by positivity) (hwi N)]
    have : Function.support (fun ω : E => (1 + ‖ω‖) ^ (-(2 * P.γ a))) = univ := by
      ext ω; simp only [Function.mem_support, mem_univ, iff_true]; positivity
    rw [this, univ_inter]
    exact measure_closedBall_pos _ _ (by linarith)
  refine ⟨hpos, ?_⟩
  set v : Fin q → ℝ := Pi.single a 1 with hv
  have hsum : ∀ F : Fin q → ℝ, ∑ b, v b ^ 2 * F b = F a := fun F => by
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [v, Pi.single_apply, hb]) (by simp)]; simp [v]
  have hsum1 : ∑ b, v b ^ 2 = 1 := by simpa using hsum fun _ => 1
  have h1' := h1 v
  rw [hsum, one_mul] at h1'
  have h2' := h2 v
  rw [hsum1, one_mul] at h2'
  set J := P.Jl_56f σ0sq ϱ (Kn n) v with hJ
  change 1 ≤ J at h2'
  have hJε : P.Jε_53x Kn n a ≤ (V + CM) * J := by
    have h4 : ∫ ω in closedBall (0 : E) N, (1 + ‖ω‖) ^ (-(2 * P.γ a)) ≤
        (∫ ω in closedBall (0 : E) 1, (1 + ‖ω‖) ^ (-(2 * P.γ a))) + ∫ ω in (closedAnnulus 1 N : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ a)) := by
      have hai : IntegrableOn (fun ω : E => (1 + ‖ω‖) ^ (-(2 * P.γ a))) (closedAnnulus 1 N) :=
        hwc.continuousOn.integrableOn_compact (closedAnnulus_isCompact _ _)
      have h5 : ∫ ω in closedBall (0 : E) N, (1 + ‖ω‖) ^ (-(2 * P.γ a)) ≤
          ∫ ω in closedBall (0 : E) 1 ∪ (closedAnnulus 1 N : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ a)) := by
        refine setIntegral_mono_set ((hwi 1).union hai) (Eventually.of_forall fun ω => by positivity) (Eventually.of_forall ?_)
        intro ω hω
        by_cases h6 : ‖ω‖ ≤ 1
        · exact Or.inl (mem_closedBall_zero_iff.2 h6)
        · exact Or.inr ⟨(not_le.1 h6).le, mem_closedBall_zero_iff.1 hω⟩
      refine h5.trans ?_
      have h7 := integral_mono_measure (f := fun ω : E => (1 + ‖ω‖) ^ (-(2 * P.γ a))) (Measure.restrict_union_le (μ := volume) (closedBall (0 : E) 1) (closedAnnulus 1 N))
        (Eventually.of_forall fun ω => by positivity)
        (Integrable.add_measure (μ := volume.restrict (closedBall (0 : E) 1)) (ν := volume.restrict (closedAnnulus 1 N : Set E)) (hwi 1) hai)
      rwa [integral_add_measure (hwi 1) hai] at h7
    have h8 : ∫ ω in closedBall (0 : E) 1, (1 + ‖ω‖) ^ (-(2 * P.γ a)) ≤ V := by
      have h9 : ∫ ω in closedBall (0 : E) 1, (1 + ‖ω‖) ^ (-(2 * P.γ a)) ≤ ∫ ω in closedBall (0 : E) 1, (1 : ℝ) := by
        refine setIntegral_mono_on (hwi 1) (integrableOn_const measure_closedBall_lt_top.ne) isClosed_closedBall.measurableSet fun ω _ => ?_
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [P.γ_nonneg a])
      rwa [setIntegral_const, smul_eq_mul, mul_one] at h9
    rw [bSqP_eq] at h1'
    rw [e0]
    calc _ ≤ V + CM * J := h4.trans (add_le_add h8 h1')
      _ ≤ _ := by nlinarith
  have h10 := h3 v
  rw [(P.quad_rho_56f σ0sq hσ hd hn1 hD h.rho_cont hcρ hρ hρp hϱ v).2] at h10
  -- the second inequality of `rho_reduce_56f`, with no cubes
  have h11 := (P.rho_reduce_56f σ0sq hσ hd hn1 hD h.rho_cont hcρ hρ hρp hϱ (η := 1) (δ := volume.real D) (L := 1) one_pos measureReal_nonneg one_pos
    (I := ∅) (ρm := fun _ => 1) (by simp) (by simp) (by simp) v).2
  have hquad : v ⬝ᵥ (P.jetInfo_53x Kn x σ0sq n *ᵥ v) = P.rawInfo_53x Kn x σ0sq n (Fin.castSucc a) (Fin.castSucc a) := by
    simp [v, jetInfo_53x]
  rw [hquad] at h10
  refine le_trans ?_ h10
  calc c * P.Jε_53x Kn n a ≤ c * ((V + CM) * J) := mul_le_mul_of_nonneg_left hJε hc0.le
    _ = 1 / 2 * (1 / (2 * (2 * Real.pi) ^ d) * (cD * J)) := by simp only [c]; field_simp
    _ ≤ (1 - 1 / 2) * (1 / (2 * (2 * Real.pi) ^ d) * ∫ y in D, P.Jl_56f σ0sq (ρ y) (Kn n) v) := by
        have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        rw [this]; gcongr

lemma rawInfo_symm_56f (Kn : ℕ → ℕ) (x : ∀ n : ℕ, Fin (Kn n) → E) (n : ℕ) (a b : Fin (q + 1)) :
    P.rawInfo_53x Kn x σ0sq n a b = P.rawInfo_53x Kn x σ0sq n b a := by
  have key : ∀ A B C : Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ, (A * B * A * C).trace = (A * C * A * B).trace := fun A B C => by
    rw [Matrix.mul_assoc (A * B), Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact congrArg (· / 2) (key _ _ _)

/-- `Ĩ^ρ_n = Ĩ^{(ϱ)}_n` for `ρ ≡ ϱ` on `D̄` (`D` not assumed measurable). -/
lemma whittleRho_const_cl_56f (D : Set E) {ρ : E → ℝ} {ϱ : ℝ} (hρ : ∀ x ∈ closure D, ρ x = ϱ) (n : ℕ) :
    P.whittleRho_56f σ0sq D ρ n = P.whittleLevel_56f σ0sq D ϱ n := by
  ext a b
  simp only [whittleRho_56f, whittleLevel_56f, Matrix.of_apply]
  have hcl : ∀ᵐ x ∂(volume.restrict D), x ∈ closure D :=
    ae_restrict_of_ae_restrict_of_subset subset_closure (ae_restrict_mem isClosed_closure.measurableSet)
  have e : ∫ x in D, ∫ ω : E, P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) * P.locFrac_56f σ0sq n (ρ x) ω ^ 2 =
      ∫ _x in D, ∫ ω : E, P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) * P.locFrac_56f σ0sq n ϱ ω ^ 2 :=
    integral_congr_ae (hcl.mono fun x hx => by simp only [hρ x hx])
  rw [e, setIntegral_const, smul_eq_mul, Measure.real]
  ring

lemma whittleRho_symm_56f (D : Set E) (ρ : E → ℝ) (n : ℕ) (a b : Fin q) : P.whittleRho_56f σ0sq D ρ n a b = P.whittleRho_56f σ0sq D ρ n b a := by
  simp only [whittleRho_56f, Matrix.of_apply]
  congr 2; ext x; congr 1; ext ω; ring

/-- Entries of a symmetric matrix from its quadratic form. -/
lemma _root_.MLEJets.DensityR56f.entry_le_56f {q : ℕ} {X : Matrix (Fin q) (Fin q) ℝ} (hX : ∀ a b, X a b = X b a) {θ : ℝ}
    (h : ∀ w : Fin q → ℝ, |w ⬝ᵥ (X *ᵥ w)| ≤ θ * ∑ a, w a ^ 2) (a b : Fin q) : |X a b| ≤ θ := by
  classical
  have hq : ∀ s : ℝ, (Pi.single a 1 + s • Pi.single b 1 : Fin q → ℝ) ⬝ᵥ (X *ᵥ (Pi.single a 1 + s • Pi.single b 1)) =
      X a a + 2 * s * X a b + s ^ 2 * X b b := by
    intro s
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, mulVec_single_one, single_one_dotProduct,
      col_apply, smul_eq_mul]
    rw [hX b a]; ring
  have hn : ∀ s : ℝ, ∑ i, (Pi.single a 1 + s • Pi.single b 1 : Fin q → ℝ) i ^ 2 = 1 + 2 * s * (if a = b then 1 else 0) + s ^ 2 := by
    intro s
    have : ∀ i, (Pi.single a 1 + s • Pi.single b 1 : Fin q → ℝ) i ^ 2 =
        (if i = a then 1 else 0) + 2 * s * (if i = a then (if a = b then 1 else 0) else 0) + s ^ 2 * (if i = b then 1 else 0) := by
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases h1 : i = a <;> by_cases h2 : i = b <;> simp [h1, h2] <;> (try subst h1) <;> (try subst h2) <;> simp_all <;> ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp
  have h1 := h (Pi.single a 1 + (1 : ℝ) • Pi.single b 1)
  have h2 := h (Pi.single a 1 + (-1 : ℝ) • Pi.single b 1)
  rw [hq, hn] at h1 h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

set_option maxHeartbeats 1000000 in
/-- **`prop:density`(c), second sentence**: `ρ ≡ 1/|D|` on `D̄`: `Δ_n(I_n-Ī̃_n)Δ_n → 0` for `(ϑ,σ_ε²)`, `Δ_n = diag(I_n)^{-1/2}`. -/
theorem density_uniform_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d) (hnd : P.NlNondegAt_53x) (hlg : P.LogGrad_56f) {D : Set E}
    (hD : Bornology.IsBounded D) (hvol : 0 < (volume D).toReal) (hfr : volume (frontier D) = 0)
    {ρ : E → ℝ} {m : ℕ} {rr : ℕ → ℝ} {Kn : ℕ → ℕ} {x : ∀ n : ℕ, Fin (Kn n) → E}
    (hKn : Tendsto Kn atTop atTop) (h : AssNlequi_56f P.s D ρ m rr x) (hunif : ∀ y ∈ closure D, ρ y = 1 / (volume D).toReal) :
    Tendsto (fun n => diagonal (fun a => (Real.sqrt (P.rawInfo_53x Kn x σ0sq n a a))⁻¹) *
      (P.rawInfo_53x Kn x σ0sq n - P.noisyBar_56f σ0sq D ρ (Kn n)) *
      diagonal (fun a => (Real.sqrt (P.rawInfo_53x Kn x σ0sq n a a))⁻¹)) atTop (𝓝 0) := by
  classical
  have hKr : Tendsto (fun n => ((Kn n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hKn
  obtain ⟨c, hc, hdiag⟩ := P.jetDiag_ge_56f σ0sq hσ hd hγd hnd hlg hD hvol hfr hKn h
  obtain ⟨-, hee, -, hcor, -⟩ := P.nlnoise_local_53x hσ hd hD Kn x h.mem hKr
  have hsSup : sSup (ρ '' closure D) = 1 / (volume D).toReal := by
    have hne : (closure D).Nonempty := by
      rw [closure_nonempty_iff, ← Set.ne_empty_iff_nonempty]; rintro rfl; simp at hvol
    rw [Set.image_congr hunif, hne.image_const, csSup_singleton]
  have hconst : ∀ n, P.whittleLevel_56f σ0sq D (sSup (ρ '' closure D)) n = P.whittleRho_56f σ0sq D ρ n := fun n =>
    (P.whittleRho_const_cl_56f σ0sq D (fun y hy => by rw [hunif y hy, hsSup]) n).symm
  have h2s := P.density_two_sided_56f σ0sq hσ hd hγd hnd hlg hD hvol hfr hKn h
  simp only [hconst] at h2s
  have hee_pos : ∀ᶠ n in atTop, 0 < P.rawInfo_53x Kn x σ0sq n (Fin.last q) (Fin.last q) := by
    filter_upwards [hee.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)), hKr.eventually_gt_atTop 0] with n h1 h2
    have hν : 0 < ((Kn n : ℕ) : ℝ) / (2 * σ0sq ^ 2) := by positivity
    exact (div_pos_iff_of_pos_right hν).1 h1
  have hN0 : Tendsto (fun n => (((Kn n : ℕ) : ℝ) ^ P.s⁻¹) ^ d / ((Kn n : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hs := P.s_pos_56f hd
    have h1 : 0 < 1 - d / P.s := by rw [sub_pos, div_lt_one hs]; exact P.s_gt
    refine ((tendsto_rpow_neg_atTop h1).comp hKr).congr' ((hKr.eventually_gt_atTop 0).mono fun n hn => ?_)
    simp only [Function.comp]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
    nth_rewrite 3 [← Real.rpow_one ((Kn n : ℕ) : ℝ)]
    rw [← Real.rpow_sub hn]; congr 1; field_simp; ring
  have happ : ∀ n a b, (diagonal (fun a => (Real.sqrt (P.rawInfo_53x Kn x σ0sq n a a))⁻¹) *
      (P.rawInfo_53x Kn x σ0sq n - P.noisyBar_56f σ0sq D ρ (Kn n)) *
      diagonal (fun a => (Real.sqrt (P.rawInfo_53x Kn x σ0sq n a a))⁻¹)) a b =
      (Real.sqrt (P.rawInfo_53x Kn x σ0sq n a a))⁻¹ * (P.rawInfo_53x Kn x σ0sq n a b - P.noisyBar_56f σ0sq D ρ (Kn n) a b) *
        (Real.sqrt (P.rawInfo_53x Kn x σ0sq n b b))⁻¹ := fun n a b => by
    rw [mul_diagonal, diagonal_mul, Matrix.sub_apply]
  have hcross : ∀ a : Fin q, Tendsto (fun n => (Real.sqrt (P.rawInfo_53x Kn x σ0sq n (Fin.castSucc a) (Fin.castSucc a)))⁻¹ *
      P.rawInfo_53x Kn x σ0sq n (Fin.castSucc a) (Fin.last q) *
      (Real.sqrt (P.rawInfo_53x Kn x σ0sq n (Fin.last q) (Fin.last q)))⁻¹) atTop (𝓝 0) := by
    intro a
    obtain ⟨C, hC, hev⟩ := hcor a (hγd a) ⟨c, hc, hdiag.mono fun n hn => (hn a).2⟩
    have h1 : Tendsto (fun n => Real.sqrt (C * ((((Kn n : ℕ) : ℝ) ^ P.s⁻¹) ^ d / ((Kn n : ℕ) : ℝ)))) atTop (𝓝 0) := by
      have := (hN0.const_mul C).sqrt
      rwa [mul_zero, Real.sqrt_zero] at this
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hev, hdiag] with n h2 h3
    have h4 : 0 ≤ P.rawInfo_53x Kn x σ0sq n (Fin.castSucc a) (Fin.castSucc a) := le_trans (mul_nonneg hc.le (h3 a).1.le) (h3 a).2
    rw [Real.sqrt_mul h4] at h2
    refine le_trans (le_of_eq ?_) h2
    rw [Real.norm_eq_abs]; congr 1
    rw [div_eq_mul_inv, mul_inv]; ring
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  simp only [happ]
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last =>
      have h1 := P2_density_noise_entry hee
      refine h1.congr' (hee_pos.mono fun n hn => ?_)
      simp only [noisyBar_56f, Matrix.of_apply, Fin.lastCases_last]
      have h2 := Real.mul_self_sqrt hn.le
      set Ie := P.rawInfo_53x Kn x σ0sq n (Fin.last q) (Fin.last q)
      have h3 : (Real.sqrt Ie)⁻¹ * (Real.sqrt Ie)⁻¹ = Ie⁻¹ := by rw [← mul_inv, h2]
      calc 1 - ((Kn n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / Ie = Ie⁻¹ * (Ie - (Kn n : ℝ) / (2 * σ0sq ^ 2)) := by field_simp
        _ = _ := by rw [← h3]; ring
    | cast j =>
      refine (hcross j).congr fun n => ?_
      simp only [noisyBar_56f, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, sub_zero]
      rw [P.rawInfo_symm_56f σ0sq Kn x n (Fin.last q) (Fin.castSucc j)]; ring
  | cast i =>
    induction b using Fin.lastCases with
    | last =>
      refine (hcross i).congr fun n => ?_
      simp only [noisyBar_56f, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, sub_zero]
    | cast j =>
      obtain ⟨cρ, hcρ, hρ⟩ := h.rho_pos
      obtain ⟨hϱ, hρp⟩ := max_rho_pos_56f hD hvol h
      -- the jet matrices, `0` where `K_n = 0`
      set Jm : ℕ → Matrix (Fin q) (Fin q) ℝ := fun n => if 1 ≤ Kn n then P.whittleRho_56f σ0sq D ρ (Kn n) else 0 with hJm
      have hJe : ∀ n, 1 ≤ Kn n → Jm n = P.whittleRho_56f σ0sq D ρ (Kn n) := fun n hn => ite_eq_left hn
      have hJps : ∀ n, (Jm n).PosSemidef := by
        intro n
        by_cases hn : 1 ≤ Kn n
        · rw [hJe n hn]
          refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
          · ext a b; simp only [conjTranspose_apply, star_trivial]; exact P.whittleRho_symm_56f σ0sq D ρ _ b a
          · simp only [star_trivial]
            rw [(P.quad_rho_56f σ0sq hσ hd hn hD h.rho_cont hcρ hρ hρp hϱ v).2]
            exact mul_nonneg (by positivity) (integral_nonneg fun y => P.Jl_nonneg_56f σ0sq _ _ v)
        · simp only [hJm, hn, ite_false]; exact Matrix.PosSemidef.zero
      have hIpos : ∀ᶠ n in atTop, ∀ a, 0 < P.jetInfo_53x Kn x σ0sq n a a := hdiag.mono fun n hn a =>
        lt_of_lt_of_le (mul_pos hc (hn a).1) (hn a).2
      have hU := P2_density_uniform_jet (Im := fun n => P.jetInfo_53x Kn x σ0sq n) (Jm := Jm) hJps hIpos
        (fun θ hθ => by filter_upwards [h2s θ hθ, hKn.eventually_ge_atTop 1] with n h1 h2 v; rw [hJe n h2]; exact (h1 v).2)
        (fun θ hθ => by filter_upwards [h2s θ hθ, hKn.eventually_ge_atTop 1] with n h1 h2 v; rw [hJe n h2]; exact (h1 v).1)
      rw [Metric.tendsto_atTop']
      intro ε hε
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hU (ε / 2) (by positivity)).and (hKn.eventually_ge_atTop 1))
      refine ⟨n₀, fun n hn => ?_⟩
      obtain ⟨h1, h2⟩ := hn₀ n hn.le
      have h3 := entry_le_56f (X := diagonal (fun a => (Real.sqrt (P.jetInfo_53x Kn x σ0sq n a a))⁻¹) *
        (P.jetInfo_53x Kn x σ0sq n - Jm n) * diagonal (fun a => (Real.sqrt (P.jetInfo_53x Kn x σ0sq n a a))⁻¹))
        (fun a b => by
          simp only [mul_diagonal, diagonal_mul, Matrix.sub_apply]
          rw [hJe n h2, P.whittleRho_symm_56f σ0sq D ρ _ a b, show P.jetInfo_53x Kn x σ0sq n a b = P.jetInfo_53x Kn x σ0sq n b a from
            P.rawInfo_symm_56f σ0sq Kn x n _ _]; ring) h1 i j
      simp only [mul_diagonal, diagonal_mul, Matrix.sub_apply] at h3
      rw [hJe n h2] at h3
      rw [Real.dist_eq]
      simp only [noisyBar_56f, Matrix.of_apply, Fin.lastCases_castSucc]
      show |_ - (0 : ℝ)| < ε
      rw [sub_zero]
      exact lt_of_le_of_lt h3 (by linarith)

end MLEJets.Bridge.P1ScoreLocal'

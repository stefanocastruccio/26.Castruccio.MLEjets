import MLEJets.Bridge.P2NoisyEta
import MLEJets.Bridge.P1ScoreModel
import GaussianLean.Matrices.BlockEigen

/-!
# Part 2: the eigenvalue bounds of `Γₙ(η)` on the noisy model (field (F4) at every `η ∈ H'`)

Paper: `sections/part2.tex`, `thm:part2`(b); supplement `supp/part2.tex`, `prop:nlorders`, `prop:nlnoise`.

`noisy_onestep_eta_paper` (`P2NoisyEta`) kept the eigenvalue bound `EigBdd Γₙ(η)` of the normed information at `η`
as a hypothesis. It is derived here from the three facts of the paper:

* the jet block of the information at `(ϑ₀,η)` is at least `c∑v_a²J^ε_{n,a}` (`prop:nlorders`, `nlorders_lower`
  through `noisy_nlPbInputs`, for the re-based family);
* `I_{n,aa} ≤ CJ^ε_{n,a}` for every jet coordinate on every design (`noisy_info_jet_le`), at `η₀` and at `η`;
* `I_{n,εε} ~ Kₙ/(2σ⁴)` and `|I_{n,aε}| ≤ C∫_{|ω|≤N_n}(1+|ω|)^{-γ_a}` (`noisy_nlnoise`), with the Cauchy–Schwarz bound
  `(∫_{|ω|≤N}w_γ)² ≤ |B_N|∫_{|ω|≤N}w_γ²` and `N_n^d/Kₙ → 0` (decoupling).

Contents:
* `eigBdd_of_block` (general): `EigBdd` of PSD matrices from a bounded diagonal, a lower bound on a block of
  codimension one, a lower bound on the remaining diagonal entry and vanishing cross entries.
* `sq_le_mul_of_forall_pos`, `setIntegral_sq_le` (general): the Cauchy–Schwarz bound on a set of finite measure via
  `f ≤ f²/(2t) + t/2`.
* `P1ScoreFamily.rawInfo_jet_le`, `rawInfo_ee_tendsto`, `rawInfo_cross_le`, `rawInfo_jet_lower`: the inputs on the
  noisy model, stated for any family (applied to `P` and to `P.rebase hη`).
* `noisy_info_eta_eq`: `Γₙ(η)ₐ_b = ΔₐΔ_b I^{(η)}_{n,ab}`, `I^{(η)}` the information of the re-based family.
* **`noisy_eigBdd_eta`**: `EigBdd Γₙ(η)` for the natural norming of the truth, every `η ∈ H'`.
* **`noisy_onestep_eta_paper'`**: `thm:part2`(b), one-step part, at every `η ∈ H'`, with the eigenvalue hypothesis
  discharged: beyond the paper's conditions at the truth and at `(ϑ₀,η)`, only `C²` in `θ` at `η`, the pilot and `Î`.
* `noisy_onestep_eta0_paper`: the same at `η₀`, with the paper's conditions at the truth only.
* `rawInfo_corr_sq_tendsto`, **`noisy_part2_a_ii`**: `thm:part2`(a)(ii) on every design: `I_{n,εε} ~ Kₙ/(2σ⁴)`, and
  for each jet term with `I_{n,jj} ≥ cJ^ε_{n,j}` the correlation with the noise variance tends to `0` and both
  efficient informations are the full ones up to `1+o(1)`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric GaussianLean.Skeleton.LK
open MLEJets.NlMass Module Set GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower
open scoped ENNReal

/-! ### General facts -/

/-- **Eigenvalue bounds from a block structure** (general): PSD matrices `Γₙ` with bounded diagonal, a lower bound
`c|v|²` on the block `{v_e = 0}`, `Γₙ,ₑₑ ≥ c` and `Γₙ,ₐₑ → 0` have eigenvalues in a fixed `[c', C']` eventually. -/
theorem eigBdd_of_block {q : ℕ} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (e : Fin q)
    (hpsd : ∀ᶠ n in atTop, (Γ n).PosSemidef)
    (hdiag : ∃ C₀ : ℝ, ∀ᶠ n in atTop, ∀ a, Γ n a a ≤ C₀)
    (hjet : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v e = 0 → c * ∑ i, v i ^ 2 ≤ v ⬝ᵥ (Γ n *ᵥ v))
    (hee : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ Γ n e e)
    (hcross : ∀ a, a ≠ e → Tendsto (fun n => Γ n a e) atTop (𝓝 0)) : EigBdd Γ := by
  obtain ⟨C₀, hC⟩ := hdiag
  obtain ⟨c1, hc1, hj⟩ := hjet
  obtain ⟨c2, hc2, he⟩ := hee
  set c := min c1 c2
  have hc : 0 < c := lt_min hc1 hc2
  set δ := c / (2 * ((q : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hsmall : 4 * q * δ ^ 2 ≤ c ^ 2 := by
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    simp only [δ, div_pow, mul_pow]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg c, mul_nonneg (mul_nonneg hq hq) (sq_nonneg c), mul_nonneg hq (sq_nonneg c)]
  have hcr : ∀ᶠ n in atTop, ∀ a, a ≠ e → |Γ n a e| ≤ δ := by
    refine eventually_all.2 fun a => ?_
    by_cases ha : a = e
    · exact Eventually.of_forall fun _ h => absurd ha h
    · have := (hcross a ha).abs
      simp only [abs_zero] at this
      exact (this.eventually (ge_mem_nhds hδ)).mono fun _ h _ => h
  refine ⟨c / 2, q * C₀, by positivity, ?_⟩
  filter_upwards [hpsd, hC, hj, he, hcr] with n hP hCn hjn hen hcrn
  intro u
  have hsym : ∀ i j, Γ n i j = Γ n j i := fun i j => by
    have := hP.isHermitian.apply i j; simpa using this.symm
  have hss : u ⬝ᵥ u = ∑ i, u i ^ 2 := by simp [dotProduct, sq]
  show c / 2 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Γ n *ᵥ u) ∧ u ⬝ᵥ (Γ n *ᵥ u) ≤ q * C₀ * (u ⬝ᵥ u)
  rw [hss]
  refine ⟨GaussianLean.block_quad_lower hsym e hc (fun v hv => le_trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hjn v hv))
    ((min_le_right _ _).trans hen) hcrn hsmall u, GaussianLean.psd_quad_le_of_diag_le hP hCn u⟩

/-- If `a ≤ b/(2t) + tc/2` for every `t > 0` (and `a, b, c ≥ 0`), then `a² ≤ bc`. -/
lemma sq_le_mul_of_forall_pos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 < t → a ≤ b / (2 * t) + t * c / 2) : a ^ 2 ≤ b * c := by
  rcases ha.lt_or_eq with ha' | ha'
  · rcases hc.lt_or_eq with hc' | hc'
    · have h1 := h (a / c) (div_pos ha' hc')
      have e1 : b / (2 * (a / c)) = b * c / (2 * a) := by field_simp
      have e2 : a / c * c / 2 = a / 2 := by field_simp
      rw [e1, e2] at h1
      have h2 : a / 2 ≤ b * c / (2 * a) := by linarith
      rw [le_div_iff₀ (by positivity)] at h2
      nlinarith
    · exfalso
      have h1 := h ((b + 1) / a) (by positivity)
      rw [← hc', mul_zero, zero_div, add_zero] at h1
      have e1 : b / (2 * ((b + 1) / a)) = a * (b / (2 * (b + 1))) := by field_simp
      rw [e1] at h1
      have : b / (2 * (b + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      nlinarith
  · rw [← ha']; nlinarith [mul_nonneg hb hc]

/-- **Cauchy–Schwarz on a ball** (general): `(∫_{B_R}(1+|ω|)^{-γ})² ≤ |B_R|∫_{B_R}(1+|ω|)^{-2γ}`. -/
lemma setIntegral_sq_le {d : ℕ} (R γ : ℝ) :
    (∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) R, (1 + ‖ω‖) ^ (-γ)) ^ 2 ≤
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) *
        ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) R, (1 + ‖ω‖) ^ (-(2 * γ)) := by
  set S := closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  have hpos : ∀ ω : EuclideanSpace ℝ (Fin d), 0 < 1 + ‖ω‖ := fun ω => by positivity
  have hcont : ∀ g : ℝ, Continuous fun ω : EuclideanSpace ℝ (Fin d) => (1 + ‖ω‖) ^ g := fun g =>
    (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (hpos ω).ne'
  have hint : ∀ g : ℝ, IntegrableOn (fun ω : EuclideanSpace ℝ (Fin d) => (1 + ‖ω‖) ^ g) S := fun g =>
    (hcont g).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hfin : volume S ≠ ∞ := measure_closedBall_lt_top.ne
  have hsq : ∀ ω : EuclideanSpace ℝ (Fin d), ((1 + ‖ω‖) ^ (-γ)) ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ)) := fun ω => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos ω).le]; ring_nf
  rw [mul_comm]
  refine sq_le_mul_of_forall_pos (setIntegral_nonneg measurableSet_closedBall fun ω _ => by positivity)
    (setIntegral_nonneg measurableSet_closedBall fun ω _ => by positivity) measureReal_nonneg fun t ht => ?_
  have hc : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) => t / 2) S := integrableOn_const hfin
  calc ∫ ω in S, (1 + ‖ω‖) ^ (-γ)
      ≤ ∫ ω in S, ((1 + ‖ω‖) ^ (-(2 * γ)) / (2 * t) + t / 2) := by
        refine integral_mono (hint _) (((hint _).div_const _).add hc) fun ω => ?_
        rw [← hsq ω]
        set f := (1 + ‖ω‖) ^ (-γ)
        rw [show f ^ 2 / (2 * t) + t / 2 = (f ^ 2 + t ^ 2) / (2 * t) by field_simp,
          le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (f - t)]
    _ = (∫ ω in S, (1 + ‖ω‖) ^ (-(2 * γ))) / (2 * t) + t * volume.real S / 2 := by
        rw [integral_add ((hint _).div_const _) hc, integral_div, setIntegral_const, smul_eq_mul]
        ring

/-! ### The inputs on the noisy model -/

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P1ScoreFamily

variable (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

lemma Jε_eq_integral (n : ℕ) (j : Fin q) :
    P.Jε K n j = ∫ ω in closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹), (1 + ‖ω‖) ^ (-(2 * P.γ j)) := by
  have hcont : Continuous fun ω : E => (1 + ‖ω‖) ^ (-(2 * P.γ j)) :=
    (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'
  have hint := hcont.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹))
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => by positivity) hint.aestronglyMeasurable]
  rfl

include hσ in
/-- **Jet upper bound** (`noisy_info_jet_le`, every design in a bounded set): `I_{n,jj} ≤ CJ^ε_{n,j}`. -/
theorem rawInfo_jet_le [Nontrivial E] {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    ∃ Cu : ℝ, 0 < Cu ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
      P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) ≤ Cu * P.Jε K n j := by
  obtain ⟨Cc, hCc, h⟩ := P.noisy_info_jet_le K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ
    (P2Atoms.triv (q + 1) r K) hD hxD
  refine ⟨Cc + 1, by linarith, (hK.eventually_ge_atTop 1).mono fun n hn j => ?_⟩
  have hn' : 1 ≤ K n := by exact_mod_cast hn
  have h1 := h n hn' j
  rw [P.noisy_info_eq K x σ0sq hσ _ (fun _ _ => one_pos) (P2Atoms.triv (q + 1) r K) n,
    show (2 * (P.s / 2))⁻¹ = P.s⁻¹ by ring] at h1
  have hJ : 0 ≤ P.Jε K n j := ENNReal.toReal_nonneg
  calc _ ≤ Cc * P.Jε K n j := h1
    _ ≤ (Cc + 1) * P.Jε K n j := by nlinarith

include hσ in
/-- **The noise variance** (`noisy_nlnoise`): `I_{n,εε}/(Kₙ/(2σ⁴)) → 1`. -/
theorem rawInfo_ee_tendsto [Nontrivial E] {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    Tendsto (fun n => P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) / (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)))
      atTop (𝓝 1) := by
  obtain ⟨-, -, hee, -⟩ := P.noisy_nlnoise K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ
    (P2Atoms.triv (q + 1) r K) hD hxD hK
  refine hee.congr fun n => ?_
  rw [P.noisy_info_eq K x σ0sq hσ _ (fun _ _ => one_pos) (P2Atoms.triv (q + 1) r K) n]
  rfl

include hσ in
/-- **The cross entries** (`noisy_nlnoise` with Cauchy–Schwarz): `I_{n,jε}² ≤ C|B_{N_n}|J^ε_{n,j}`. -/
theorem rawInfo_cross_le [Nontrivial E] {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    ∃ Cx : ℝ, 0 ≤ Cx ∧ ∀ j : Fin q, ∀ᶠ n in atTop,
      P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) ^ 2 ≤
        Cx * (volume.real (closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹)) * P.Jε K n j) := by
  obtain ⟨Cc, hCc, -, hcr⟩ := P.noisy_nlnoise K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ
    (P2Atoms.triv (q + 1) r K) hD hxD hK
  refine ⟨(Cc / (2 * σ0sq)) ^ 2, sq_nonneg _, fun j => (hcr j).mono fun n hn => ?_⟩
  rw [P.noisy_info_eq K x σ0sq hσ _ (fun _ _ => one_pos) (P2Atoms.triv (q + 1) r K) n] at hn
  set m1 := (P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD).menv1 n (Fin.castSucc j)
  have hm1 : m1 = ∫ ω in closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹), (1 + ‖ω‖) ^ (-P.γ j) := by
    have hcont : Continuous fun ω : E => (1 + ‖ω‖) ^ (-P.γ j) :=
      (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'
    have hint := hcont.continuousOn.integrableOn_compact (μ := volume)
      (isCompact_closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹))
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => by positivity) hint.aestronglyMeasurable]
    simp only [m1, P2CovData.P2NlMassHyp.menv1, noisyNlMassHyp, noisyγ, Fin.castSucc_ne_last, dite_false,
      Fin.castPred_castSucc]
    rw [show (2 * (P.s / 2))⁻¹ = P.s⁻¹ by ring]
    rfl
  have hCS := setIntegral_sq_le (d := d) (((K n : ℕ) : ℝ) ^ P.s⁻¹) (P.γ j)
  rw [← hm1, ← P.Jε_eq_integral K n j] at hCS
  have hm0 : 0 ≤ m1 := P2CovData.P2NlMassHyp.menv1_nonneg _ _ _
  have h2 : P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) ^ 2 ≤ (Cc / (2 * σ0sq) * m1) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hn 2
  calc _ ≤ (Cc / (2 * σ0sq) * m1) ^ 2 := h2
    _ = (Cc / (2 * σ0sq)) ^ 2 * m1 ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hCS (sq_nonneg _)

include hσ in
/-- **`prop:nlorders` on the noisy model, quasi-uniform designs, `v`-form**: `vᵀIₙv ≥ c∑_j v_j²J^ε_{n,j}` on the jet
span (`nlorders_lower` with `noisy_nlPbInputs`). -/
theorem rawInfo_jet_lower (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c * ∑ a, v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => P.Jε K n j) a : ℝ) ≤
        v ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ v) := by
  obtain ⟨Cg, hCg⟩ := hgrad
  have henv := envSys_pow_of_grad (s := fun b ω => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) hdiff P.Cℓ_nonneg
    (fun b ω => P.Dℓ_le_wP b ω) hCg (fun b => ⟨P.γ_nonneg b, by linarith [hγd b]⟩)
  obtain ⟨b2, Sf, τ, hin⟩ := P.noisy_nlPbInputs K x σ0sq hσ hd hγd hslow henv hbl hgr hDi hx hK hfill
  exact nlorders_lower hin

/-! ### `Γₙ(η)` on the noisy model -/

include hσ in
/-- **`Γₙ(η)` with the natural norming of the truth**: `Γₙ(η)ₐ_b = ΔₐΔ_b I^{(η)}_{n,ab}`, where `I^{(η)}` is the
information at the truth of the re-based family (the noisy information at `(ϑ₀,η)`). -/
theorem noisy_info_eta_eq {η : P2Vec r} (hη : η ∈ P.H') (n : ℕ) (a b : Fin (q + 1)) :
    (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.info n η a b =
      P.natΔ K x σ0sq n a * P.natΔ K x σ0sq n b * (P.rebase hη).rawInfo K x σ0sq n a b := by
  set C := P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ
  set C' := (P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ
  have hS := P.covData_rebase_Sig K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hη
  have hdS := P.covData_rebase_dSig K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hη
  have h1 : C.covData.info n η = C'.covData.info n C'.covData.η₀ := by
    simp only [CovData.info]; rw [hS, hdS]; rfl
  rw [h1, C'.covData_info (P2Atoms.triv (q + 1) r K) n a b,
    (P.rebase hη).noisy_info_eq K x σ0sq hσ _ (P.natΔ_pos K x σ0sq) (P2Atoms.triv (q + 1) r K) n]
  rfl

include hσ in
/-- **Field (F4) at every `η ∈ H'` on the noisy model** (`prop:nlorders` with `prop:nlnoise`): with the natural
norming `Δₙ = diag(Iₙ)^{-1/2}` of the truth, the normed information `Γₙ(η)` has eigenvalues in a fixed `[c,C]` for
all large `n`. Hypotheses: those of `noisy_lamMinimax_paper` (the paper's conditions at the truth, quasi-uniform
designs), and the conditions of `ass:nlnondeg` (`SlowVar`, the score-symbol gradient bounds, `b_a(K)²`, the Gram
condition) at the true parameter `(ϑ₀,η)`. -/
theorem noisy_eigBdd_eta (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {η : P2Vec r} (hη : η ∈ P.H')
    (hslowη : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 η ω))
    (hdiffη : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1))
    (hgradη : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hblη : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2)
    (hgrη : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 η ω (Pi.single b 1)) ^ 2) :
    EigBdd fun n => (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.info n η := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  set P' := P.rebase hη
  set C := P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ
  set I0 := P.rawInfo K x σ0sq
  set I1 := P'.rawInfo K x σ0sq
  set Δ := P.natΔ K x σ0sq
  have hJ : ∀ n j, P'.Jε K n j = P.Jε K n j := fun _ _ => rfl
  obtain ⟨c0, hc0, hlo0⟩ := P.noisy_hinfo K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill
  obtain ⟨c1, hc1, hlo1⟩ := P'.rawInfo_jet_lower K x σ0sq hσ hd hγd hslowη hdiffη hgradη hblη hgrη hDi hx hK hfill
  obtain ⟨Cu0, hCu0, hup0⟩ := P.rawInfo_jet_le K x σ0sq hσ hD hxD hK
  obtain ⟨Cu1, hCu1, hup1⟩ := P'.rawInfo_jet_le K x σ0sq hσ hD hxD hK
  have hee0 := P.rawInfo_ee_tendsto K x σ0sq hσ hD hxD hK
  have hee1 := P'.rawInfo_ee_tendsto K x σ0sq hσ hD hxD hK
  obtain ⟨Cx, hCx, hcr1⟩ := P'.rawInfo_cross_le K x σ0sq hσ hD hxD hK
  have hJpos : ∀ᶠ n in atTop, ∀ j, 0 < P.Jε K n j :=
    eventually_all.2 fun j => (P.Jε_tendsto K hK j (hγd j)).eventually_gt_atTop 0
  have hKpos : ∀ᶠ n in atTop, (0 : ℝ) < ((K n : ℕ) : ℝ) := hK.eventually_gt_atTop 0
  have hσ2 : 0 < 2 * σ0sq ^ 2 := by positivity
  -- `ν/2 ≤ I_εε ≤ 2ν`, `ν = Kₙ/(2σ⁴)`, at `η₀` and at `η`
  have hband : ∀ {f : ℕ → ℝ}, Tendsto (fun n => f n / (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2))) atTop (𝓝 1) →
      ∀ᶠ n in atTop, ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / 2 ≤ f n ∧
        f n ≤ 2 * (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)) := fun {f} hf => by
    filter_upwards [hf.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
      hKpos] with n hn hKn
    have hν : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) := by positivity
    obtain ⟨h1, h2⟩ := hn
    rw [lt_div_iff₀ hν] at h1
    rw [div_lt_iff₀ hν] at h2
    constructor <;> linarith
  have hb0 := hband hee0
  have hb1 := hband hee1
  have hpos0 : ∀ᶠ n in atTop, ∀ a, 0 < I0 n a a := by
    filter_upwards [hlo0, hJpos, hb0, hKpos] with n hl hJn hb hKn a
    rcases Fin.eq_castSucc_or_eq_last a with ⟨j, rfl⟩ | rfl
    · exact lt_of_lt_of_le (mul_pos hc0 (hJn j)) (hl j)
    · have : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / 2 := by positivity
      exact lt_of_lt_of_le this hb.1
  have hΔsq : ∀ᶠ n in atTop, ∀ a, Δ n a ^ 2 = (I0 n a a)⁻¹ :=
    hpos0.mono fun n h a => P.natΔ_sq K x σ0sq (h a)
  have hΓ : ∀ n a b, C.covData.info n η a b = Δ n a * Δ n b * I1 n a b := fun n a b =>
    P.noisy_info_eta_eq K x σ0sq hσ hη n a b
  have hdiagΓ : ∀ᶠ n in atTop, ∀ a, C.covData.info n η a a = I1 n a a / I0 n a a := by
    filter_upwards [hΔsq] with n h a
    rw [hΓ, show Δ n a * Δ n a * I1 n a a = Δ n a ^ 2 * I1 n a a by ring, h a, inv_mul_eq_div]
  refine eigBdd_of_block (Fin.last q) (Eventually.of_forall fun n => CovData.info_posSemidef _ n η) ?_ ?_ ?_ ?_
  · -- bounded diagonal
    refine ⟨max (Cu1 / c0) 4, ?_⟩
    filter_upwards [hdiagΓ, hpos0, hlo0, hup1, hb0, hb1, hKpos] with n hd' hp hl hu hb hb' hKn a
    rw [hd' a, div_le_iff₀ (hp a)]
    rcases Fin.eq_castSucc_or_eq_last a with ⟨j, rfl⟩ | rfl
    · have h1 := hu j
      rw [hJ] at h1
      have h2 := hl j
      have : Cu1 * P.Jε K n j ≤ Cu1 / c0 * I0 n (Fin.castSucc j) (Fin.castSucc j) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc0]; nlinarith
      calc I1 n _ _ ≤ Cu1 / c0 * I0 n _ _ := h1.trans this
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (hp _).le
    · calc I1 n (Fin.last q) (Fin.last q) ≤ 2 * (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)) := hb'.2
        _ ≤ 4 * I0 n (Fin.last q) (Fin.last q) := by linarith [hb.1]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hp _).le
  · -- the jet block
    refine ⟨c1 / Cu0, by positivity, ?_⟩
    filter_upwards [hlo1, hΔsq, hup0, hpos0] with n hl hsq hu hp v hv
    have hmat : C.covData.info n η = P2norm (Δ n) (I1 n) := by
      ext a b; rw [hΓ, P2norm_apply]; ring
    rw [hmat, P2norm_dot]
    refine le_trans ?_ (hl _ (by simp [hv]))
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rcases Fin.eq_castSucc_or_eq_last a with ⟨j, rfl⟩ | rfl
    · simp only [Fin.lastCases_castSucc]
      rw [hJ, mul_pow, hsq]
      have hpj := hp (Fin.castSucc j)
      have h1 : 1 / Cu0 ≤ (I0 n (Fin.castSucc j) (Fin.castSucc j))⁻¹ * P.Jε K n j := by
        rw [inv_mul_eq_div, le_div_iff₀ hpj, div_mul_eq_mul_div, one_mul, div_le_iff₀ hCu0]
        linarith [hu j]
      have h2 : c1 / Cu0 * v (Fin.castSucc j) ^ 2 =
          c1 * (1 / Cu0 * v (Fin.castSucc j) ^ 2) := by ring
      rw [h2, show (I0 n (Fin.castSucc j) (Fin.castSucc j))⁻¹ * v (Fin.castSucc j) ^ 2 * P.Jε K n j =
        (I0 n (Fin.castSucc j) (Fin.castSucc j))⁻¹ * P.Jε K n j * v (Fin.castSucc j) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) hc1.le
    · simp [hv]
  · -- the noise entry
    refine ⟨1 / 4, by norm_num, ?_⟩
    filter_upwards [hdiagΓ, hpos0, hb0, hb1] with n hd' hp hb hb'
    rw [hd' (Fin.last q), le_div_iff₀ (hp (Fin.last q))]
    linarith [hb.2, hb'.1]
  · -- the cross entries
    intro a ha
    obtain ⟨j, rfl⟩ : ∃ j, a = Fin.castSucc j := by
      rcases Fin.eq_castSucc_or_eq_last a with h | h
      · exact h
      · exact absurd h ha
    set H := P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD
    have hNd := H.Nd_div_K_tendsto hK
    set vB := (volume (ball (0 : E) 1)).toReal
    set B : ℕ → ℝ := fun n => 2 * Cx / c0 * (2 * σ0sq ^ 2) * vB * (H.Nd n / ((K n : ℕ) : ℝ))
    have hB : Tendsto B atTop (𝓝 0) := by
      have := hNd.const_mul (2 * Cx / c0 * (2 * σ0sq ^ 2) * vB)
      rw [mul_zero] at this
      exact this
    have hV : ∀ n, volume.real (closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹)) = H.Nd n * vB := fun n => by
      rw [measureReal_def, Measure.addHaar_closedBall volume 0 (by positivity), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
      simp only [H, P2CovData.P2NlMassHyp.Nd, noisyNlMassHyp]
      rw [show (2 * (P.s / 2))⁻¹ = P.s⁻¹ by ring]
      rfl
    have hsq : ∀ᶠ n in atTop, C.covData.info n η (Fin.castSucc j) (Fin.last q) ^ 2 ≤ B n := by
      filter_upwards [hΔsq, hcr1 j, hlo0, hb0, hpos0, hJpos, hKpos] with n hs hc hl hb hp hJn hKn
      have hI0j := hl j
      have hν : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / 2 := by positivity
      rw [hJ, show P'.s = P.s from rfl, hV] at hc
      have hNd0 : 0 ≤ H.Nd n := by simp only [H, P2CovData.P2NlMassHyp.Nd]; positivity
      have hvB : 0 ≤ vB := ENNReal.toReal_nonneg
      calc C.covData.info n η (Fin.castSucc j) (Fin.last q) ^ 2
          = I1 n (Fin.castSucc j) (Fin.last q) ^ 2 / (I0 n (Fin.castSucc j) (Fin.castSucc j) * I0 n (Fin.last q) (Fin.last q)) := by
            rw [hΓ, mul_pow, mul_pow, hs, hs]; field_simp
        _ ≤ Cx * (H.Nd n * vB * P.Jε K n j) /
            (c0 * P.Jε K n j * (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / 2)) :=
            div_le_div₀ (mul_nonneg hCx (mul_nonneg (mul_nonneg hNd0 hvB) (hJn j).le)) hc
              (mul_pos (mul_pos hc0 (hJn j)) hν) (mul_le_mul hI0j hb.1 hν.le (hp _).le)
        _ = B n := by
          simp only [B]
          have := hJn j
          field_simp
    have hsq' : Tendsto (fun n => Real.sqrt (B n)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hB
      rw [Real.sqrt_zero] at this
      exact this
    exact squeeze_zero_norm' (hsq.mono fun n h => by rw [Real.norm_eq_abs]; exact Real.abs_le_sqrt h) hsq'

include hσ in
/-- **`thm:part2`(b), one-step part, at every `η ∈ H'`, on quasi-uniform designs, with field (F4) derived**
(`noisy_onestep_eta_paper` + `noisy_eigBdd_eta`): under the paper's conditions at the truth (those of
`noisy_lamMinimax_paper`) and the conditions of `ass:nlnondeg` at the true parameter `(ϑ₀,η)`, with `log f` `C²` in
`θ` at `η`, a pilot `O_P(1)` and an admissible `Î` under `P_{ϑ₀,η}`, the one-step estimator with the natural norming of
the truth satisfies `T₁ = Γₙ(η)⁻¹Zₙ(η) + o_P(1)` and attains the bound at `η`. -/
theorem noisy_onestep_eta_paper' (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {η : P2Vec r} (hη : η ∈ P.H')
    (hslowη : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 η ω))
    (hdiffη : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1))
    (hgradη : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hblη : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2)
    (hgrη : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 η ω (Pi.single b 1)) ^ 2)
    (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ η ω) P.U)
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ}
    (hT : BddP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hadm : ∀ i j, ConvP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (fun n ω => Ihat n ω i j -
        (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.I n (T n ω) η i j)) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X η) (fun n ω => ‖oneStepEst X.sc Ihat T η n ω - (X.Γ n η)⁻¹ *ᵥ X.Z n η ω‖) ∧
      AttainsAt X (oneStepEst X.sc Ihat T η) η :=
  P.noisy_onestep_eta_paper K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD hη hD2c
    (P.noisy_eigBdd_eta K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD hη
      hslowη hdiffη hgradη hblη hgrη) hT hadm

include hσ in
/-- **`thm:part2`(b), one-step part, at the truth `η₀`, from the paper's conditions at the truth only**: the
eigenvalue bound of `Γₙ(η₀)` is `noisy_eigBdd_eta` at `η = η₀`. -/
theorem noisy_onestep_eta0_paper (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ P.η0 ω) P.U)
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ}
    (hT : BddP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper P.η0)
      (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hadm : ∀ i j, ConvP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper P.η0)
      (fun n ω => Ihat n ω i j -
        (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.I n (T n ω) P.η0 i j)) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X P.η0) (fun n ω => ‖oneStepEst X.sc Ihat T P.η0 n ω - (X.Γ n P.η0)⁻¹ *ᵥ X.Z n P.η0 ω‖) ∧
      AttainsAt X (oneStepEst X.sc Ihat T P.η0) P.η0 :=
  P.noisy_onestep_eta_paper' K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD P.η0_mem
    hslow hdiff hgrad hbl hgr hD2c hT hadm

/-! ### `thm:part2`(a)(ii) on every design -/

include hσ in
/-- **The squared correlation of a jet term and the noise variance vanishes on every design** (`prop:nlnoise`,
"Consequently"): if `I_{n,jj} ≥ cJ^ε_{n,j}` eventually (the information about `θ_j` is as large as the model allows),
then `I_{n,jε}²/(I_{n,jj}I_{n,εε}) = O(N_n^d/Kₙ) → 0`. Locations in a bounded set, `Kₙ → ∞`. -/
theorem rawInfo_corr_sq_tendsto (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (j : Fin q)
    (hinfo : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j))
    (hJpos : ∀ᶠ n in atTop, 0 < P.Jε K n j) :
    Tendsto (fun n => P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) ^ 2 /
      (P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) * P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q)))
      atTop (𝓝 0) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨c0, hc0, hlo⟩ := hinfo
  obtain ⟨Cx, hCx, hcr⟩ := P.rawInfo_cross_le K x σ0sq hσ hD hxD hK
  have hee := P.rawInfo_ee_tendsto K x σ0sq hσ hD hxD hK
  have hKpos : ∀ᶠ n in atTop, (0 : ℝ) < ((K n : ℕ) : ℝ) := hK.eventually_gt_atTop 0
  have hb : ∀ᶠ n in atTop, ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / 2 ≤ P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) := by
    filter_upwards [hee.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), hKpos] with n hn hKn
    have hν : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) := by positivity
    rw [lt_div_iff₀ hν] at hn
    linarith
  set H := P.noisyNlMassHyp K x (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ hD hxD
  have hNd := H.Nd_div_K_tendsto hK
  set vB := (volume (ball (0 : E) 1)).toReal
  set B : ℕ → ℝ := fun n => 2 * Cx / c0 * (2 * σ0sq ^ 2) * vB * (H.Nd n / ((K n : ℕ) : ℝ))
  have hB : Tendsto B atTop (𝓝 0) := by
    have := hNd.const_mul (2 * Cx / c0 * (2 * σ0sq ^ 2) * vB)
    rw [mul_zero] at this
    exact this
  have hV : ∀ n, volume.real (closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹)) = H.Nd n * vB := fun n => by
    rw [measureReal_def, Measure.addHaar_closedBall volume 0 (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [H, P2CovData.P2NlMassHyp.Nd, noisyNlMassHyp]
    rw [show (2 * (P.s / 2))⁻¹ = P.s⁻¹ by ring]
    rfl
  refine squeeze_zero' ?_ ?_ hB
  · filter_upwards [hlo, hb, hJpos, hKpos] with n hl hb' hJn hKn
    have hν : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / 2 := by positivity
    exact div_nonneg (sq_nonneg _) (mul_nonneg ((mul_pos hc0 hJn).le.trans hl) (hν.le.trans hb'))
  · filter_upwards [hcr j, hlo, hb, hJpos, hKpos] with n hc hl hb' hJn hKn
    rw [hV] at hc
    have hν : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / 2 := by positivity
    have hNd0 : 0 ≤ H.Nd n := by simp only [H, P2CovData.P2NlMassHyp.Nd]; positivity
    have hvB : 0 ≤ vB := ENNReal.toReal_nonneg
    calc _ ≤ Cx * (H.Nd n * vB * P.Jε K n j) / (c0 * P.Jε K n j * (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) / 2)) :=
          div_le_div₀ (mul_nonneg hCx (mul_nonneg (mul_nonneg hNd0 hvB) hJn.le)) hc
            (mul_pos (mul_pos hc0 hJn) hν) (mul_le_mul hl hb' hν.le ((mul_pos hc0 hJn).le.trans hl))
      _ = B n := by
          simp only [B]
          field_simp

include hσ in
/-- **`thm:part2`(a)(ii) on the family's noisy model, every design** (`prop:nlnoise`): for locations in a bounded set
and `Kₙ → ∞`,
* the noise variance is learned as if the errors were observed: `I_{n,εε}/(Kₙ/(2σ⁴)) → 1`;
* for every jet coordinate `j` whose information is as large as the model allows (`I_{n,jj} ≥ cJ^ε_{n,j}`), the two
  decouple: the correlation `I_{n,jε}/(I_{n,jj}I_{n,εε})^{1/2} → 0`, and the efficient informations
  `I_{n,εε} − I_{n,jε}²/I_{n,jj}` and `I_{n,jj} − I_{n,jε}²/I_{n,εε}` are `I_{n,εε}(1+o(1))` and `I_{n,jj}(1+o(1))`
  (estimating one does not affect the other). -/
theorem noisy_part2_a_ii (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hγd : ∀ j, 2 * P.γ j ≤ d) :
    Tendsto (fun n => P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) / (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)))
      atTop (𝓝 1) ∧
    ∀ j : Fin q, (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
        c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) →
      Tendsto (fun n => P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) /
        Real.sqrt (P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) *
          P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q))) atTop (𝓝 0) ∧
      Tendsto (fun n => (P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) -
        P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) ^ 2 /
          P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) /
        P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q)) atTop (𝓝 1) ∧
      Tendsto (fun n => (P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) -
        P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) ^ 2 /
          P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q)) /
        P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) atTop (𝓝 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hee := P.rawInfo_ee_tendsto K x σ0sq hσ hD hxD hK
  refine ⟨hee, fun j hinfo => ?_⟩
  have hJpos : ∀ᶠ n in atTop, 0 < P.Jε K n j := (P.Jε_tendsto K hK j (hγd j)).eventually_gt_atTop 0
  have hρ := P.rawInfo_corr_sq_tendsto K x σ0sq hσ hd hD hxD hK j hinfo hJpos
  obtain ⟨c0, hc0, hlo⟩ := hinfo
  have hKpos : ∀ᶠ n in atTop, (0 : ℝ) < ((K n : ℕ) : ℝ) := hK.eventually_gt_atTop 0
  have hepos : ∀ᶠ n in atTop, 0 < P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) := by
    filter_upwards [hee.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)), hKpos] with n hn hKn
    have hν : 0 < ((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2) := by positivity
    rwa [lt_div_iff₀ hν, zero_mul] at hn
  have hjpos : ∀ᶠ n in atTop, 0 < P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) := by
    filter_upwards [hlo, hJpos] with n hl hJn
    exact lt_of_lt_of_le (mul_pos hc0 hJn) hl
  have h1 : Tendsto (fun n => 1 - P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) ^ 2 /
      (P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) * P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q)))
      atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hρ
  refine ⟨?_, h1.congr' ?_, h1.congr' ?_⟩
  · have hs : Tendsto (fun n => Real.sqrt (P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) ^ 2 /
        (P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) *
          P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q)))) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hρ
      rw [Real.sqrt_zero] at this
      exact this
    refine squeeze_zero_norm' ((hepos.and hjpos).mono fun n ⟨he, hj⟩ => le_of_eq ?_) hs
    rw [Real.norm_eq_abs, Real.sqrt_div' _ (mul_pos hj he).le, Real.sqrt_sq_eq_abs, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  · filter_upwards [hepos, hjpos] with n he hj
    field_simp
  · filter_upwards [hepos, hjpos] with n he hj
    field_simp

end P1ScoreFamily

end MLEJets.Bridge

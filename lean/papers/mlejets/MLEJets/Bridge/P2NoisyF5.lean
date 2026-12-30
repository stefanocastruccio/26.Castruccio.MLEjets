import MLEJets.Bridge.P2NoisyMle
import GaussianLean.Traces.NoisyBasisTrace
import GaussianLean.Traces.NoisyDesignChristoffel

/-!
# (F5) for the noisy representation, and `thm:part2`(b) maximum likelihood with the nuisance fixed

`noisy_mle_fixed_paper` (`MLEJets.Bridge.P2NoisyMle`) named (F5) of `noisyRepM` (`h5`). It is proved here.

* `chrW_noisyBasisN_inr_le` (general): on a noise atom the Christoffel weight of the noisy whitened basis is
  `s₀((Σ_f + s₀I)⁻¹)_{jj} ≤ 1` (`Σ_f ⪰ 0`).
* `chrW_noisyBasisN_inl_le` (general): on the field part it is at most `k^ε_T w(ω)` (`gramDensEps`).
* `noisyMeasN_le` (general): `ν{ρ ≤ A} ≤ C_vA^d + K·1[K^{1/d} ≤ A] ≤ (C_v+1)A^d` for `ρ = |ω| ⊕ K^{1/d}`.
* **`noisyRepM_hF5`**: (F5) of `noisyRepM` for designs in a bounded set, from `christDens_le`
  (`gd-lem:christ`), `gramDensEps_le_christDens` (`eq:tr-noisyk`) and the ratio bound `ratio0` (from `ass:ellip`).
* **`noisy_mle_fixed_paper'`**, **`noisy_mle_fixed_eta_paper'`**: `thm:part2`(b), maximum likelihood with the
  nuisance fixed (at `η₀`, and at every `η ∈ H'`), with `h5` discharged. Remaining named items: the parameter set
  (`hUball`, `hhull`) and `ass:identeps` (`hkl`, an assumption of the paper).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.L2Noisy GaussianLean.Skeleton GaussianLean.Skeleton.LK
open scoped ENNReal InnerProductSpace

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} {N : ℕ} {w : V → ℝ}

/-- **Christoffel weight on a noise atom**: `Π(j) = s₀((Σ[w] + s₀I)⁻¹)_{jj} ≤ 1`. -/
theorem chrW_noisyBasisN_inr_le (hw : ∀ ω, 0 ≤ w ω) (hwi : Integrable w μ) (x : Fin N → V)
    (W : Matrix (Fin N) (Fin N) ℝ) {s0 : ℝ} (hs0 : 0 < s0) (hWW : W * Wᵀ = specCov μ x w + s0 • 1) (j : ℕ) :
    chrW (noisyBasisN w x W⁻¹ s0) (Sum.inr j) ≤ 1 := by
  by_cases hj : j < N
  · set J : Fin N := ⟨j, hj⟩
    have e1 : chrW (noisyBasisN w x W⁻¹ s0) (Sum.inr j) = s0 * (W⁻¹ᵀ * W⁻¹) J J := by
      have : j = (J : ℕ) := rfl
      simp only [chrW, noisyBasisN, Sum.elim_inr, this, finExt_val, Matrix.mul_apply, transpose_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt hs0.le]; ring
    have hinv : W⁻¹ᵀ * W⁻¹ = (specCov μ x w + s0 • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ := by
      rw [← hWW, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
    have hq := quad_inv_add_le_noise (specCov_posSemidef (μ := μ) x hw hwi) hs0 (Pi.single J 1)
    have e2 : (Pi.single J (1 : ℝ)) ⬝ᵥ ((specCov μ x w + s0 • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ
        Pi.single J 1) = (specCov μ x w + s0 • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ J J := by
      simp [mulVec_single]
    have e3 : (Pi.single J (1 : ℝ)) ⬝ᵥ (Pi.single J (1 : ℝ)) = 1 := by simp
    rw [e2, e3] at hq
    rw [e1, hinv]
    calc s0 * (specCov μ x w + s0 • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ J J ≤ s0 * (1 / s0) :=
          mul_le_mul_of_nonneg_left hq hs0.le
      _ = 1 := by field_simp
  · have : chrW (noisyBasisN w x W⁻¹ s0) (Sum.inr j) = 0 := by
      simp [chrW, noisyBasisN, finExt, hj]
    rw [this]; exact zero_le_one

/-- **Christoffel weight on the field part** is at most the noisy design density `k^ε_Tw`. -/
theorem chrW_noisyBasisN_inl_le (hw : ∀ ω, 0 ≤ w ω) (x : Fin N → V) (W : Matrix (Fin N) (Fin N) ℝ) {s0 : ℝ}
    (hWW : W * Wᵀ = specCov μ x w + s0 • 1) (p : V × Fin 2) :
    chrW (noisyBasisN w x W⁻¹ s0) (Sum.inl p) ≤ gramDensEps μ x w s0 p.1 := by
  rw [← chrW_noisyBasisN_add_eq_gramDensEps hw x W hWW p.1]
  obtain ⟨ω, k⟩ := p
  fin_cases k
  · exact le_add_of_nonneg_right (chrW_nonneg _ _)
  · exact le_add_of_nonneg_left (chrW_nonneg _ _)

end General

section Vol

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The radius `|ω| ⊕ c` on `(ℝ^d × Fin 2) ⊕ ℕ` is measurable. -/
lemma measurable_radius (c : ℝ) : Measurable (Sum.elim (fun p : E × Fin 2 => ‖p.1‖) fun _ : ℕ => c) :=
  Measurable.sumElim (measurable_norm.comp measurable_fst) measurable_const

/-- **`ν{ρ ≤ A} ≤ C_vA^d`** for `ν = noisyMeasN`, `ρ = |ω| ⊕ K^{1/d}`, `d ≥ 1`, `A ≥ 1`: the `K` noise atoms
enter only when `K^{1/d} ≤ A`, and then `K ≤ A^d`. -/
theorem noisyMeasN_radius_le (hd : 1 ≤ d) : ∃ Cv : ℝ, ∀ (K : ℕ) (A : ℝ), 1 ≤ A →
    noisyMeasN (volume : Measure E) K
        {z | Sum.elim (fun p : E × Fin 2 => ‖p.1‖) (fun _ : ℕ => ((K : ℕ) : ℝ) ^ (1 / (d : ℝ))) z ≤ A} ≤
      ENNReal.ofReal (Cv * A ^ d) := by
  obtain ⟨Cv, hCv⟩ := P1CovData.csMeas_ball_le d
  refine ⟨max Cv 0 + 1, fun K A hA => ?_⟩
  set S := {z | Sum.elim (fun p : E × Fin 2 => ‖p.1‖) (fun _ : ℕ => ((K : ℕ) : ℝ) ^ (1 / (d : ℝ))) z ≤ A}
  have hS : MeasurableSet S := measurableSet_le (measurable_radius _) measurable_const
  have hA0 : 0 ≤ A ^ d := pow_nonneg (zero_le_one.trans hA) d
  have h1 : (Sum.inl : E × Fin 2 → (E × Fin 2) ⊕ ℕ) ⁻¹' S = {p | ‖p.1‖ ≤ A} := by ext p; simp [S]
  have hcs : csMeas (volume : Measure E) {p | ‖p.1‖ ≤ A} ≤ ENNReal.ofReal (max Cv 0 * A ^ d) :=
    (hCv A hA).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hA0))
  have hnat : natMeas K ((Sum.inr : ℕ → (E × Fin 2) ⊕ ℕ) ⁻¹' S) ≤ ENNReal.ofReal (A ^ d) := by
    by_cases hK : ((K : ℕ) : ℝ) ^ (1 / (d : ℝ)) ≤ A
    · have hpre : (Sum.inr : ℕ → (E × Fin 2) ⊕ ℕ) ⁻¹' S = univ := by
        ext j; simp only [S, mem_preimage, mem_ofPred_eq, Sum.elim_inr, mem_univ, iff_true]; exact hK
      rw [hpre, natMeas, Measure.map_apply measurable_from_top MeasurableSet.univ, preimage_univ,
        Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      have hKA : ((K : ℕ) : ℝ) ≤ A ^ d := by
        have hK0 : (0 : ℝ) ≤ ((K : ℕ) : ℝ) ^ (1 / (d : ℝ)) := by positivity
        have h := pow_le_pow_left₀ hK0 hK d
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          one_div_mul_cancel (by exact_mod_cast (show d ≠ 0 by omega)), Real.rpow_one] at h
      rw [show ((K : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal ((K : ℕ) : ℝ) by simp]
      exact ENNReal.ofReal_le_ofReal hKA
    · have hpre : (Sum.inr : ℕ → (E × Fin 2) ⊕ ℕ) ⁻¹' S = ∅ := by
        ext j; simp only [S, mem_preimage, mem_ofPred_eq, Sum.elim_inr, mem_empty_iff_false, iff_false]; exact hK
      rw [hpre, measure_empty]; exact zero_le
  rw [noisyMeasN, sumMeas, FunLike.coe_add, Pi.add_apply, Measure.map_apply measurable_inl hS,
    Measure.map_apply measurable_inr hS, h1]
  calc csMeas (volume : Measure E) {p | ‖p.1‖ ≤ A} + natMeas K ((Sum.inr : ℕ → (E × Fin 2) ⊕ ℕ) ⁻¹' S)
      ≤ ENNReal.ofReal (max Cv 0 * A ^ d) + ENNReal.ofReal (A ^ d) := add_le_add hcs hnat
    _ = ENNReal.ofReal ((max Cv 0 + 1) * A ^ d) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) hA0) hA0]; ring_nf

end Vol

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **(F5) of `noisyRepM`** for designs in a bounded set (`d ≥ 1`): `Π ≤ max(C₀,1)` (`C₀` of `gd-lem:christ` for
the ratio constant of `ass:ellip`; on the field part `Π ≤ k^ε_Tf₀ ≤ k_{T'}f₀ ≤ C₀`, on a noise atom `Π ≤ 1`) and
`ν{ρ ≤ A} ≤ C_vA^d`. -/
theorem noisyRepM_hF5 (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) :
    ∃ C₀ : ℝ, (P.noisyRepM K x Δ hΔ σ0sq hσ).HF5 C₀ d := by
  classical
  have hs : 0 ≤ P.s := (Nat.cast_nonneg d).trans P.s_gt.le
  obtain ⟨C₀, hC₀, hch⟩ := GaussianLean.Christoffel.christDens_le hD (P.C0 / P.c0) P.s
    (div_nonneg P.C0_pos.le P.c0_pos.le)
  obtain ⟨Cv, hCv⟩ := noisyMeasN_radius_le (d := d) hd
  set R := P.noisyRepM K x Δ hΔ σ0sq hσ
  set B := P.noisyBase K x Δ hΔ σ0sq hσ
  have hf0 : ∀ ω, 0 < B.f0 ω := B.f0_pos
  have hWW := fun n => B.eq' n
  have hφ : ∀ n, R.φ n = noisyBasisN B.f0 (x n) (B.W n)⁻¹ σ0sq := fun n => rfl
  have hchr : ∀ n z, chrW (R.φ n) z ≤ max C₀ 1 := by
    intro n z
    rw [hφ n]
    cases z with
    | inl p =>
      refine (chrW_noisyBasisN_inl_le (fun ω => (hf0 ω).le) (x n) (B.W n) (hWW n) p).trans ?_
      refine le_max_of_le_left ((ENNReal.ofReal_le_ofReal_iff hC₀).1 ?_)
      refine (gramDensEps_le_christDens (x n) B.f0_int (fun ω => (hf0 ω).le) (fun ω => show Real.exp _ = Real.exp _ by rw [P.even]) hσ
        p.1).trans ?_
      refine hch B.f0 hf0 B.f0_meas (fun ω ζ => P.ratio0 ω ζ) _ (fun t ht => ?_) p.1
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j
    | inr j =>
      exact (chrW_noisyBasisN_inr_le (fun ω => (hf0 ω).le) B.f0_int (x n) (B.W n) hσ (hWW n) j).trans
        (le_max_right _ _)
  exact ⟨_, R.hF5_of_chrW (le_max_of_le_right zero_le_one) d (fun n => measurable_radius _)
    (Eventually.of_forall hchr) (Eventually.of_forall fun n A hA => hCv (K n) A hA)⟩

/-! ### The parameter set `Θ × [σ₀²e^{-1/2}, σ₀²e^{1/2}]` in local coordinates -/

/-- **The local image of the parameter set** `Θ × {σ_ε² : |log(σ_ε²/σ₀²)| ≤ 1/2}` under
`ϑ^ε = ϑ^ε₀ + Δₙu` (noise variance in the exponential coordinate `σ_ε²(u) = σ₀²exp(Δₙₑuₑ/σ₀²)`). -/
def noisyLocSet (Θ : Set (Fin q → ℝ)) (n : ℕ) : Set (Fin (q + 1) → ℝ) :=
  {u | p3Loc P.θ0 (jetΔ Δ n) (jetRest q u) ∈ Θ ∧ |Δ n (Fin.last q) * u (Fin.last q)| ≤ σ0sq / 2}

lemma eventually_abs_le_of_tendsto {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, |f n| ≤ c := by
  have := hf.abs
  rw [abs_zero] at this
  exact this.eventually (ge_mem_nhds hc)

include hσ in
/-- **Balls lie in the local parameter set** eventually (`Θ ∈ 𝓝ϑ₀`, `Δₙ → 0`). -/
lemma balls_noisyLocSet (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) {Θ : Set (Fin q → ℝ)}
    (hΘ : Θ ∈ 𝓝 P.θ0) (T : ℝ) :
    ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyLocSet Δ σ0sq Θ n := by
  have hT1 : 0 < |T| + 1 := by positivity
  filter_upwards [P.balls_locSet (Δ := jetΔ Δ) (fun a => hΔ0 _) hΘ T,
    eventually_abs_le_of_tendsto (hΔ0 (Fin.last q)) (show 0 < σ0sq / 2 / (|T| + 1) by positivity)]
    with n h1 h2 u hu
  have hu' : ‖u‖ ≤ T := mem_closedBall_zero_iff.1 hu
  refine ⟨h1 (mem_closedBall_zero_iff.2 ?_), ?_⟩
  · refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hu')).2 fun i => ?_
    rw [jetRest_apply]; exact (norm_le_pi_norm u _).trans hu'
  · have he : |u (Fin.last q)| ≤ |T| := by
      have := (norm_le_pi_norm u (Fin.last q)).trans hu'
      rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self T)
    rw [abs_mul]
    calc |Δ n (Fin.last q)| * |u (Fin.last q)| ≤ σ0sq / 2 / (|T| + 1) * (|T| + 1) :=
          mul_le_mul h2 (by linarith) (abs_nonneg _) (by positivity)
      _ = σ0sq / 2 := by field_simp

include hσ in
/-- **The cube hull of the local parameter set lies in `noisyU`** eventually, for `Θ` at positive distance from the
complement of `U` and `Δₙ → 0` (hypothesis (P)). -/
lemma cubeHull_noisyLocSet (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) {Θ : Set (Fin q → ℝ)}
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U) :
    ∀ᶠ n in atTop, cubeHull (P.noisyLocSet Δ σ0sq Θ n) ⊆ P.noisyU Δ σ0sq n := by
  filter_upwards [P.cubeHull_locSet (Δ := jetΔ Δ) (fun a => hΔ0 _) hΘU,
    eventually_abs_le_of_tendsto (hΔ0 (Fin.last q)) (show 0 < σ0sq / 2 by positivity)] with n h1 h2 u hu
  obtain ⟨k, hk, y, hy, hky⟩ := hu
  refine ⟨h1 ⟨fun i => k (Fin.castSucc i), fun i => hk _, jetRest q y, hy.1, fun i => hky _⟩, ?_⟩
  have hd : |u (Fin.last q) - y (Fin.last q)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [(hk (Fin.last q)).1, (hk (Fin.last q)).2,
      (hky (Fin.last q)).1, (hky (Fin.last q)).2]
  have e : Δ n (Fin.last q) * u (Fin.last q) =
      Δ n (Fin.last q) * y (Fin.last q) + Δ n (Fin.last q) * (u (Fin.last q) - y (Fin.last q)) := by ring
  rw [e]
  calc |Δ n (Fin.last q) * y (Fin.last q) + Δ n (Fin.last q) * (u (Fin.last q) - y (Fin.last q))|
      ≤ |Δ n (Fin.last q) * y (Fin.last q)| + |Δ n (Fin.last q)| * |u (Fin.last q) - y (Fin.last q)| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ σ0sq / 2 + σ0sq / 2 * 1 := add_le_add hy.2 (mul_le_mul h2 hd (abs_nonneg _) (by positivity))
    _ = σ0sq := by ring

section Paper

open MLEJets.NlMass Metric GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module

include hσ in
/-- **`thm:part2`(b), maximum likelihood with the nuisance fixed at `η₀`, on the noisy model, (F5) and the parameter
set discharged**: for a parameter set `Θ ∈ 𝓝ϑ₀` at positive distance from the complement of `U`, and the noise
variance in `σ₀²[e^{-1/2}, e^{1/2}]`, every maximiser selection of the noisy likelihood over the local parameter set
(`noisyLocSet`) satisfies `Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) = Γₙ⁻¹Zₙ + o_P(1)` under the truth (natural norming).
The only hypothesis beyond the paper's conditions at the truth is `hkl`: Supplement `ass:identeps` (the KL lower
bound on the parameter set), an assumption of the paper. -/
theorem noisy_mle_fixed_paper' (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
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
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper P.η0)
      (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) {P.η0} S) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X P.η0) (fun n ω => ‖(S n ω).1 - (X.Γ n P.η0)⁻¹ *ᵥ X.Z n P.η0 ω‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, -, -⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill)
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hd hD hxD
  exact P.noisy_mle_fixed_paper K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD
    (P.balls_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ) (P.cubeHull_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU)
    hkl h5 hS

include hσ in
/-- **`thm:part2`(b), maximum likelihood with the nuisance fixed, at every `η ∈ H'`**, (F5) and the parameter set
discharged (data from `P_{ϑ₀,η}`, the `ass:nlnondeg` conditions at `(ϑ₀,η)` as in `noisy_eigBdd_eta`). The only
hypothesis beyond the paper's conditions is `hkl` (`ass:identeps` at `η`). -/
theorem noisy_mle_fixed_eta_paper' (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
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
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, c * ‖u‖ ^ 2 - C₀ ≤
      ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η)
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) {η} S) :
    let X := ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X η) (fun n ω => ‖(S n ω).1 - (X.Γ n η)⁻¹ *ᵥ X.Z n η ω‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, -, -⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill)
  obtain ⟨C₀, h5⟩ := (P.rebase hη).noisyRepM_hF5 K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hd hD hxD
  exact P.noisy_mle_fixed_eta_paper K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD hη
    hslowη hdiffη hgradη hblη hgrη
    (P.balls_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ) (P.cubeHull_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU)
    hkl h5 hS

end Paper

end P1ScoreFamily

end

end MLEJets.Bridge

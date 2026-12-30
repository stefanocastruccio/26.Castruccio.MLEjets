import MLEJets.NlBetaLocal
import MLEJets.NlBetaUpper
import MLEJets.Bridge.P2NoisyF5
import MLEJets.Bridge.P2NoisyChristL4

/-!
# `prop:nlbeta`(b): the concrete noisy `L²` representation of an `NlBetaFamily`, and its (F5)

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b) (`ℋ = L²(f₀) ⊕ ℓ²(T_n)`, `lem:gdhs`).
`nlbeta_hypNlBetaLocal_maternFamily_nat` reads the local atoms on an abstract `L²` representation `R` and takes
`R.η₀ = η₀`, (F5) of `R` and `R.LocalM` as inputs. This file builds the concrete representation of the noisy model of
an `NlBetaFamily` (space `(ℝ^d × Fin 2) ⊕ ℕ`, basis `noisyBasisN f₀ x W⁻¹ σ₀²`, symbol `(f_u/f₀ - 1) ⊕ (σ_ε²(u)/σ₀² - 1)`,
radius `|ω| ⊕ K_n^{1/d}`), with the symbol derivatives and envelopes left as data, and discharges (F5) and the base
point for it:

* `NlBetaFamily.noisyBase`: the representation base (`f₀ = exp ℓ_{ϑ₀,η₀}`, `W = Σₙ(0,η₀)^{1/2}`);
* `NlBetaFamily.noisyRepM`: the representation, any `Dr`, `D2r`, `M`;
* **`NlBetaFamily.noisyRepM_hF5`**: (F5) of it for designs in a bounded set (`d ≥ 1`): the Christoffel weight is
  `≤ max(C₀,1)` (`gd-lem:christ` with the ratio bound `ratio0`, `lem:gdhs` on the noise atoms) and
  `ν{ρ ≤ A} ≤ C_vA^d`;
* **`NlBetaFamily.noisyRepM_chrW_le`**: `Π ≤ min(C₀, K_nf₀/σ₀²)` on the field part, `Π ≤ 1` on the noise atoms
  (`lem:gdhs`), and **`noisyRepM_integral_le`**: `∫(h ⊕ c)Π dν ≤ 2∫h·min(C₀,K_nf₀/σ₀²) + cK_n`, the form in which
  (V3) `Δ⁴∫m⁴Π → 0` is checked for an envelope `m = h ⊕ c`;
* **`nlbeta_hypNlBetaLocal_maternFamily_rep`**: `HypNlBetaLocal` for the Matérn noisy model with the local atoms read on
  the concrete representation; the inputs `R.η₀ = η₀` and (F5) are discharged, `R.LocalM` remains.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Matrix GaussianLean GaussianLean.L2Compression GaussianLean.L2Noisy
  GaussianLean.Skeleton MLEJets.Bridge

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **The representation base of the noisy data of the family**: `f₀ = exp ℓ_{ϑ₀,η₀}`, `W = Σₙ(0,η₀)^{1/2}`. -/
def noisyBase : (P.noisyCov L K xd Δ hΔ σ0sq hσ).RepBase where
  f0 := P.f0
  F_zero n := P.noisy_F_zero L K xd Δ hΔ σ0sq hσ n
  f0_pos _ := Real.exp_pos _
  f0_meas := P.f0_meas
  W n := (P.noisyCov L K xd Δ hΔ σ0sq hσ).whitenSqrt n
  unit n := P2CovData.whitenSqrt_unit n
  eq n := by
    rw [P2CovData.whitenSqrt, transpose_sqrt,
      cfcSqrt_mul_cfcSqrt ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig_pd n 0 (P.noisyCov L K xd Δ hΔ σ0sq hσ).η0)]

/-- **The concrete noisy `L²` representation** of the family's noisy model (radius `|ω| ⊕ K_n^{1/d}`), with symbol
derivatives `DrE`, `D2rE` and envelopes `Me` as data. -/
def noisyRepM (DrE : ℕ → (Fin (q + 1) → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin (q + 1) → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin (q + 1) → (Fin (q + 1) → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin (q + 1) → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin (q + 1) → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ) : L2Rep (q + 1) (P2Vec r) K ((EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ) :=
  { (P.noisyCov L K xd Δ hΔ σ0sq hσ).l2Rep (P.noisyBase L K xd Δ hΔ σ0sq hσ) DrE D2rE Me with
    ρ := fun n => Sum.elim (fun p : E × Fin 2 => ‖p.1‖) fun _ : ℕ => ((K n : ℕ) : ℝ) ^ (1 / (d : ℝ)) }

variable (DrE : ℕ → (Fin (q + 1) → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin (q + 1) → ℝ) →L[ℝ] ℝ))
  (D2rE : ℕ → Fin (q + 1) → (Fin (q + 1) → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin (q + 1) → ℝ) →L[ℝ] ℝ))
  (Me : ℕ → Fin (q + 1) → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ)

lemma noisyRepM_eta0 : (P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).η₀ = P.η0 := rfl

/-- Whitening with the noisy symbol for the concrete representation. -/
lemma noisyRepM_whitens :
    (P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).WhitensCov
      (fun n u η => (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 u) η)
      (P.noisyBase L K xd Δ hΔ σ0sq hσ).W :=
  P2CovData.l2Rep_whitens _ (P.noisyBase L K xd Δ hΔ σ0sq hσ) DrE D2rE Me

/-- **(F5) of the concrete noisy representation** for designs in a bounded set (`d ≥ 1`). On the field part
`Π ≤ k^ε_T f₀ ≤ k_T f₀ ≤ C₀` (`gramDensEps_le_christDens`, `christDens_le` with the ratio bound `ratio0`), on a
noise atom `Π ≤ 1` (`lem:gdhs`), and `ν{ρ ≤ A} ≤ C_vA^d` (`noisyMeasN_radius_le`). -/
theorem noisyRepM_hF5 (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) :
    ∃ C₀ : ℝ, (P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).HF5 C₀ d := by
  classical
  obtain ⟨C₀, hC₀, hch⟩ := GaussianLean.Christoffel.christDens_le hD (P.C0 / P.c0) (2 * P.β0)
    (div_nonneg P.C0_pos.le P.c0_pos.le)
  obtain ⟨Cv, hCv⟩ := noisyMeasN_radius_le (d := d) hd
  set R := P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me
  set B := P.noisyBase L K xd Δ hΔ σ0sq hσ
  have hf0 : ∀ ω, 0 < B.f0 ω := B.f0_pos
  have hWW := fun n => B.eq' n
  have hφ : ∀ n, R.φ n = noisyBasisN B.f0 (xd n) (B.W n)⁻¹ σ0sq := fun n => rfl
  have hchr : ∀ n z, chrW (R.φ n) z ≤ max C₀ 1 := by
    intro n z
    rw [hφ n]
    cases z with
    | inl p =>
      refine (chrW_noisyBasisN_inl_le (fun ω => (hf0 ω).le) (xd n) (B.W n) (hWW n) p).trans ?_
      refine le_max_of_le_left ((ENNReal.ofReal_le_ofReal_iff hC₀).1 ?_)
      refine (gramDensEps_le_christDens (xd n) B.f0_int (fun ω => (hf0 ω).le)
        (fun ω => show Real.exp _ = Real.exp _ by rw [P.even]) hσ p.1).trans ?_
      refine hch B.f0 hf0 B.f0_meas (fun ω ζ => P.ratio0 ω ζ) _ (fun t ht => ?_) p.1
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j
    | inr j =>
      exact (chrW_noisyBasisN_inr_le (fun ω => (hf0 ω).le) B.f0_int (xd n) (B.W n) hσ (hWW n) j).trans
        (le_max_right _ _)
  exact ⟨_, R.hF5_of_chrW (le_max_of_le_right zero_le_one) d (fun n => measurable_radius _)
    (Eventually.of_forall hchr) (Eventually.of_forall fun n A hA => hCv (K n) A hA)⟩

/-- **The Christoffel weight of the concrete representation** (designs in a bounded set): `Π ≤ min(C₀, K_nf₀/σ₀²)`
on the field part (`gd-lem:christ` with `ratio0`, and `gramDensEps_le_noise`), `Π ≤ 1` on a noise atom. -/
theorem noisyRepM_chrW_le {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n,
      (∀ p, chrW ((P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).φ n) (Sum.inl p) ≤
        min C₀ ((K n : ℝ) * P.f0 p.1 / σ0sq)) ∧
      ∀ j, chrW ((P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).φ n) (Sum.inr j) ≤ 1 := by
  classical
  obtain ⟨C₀, hC₀, hch⟩ := GaussianLean.Christoffel.christDens_le hD (P.C0 / P.c0) (2 * P.β0)
    (div_nonneg P.C0_pos.le P.c0_pos.le)
  set B := P.noisyBase L K xd Δ hΔ σ0sq hσ
  have hf0 : ∀ ω, 0 < B.f0 ω := B.f0_pos
  have hWW := fun n => B.eq' n
  refine ⟨C₀, hC₀, fun n => ⟨fun p => le_min ?_ ?_, fun j => ?_⟩⟩
  · refine (chrW_noisyBasisN_inl_le (fun ω => (hf0 ω).le) (xd n) (B.W n) (hWW n) p).trans ?_
    refine (ENNReal.ofReal_le_ofReal_iff hC₀).1 ?_
    refine (gramDensEps_le_christDens (xd n) B.f0_int (fun ω => (hf0 ω).le)
      (fun ω => show Real.exp _ = Real.exp _ by rw [P.even]) hσ p.1).trans ?_
    refine hch B.f0 hf0 B.f0_meas (fun ω ζ => P.ratio0 ω ζ) _ (fun t ht => ?_) p.1
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j
  · exact chrW_noisyBasisN_inl_le_noise (fun ω => (hf0 ω).le) B.f0_int (xd n) (B.W n) hσ (hWW n) p
  · exact chrW_noisyBasisN_inr_le (fun ω => (hf0 ω).le) B.f0_int (xd n) (B.W n) hσ (hWW n) j

/-- **(V3) integrals on the concrete representation**: for an envelope `h(ω) ⊕ c` (`h, c ≥ 0`),
`∫(h ⊕ c)Π dν ≤ 2∫h·min(C₀,K_nf₀/σ₀²) dω + cK_n`, with `C₀` of `noisyRepM_chrW_le`. -/
theorem noisyRepM_integral_le {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n (h : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ),
      (∀ ω, 0 ≤ h ω) → 0 ≤ c → Integrable (fun ω => h ω * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) →
      ∫ z, Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => h p.1) (fun _ => c) z *
          chrW ((P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).φ n) z
          ∂(P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).ν n ≤
        2 * (∫ ω, h ω * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) + c * (K n : ℝ) := by
  obtain ⟨C₀, hC₀, hc⟩ := P.noisyRepM_chrW_le L K xd Δ hΔ σ0sq hσ DrE D2rE Me hD hxD
  refine ⟨C₀, hC₀, fun n h c hh hc0 hint => ?_⟩
  have := integral_elim_mul_chrW_noisyMeasN_le (μ := volume) (N := K n)
    ((P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).φ n) hh hc0 (hc n).1 (hc n).2 hint
  convert this using 2
  rfl

/-- **Envelope powers on the concrete representation**: for an envelope `m = h ⊕ c` (`h, c ≥ 0`) and `δ ≥ 0`,
`∫(δm)^kΠ dν ≤ 2δ^k∫h^k·min(C₀,K_nf₀/σ₀²) + δ^kc^kK_n` (the form of the `L²`/`L⁴` inputs of
`localM_of_logBounds`). -/
theorem noisyRepM_integral_pow_le {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n (k : ℕ) (δ : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ),
      0 ≤ δ → (∀ ω, 0 ≤ h ω) → 0 ≤ c →
      Integrable (fun ω => h ω ^ k * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) →
      ∫ z, (δ * Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => h p.1) (fun _ => c) z) ^ k *
          chrW ((P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).φ n) z
          ∂(P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).ν n ≤
        2 * (δ ^ k * ∫ ω, h ω ^ k * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) + δ ^ k * c ^ k * (K n : ℝ) := by
  obtain ⟨C₀, hC₀, hI⟩ := P.noisyRepM_integral_le L K xd Δ hΔ σ0sq hσ DrE D2rE Me hD hxD
  refine ⟨C₀, hC₀, fun n k δ h c hδ hh hc hint => ?_⟩
  have e : (fun z => (δ * Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => h p.1) (fun _ => c) z) ^ k *
      chrW ((P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).φ n) z) = fun z =>
      Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => δ ^ k * h p.1 ^ k) (fun _ => δ ^ k * c ^ k) z *
      chrW ((P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).φ n) z := by
    funext z; cases z <;> simp [mul_pow]
  rw [e]
  refine (hI n (fun ω => δ ^ k * h ω ^ k) (δ ^ k * c ^ k) (fun ω => by have := hh ω; positivity)
    (by positivity) ?_).trans (le_of_eq ?_)
  · simpa only [mul_assoc] using hint.const_mul (δ ^ k)
  · simp only [mul_assoc, integral_const_mul]

/-- **(V3) and the `L²` bound for an envelope `h ⊕ c`**: if `Δₙₐ⁴∫hₙₐ⁴·min(C₀,K_nf₀/σ₀²) → 0` and
`Δₙₐ⁴cₙₐ⁴K_n → 0`, then `∫(Δₙₐmₙₐ)⁴Π dν → 0`. -/
theorem noisyRepM_hL4 {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (hf : ℕ → Fin (q + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
      (cn : ℕ → Fin (q + 1) → ℝ) (k : ℕ), (∀ n a ω, 0 ≤ hf n a ω) → (∀ n a, 0 ≤ cn n a) →
      (∀ n a, Integrable (fun ω => hf n a ω ^ k * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq))) →
      ∀ a, Tendsto (fun n => Δ n a ^ k * ∫ ω, hf n a ω ^ k * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) atTop (𝓝 0) →
      Tendsto (fun n => Δ n a ^ k * cn n a ^ k * (K n : ℝ)) atTop (𝓝 0) →
      Tendsto (fun n => ∫ z, (Δ n a * Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => hf n a p.1)
          (fun _ => cn n a) z) ^ k * chrW ((P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).φ n) z
          ∂(P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).ν n) atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀, hI⟩ := P.noisyRepM_integral_pow_le L K xd Δ hΔ σ0sq hσ DrE D2rE Me hD hxD
  refine ⟨C₀, hC₀, fun hf cn k hh hc hint a h1 h2 => ?_⟩
  have hlim : Tendsto (fun n => 2 * (Δ n a ^ k * ∫ ω, hf n a ω ^ k * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) +
      Δ n a ^ k * cn n a ^ k * (K n : ℝ)) atTop (𝓝 0) := by
    simpa using (h1.const_mul 2).add h2
  refine squeeze_zero (fun n => integral_nonneg fun z => mul_nonneg ?_ (chrW_nonneg _ _))
    (fun n => hI n k (Δ n a) (hf n a) (cn n a) (hΔ n a).le (hh n a) (hc n a) (hint n a)) hlim
  have : 0 ≤ Sum.elim (fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => hf n a p.1) (fun _ => cn n a) z := by
    cases z
    · exact hh n a _
    · exact hc n a
  have := (hΔ n a).le
  positivity

end NlBetaFamily

section Matern

variable {r : ℕ} (a : P2Vec r → ℝ) (βm β0 : ℝ) (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0)
  (τ0 : ℝ) (η0 : P2Vec r)

open GaussianLean.Taper in
/-- **`HypNlBetaLocal` for the Matérn family on the concrete representation** (`prop:nlbeta`(b)): as
`nlbeta_hypNlBetaLocal_maternFamily_nat`, with the local atoms read on the concrete noisy representation
`noisyRepM` (any symbol derivatives `DrE`, `D2rE` and envelopes `Me`); its base point and (F5) are discharged
(`noisyRepM_eta0`, `noisyRepM_hF5`). Remaining local input: `LocalM` of the representation. -/
theorem nlbeta_hypNlBetaLocal_maternFamily_rep (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (DrE : ℕ → (Fin (2 + 1) → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin (2 + 1) → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin (2 + 1) → (Fin (2 + 1) → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin (2 + 1) → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin (2 + 1) → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ)
    (hLoc : ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyRepM L K xd
      ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ DrE D2rE Me).LocalM)
    (H : Set (P2Vec r))
    (hH : ∀ η ∈ H, (∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop, c1 ≤ A.specLo n 0 η ∧ A.specHi n 0 η ≤ C1) ∧
      (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ η0 η, A.nuis1 n 0 η') ∧ A.baseB η)
    (Ds : P2Design (((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyCov L K xd
      ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
        (A.withL2Local ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyRepM L K xd
          ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
          ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ DrE D2rE Me) d)))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d) :
    Ds.HypNlBetaLocal (fun n => (K n : ℝ)) H := by
  obtain ⟨C₀, h5⟩ := (maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyRepM_hF5 L K xd
    ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
    ((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ DrE D2rE Me hd hD hxD
  exact nlbeta_hypNlBetaLocal_maternFamily_nat a βm β0 ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A hK
    hfill hcK hKn _ d (C₀ := C₀) rfl hLoc h5 H hH Ds hCm hmenv

end Matern

end MLEJets.NlBeta

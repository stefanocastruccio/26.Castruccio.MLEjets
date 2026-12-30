import MLEJets.NlBetaAffLocal

/-!
# `prop:nlbeta`(b): `HypNlBetaLocal` for the affine-link Matérn family, natural norming

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b). With `εₙ = Δₙ,ββ^{1/2}` (so `εₙ → 0` and `Δₙ,ββ/εₙ → 0`), the
geometric inputs of `affRep_localM` (with `εₙ = min(Δₙ,ββ^{1/2}, εb)`, `affEps`) (balls in `𝒰ₙ`, `εₙ < h`, the noise clause, the local sup) follow from the orders
of the norming (`Δₐ → 0`, `Δₐ Lₙ → 0`, `Δₑ²K_n ≤ C`); for the natural norming these are `natΔ_orders` and
`natΔ_noise`.

* **`affRep_localM_of_orders`**: `LocalM` for any norming with those orders, from the three scalar field-integral
  inputs (integrability, `L²` bound, (V3)) alone;
* **`nlbeta_hypNlBetaLocal_affFamily_nat`**: `HypNlBetaLocal` for the affine-link Matérn family with the natural
  norming on the concrete representation; remaining inputs: the three scalar field-integral inputs and the non-local
  atoms `hH`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge

variable {d : ℕ}

section Aff

variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0)
  (τ0 : ℝ) (η0 : P2Vec r)

/-- The local radius `εₙ = min(Δₙ₁^{1/2}, εb)` (`εb` keeps `e^{kεₙ|λ|}f₀` integrable for `k ≤ 4`). -/
def affEps (Δ : ℕ → Fin (2 + 1) → ℝ) (εb : ℝ) (n : ℕ) : ℝ := min (Real.sqrt (Δ n 1)) εb

lemma eventually_le_one_of_tendsto {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) : ∀ᶠ n in atTop, f n ≤ 1 :=
  (h.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hn => hn.le

/-- `|λ| ≤ |log a₀| + |log(a₀ + A²)|` on `|ω| ≤ A`. -/
lemma abs_lamA_le (ha0 : 0 < a η0) {A : ℝ} {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ ≤ A) :
    |lamA a η0 ω| ≤ |Real.log (a η0)| + |Real.log (a η0 + A ^ 2)| := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hω
  have h1 : a η0 ≤ a η0 + ‖ω‖ ^ 2 := by nlinarith [sq_nonneg ‖ω‖]
  have h2 : a η0 + ‖ω‖ ^ 2 ≤ a η0 + A ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg ω) hω 2; linarith
  have l1 := Real.log_le_log ha0 h1
  have l2 := Real.log_le_log (by positivity) h2
  unfold lamA
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (Real.log (a η0)), le_abs_self (Real.log (a η0 + A ^ 2)),
    abs_nonneg (Real.log (a η0)), abs_nonneg (Real.log (a η0 + A ^ 2))]

/-- **`LocalM` for the affine-link representation from the orders of the norming** (`εₙ = Δₙ₁^{1/2}`): if
`Δₙⱼ → 0`, `ΔₙⱼLₙ → 0` on the jet and `Δₑ²K_n ≤ C_n`, `Δₑ → 0`, then the field-integral inputs alone give
`LocalM`. -/
theorem affRep_localM_of_orders (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {εb : ℝ} (hεb : 0 < εb)
    (hΔj : ∀ j : Fin 2, Tendsto (fun n => Δ n (Fin.castSucc j)) atTop (𝓝 0))
    (hΔL : Tendsto (fun n => Δ n 1 * L n) atTop (𝓝 0))
    {Cn : ℝ} (hnz : (∀ᶠ n in atTop, Δ n 2 ^ 2 * (K n : ℝ) ≤ Cn) ∧ Tendsto (fun n => Δ n 2) atTop (𝓝 0))
    (hint : ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ n (b : Fin (2 + 1)) (k : ℕ), k ≤ 4 → Integrable (fun ω =>
      affFieldEnv a η0 L (affEps Δ εb) n b ω ^ k * min C₀ ((K n : ℝ) *
        (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq)))
    (hI2 : ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ b : Fin (2 + 1), Δ n b ^ 2 * ∫ ω,
      affFieldEnv a η0 L (affEps Δ εb) n b ω ^ 2 * min C₀ ((K n : ℝ) *
        (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq) ≤ C)
    (hI4 : ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ b : Fin (2 + 1), Tendsto (fun n => Δ n b ^ 4 * ∫ ω,
      affFieldEnv a η0 L (affEps Δ εb) n b ω ^ 4 * min C₀ ((K n : ℝ) *
        (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq)) atTop (𝓝 0)) :
    ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyRepM L K xd Δ hΔ σ0sq hσ
      (affDrE a η0 L Δ σ0sq) (affD2rE a η0 L Δ σ0sq)
      (fun n b z => Δ n b * affEnv a η0 L σ0sq (affEps Δ εb) n b z)).LocalM := by
  have hΔ0 : Tendsto (fun n => Δ n 0) atTop (𝓝 0) := hΔj 0
  have hΔ1 : Tendsto (fun n => Δ n 1) atTop (𝓝 0) := hΔj 1
  have hsq : Tendsto (fun n => Real.sqrt (Δ n 1)) atTop (𝓝 0) := by
    simpa using hΔ1.sqrt
  have hh : 0 < (β0 - βm) / 2 := by linarith
  refine affRep_localM a ha hdm hmβ τ0 η0 L K xd Δ hΔ σ0sq hσ (affEps Δ εb)
    (fun n => le_min (Real.sqrt_nonneg _) hεb.le)
    ((hsq.eventually (gt_mem_nhds hh)).mono fun n hn => (min_le_left _ _).trans_lt hn) hD hxD ?_ hint hI2 hI4
    hnz ?_
  · -- balls
    intro T
    set T' := max T 0
    have e0 := eventually_le_one_of_tendsto (by simpa using hΔ0.mul_const T')
    have e1 := eventually_le_one_of_tendsto (f := fun n => 2 * |Δ n 1 * L n| * T')
      (by simpa using ((hΔL.abs).const_mul 2).mul_const T')
    have e2 := eventually_le_one_of_tendsto (by simpa using hsq.mul_const T')
    have e3 := eventually_le_one_of_tendsto (by simpa using (hnz.2.div_const σ0sq).mul_const T')
    have e4 : ∀ᶠ n in atTop, Δ n 1 * T' < εb :=
      (by simpa using hΔ1.mul_const T' : Tendsto (fun n => Δ n 1 * T') atTop (𝓝 0)).eventually (gt_mem_nhds hεb)
    filter_upwards [e0, e1, e2, e3, e4] with n h0 h1 h2 h3 h4 u hu
    have hu' : ∀ i, |u i| ≤ T' := fun i => by
      have := (norm_le_pi_norm u i).trans (mem_closedBall_zero_iff.1 hu)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    have hT' : 0 ≤ T' := le_max_right _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos (hΔ n 0)]
      exact (mul_le_mul_of_nonneg_left (hu' 0) (hΔ n 0).le).trans h0
    · have e : |2 * L n * Δ n 1 * u 1| = 2 * |Δ n 1 * L n| * |u 1| := by
        simp only [abs_mul, abs_two]; ring
      rw [e]
      exact (mul_le_mul_of_nonneg_left (hu' 1) (by positivity)).trans h1
    · rw [abs_mul, abs_of_pos (hΔ n 1)]
      have hs := Real.sqrt_nonneg (Δ n 1)
      have e : Δ n 1 = Real.sqrt (Δ n 1) * Real.sqrt (Δ n 1) := (Real.mul_self_sqrt (hΔ n 1).le).symm
      have hT : Δ n 1 * |u 1| ≤ Δ n 1 * T' := mul_le_mul_of_nonneg_left (hu' 1) (hΔ n 1).le
      refine le_min ?_ (hT.trans h4.le)
      calc Δ n 1 * |u 1| ≤ Δ n 1 * T' := hT
        _ = Real.sqrt (Δ n 1) * (Real.sqrt (Δ n 1) * T') := by rw [← mul_assoc, ← e]
        _ ≤ Real.sqrt (Δ n 1) * 1 := mul_le_mul_of_nonneg_left h2 hs
        _ = Real.sqrt (Δ n 1) := mul_one _
    · rw [abs_mul, abs_of_pos (div_pos (hΔ n 2) hσ)]
      exact (mul_le_mul_of_nonneg_left (hu' 2) (div_pos (hΔ n 2) hσ).le).trans h3
  · -- local sup
    intro b A ε hε
    set Λ := |Real.log (a η0)| + |Real.log (a η0 + A ^ 2)|
    set Cl := Real.exp 2 * Real.exp Λ
    have hΛ : 0 ≤ Λ := by positivity
    have hCl : 0 < Cl := by positivity
    have hlim0 : Tendsto (fun n => Δ n 0 * Cl) atTop (𝓝 0) := by simpa using hΔ0.mul_const Cl
    have hlim1 : Tendsto (fun n => Cl * (2 * |Δ n 1 * L n| + Δ n 1 * Λ)) atTop (𝓝 0) := by
      simpa using (((hΔL.abs).const_mul 2).add (hΔ1.mul_const Λ)).const_mul Cl
    filter_upwards [(hlim0.eventually (gt_mem_nhds hε)), (hlim1.eventually (gt_mem_nhds hε)),
      eventually_le_one_of_tendsto hsq] with n h0 h1 hs1 ω hω
    have hl := abs_lamA_le a η0 (ha η0) hω
    have hE : affE a η0 (affEps Δ εb) n ω ≤ Cl := by
      unfold affE
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      calc affEps Δ εb n * |lamA a η0 ω| ≤ 1 * Λ :=
            mul_le_mul ((min_le_left _ _).trans hs1) hl (abs_nonneg _) zero_le_one
        _ = Λ := one_mul _
    fin_cases b
    · show Δ n 0 * affFieldEnv a η0 L (affEps Δ εb) n 0 ω ≤ ε
      simp only [affFieldEnv, ite_true]
      exact (mul_le_mul_of_nonneg_left hE (hΔ n 0).le).trans h0.le
    · show Δ n 1 * affFieldEnv a η0 L (affEps Δ εb) n 1 ω ≤ ε
      simp only [affFieldEnv, show (1 : Fin (2 + 1)) ≠ 0 by decide, ite_false, ite_true]
      have hE0 : 0 ≤ affE a η0 (affEps Δ εb) n ω :=
        zero_le_one.trans (one_le_affE a η0 _ (fun n => le_min (Real.sqrt_nonneg _) hεb.le) n ω)
      have hab : Δ n 1 * |2 * L n - lamA a η0 ω| ≤ 2 * |Δ n 1 * L n| + Δ n 1 * Λ := by
        have := abs_sub (2 * L n) (lamA a η0 ω)
        rw [abs_mul (Δ n 1) (L n), abs_of_pos (hΔ n 1)]
        have e : |2 * L n| = 2 * |L n| := by rw [abs_mul]; norm_num
        rw [e] at this
        nlinarith [hΔ n 1]
      calc Δ n 1 * (affE a η0 (affEps Δ εb) n ω * |2 * L n - lamA a η0 ω|)
          = affE a η0 (affEps Δ εb) n ω * (Δ n 1 * |2 * L n - lamA a η0 ω|) := by ring
        _ ≤ Cl * (2 * |Δ n 1 * L n| + Δ n 1 * Λ) :=
            mul_le_mul hE hab (mul_nonneg (hΔ n 1).le (abs_nonneg _)) hCl.le
        _ ≤ ε := h1.le
    · show Δ n 2 * affFieldEnv a η0 L (affEps Δ εb) n 2 ω ≤ ε
      simp [affFieldEnv, hε.le]

open GaussianLean.Taper in
/-- **`HypNlBetaLocal` for the affine-link Matérn family, natural norming, concrete representation**
(`prop:nlbeta`(b)): the local atoms are read on `noisyRepM … affDrE affD2rE (Δ·affEnv)` with `Δ = natΔ`,
`εₙ = Δₙ₁^{1/2}`; `LocalM` comes from `affRep_localM_of_orders` (orders from `natΔ_orders`, noise from
`natΔ_noise`). Remaining inputs: the three scalar field-integral inputs (`hint`, `hI2`, `hI4`) and the non-local
atoms `hH`. -/
theorem nlbeta_hypNlBetaLocal_affFamily_nat (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (hint : ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ n (b : Fin (2 + 1)) (k : ℕ), k ≤ 4 → Integrable (fun ω =>
      affFieldEnv a η0 L (affEps ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) ((2 * β0 - d) / 16))
        n b ω ^ k * min C₀ ((K n : ℝ) * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq)))
    (hI2 : ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ b : Fin (2 + 1),
      (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b ^ 2 * ∫ ω,
      affFieldEnv a η0 L (affEps ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) ((2 * β0 - d) / 16))
        n b ω ^ 2 * min C₀ ((K n : ℝ) * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq) ≤ C)
    (hI4 : ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ b : Fin (2 + 1), Tendsto (fun n =>
      (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b ^ 4 * ∫ ω,
      affFieldEnv a η0 L (affEps ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) ((2 * β0 - d) / 16))
        n b ω ^ 4 * min C₀ ((K n : ℝ) * (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 ω / σ0sq))
        atTop (𝓝 0))
    (H : Set (P2Vec r))
    (hH : ∀ η ∈ H, (∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop, c1 ≤ A.specLo n 0 η ∧ A.specHi n 0 η ≤ C1) ∧
      (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ η0 η, A.nuis1 n 0 η') ∧ A.baseB η)
    (Ds : P2Design (((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyCov L K xd
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
        (A.withL2Local ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyRepM L K xd
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ
          (affDrE a η0 L ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
          (affD2rE a η0 L ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
          (fun n b z => (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b *
            affEnv a η0 L σ0sq (affEps ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
              ((2 * β0 - d) / 16)) n b z)) d)))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d) :
    Ds.HypNlBetaLocal (fun n => (K n : ℝ)) H := by
  obtain ⟨-, hlog⟩ := linkNlBeta_natΔ_orders a (affLinkData hmβ) ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD
    hx A hK hfill
  have hnz := (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_noise L K xd σ0sq hσ hd hD hxD A hK
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hNT : Tendsto (fun n => noiseFreq β0 (K n)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (tendsto_natCast_atTop_atTop.comp hK)
  have hlogT : ∀ᶠ n in atTop, 1 ≤ Real.log (noiseFreq β0 (K n)) :=
    (Real.tendsto_log_atTop.comp hNT).eventually_ge_atTop 1
  have hΔj : ∀ j : Fin 2, Tendsto (fun n => (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n (Fin.castSucc j)) atTop (𝓝 0) := by
    intro j
    refine squeeze_zero' (Eventually.of_forall fun n => ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq n _).le) ?_ (hlog j)
    filter_upwards [hlogT] with n hn
    have := (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq n (Fin.castSucc j)
    nlinarith
  have hΔL : Tendsto (fun n => (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * L n) atTop (𝓝 0) := by
    have h := hlog 1
    simp_rw [hL, Lsc]
    exact h
  have hLoc := affRep_localM_of_orders a ha hdm hmβ τ0 η0 L K xd ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq)
    σ0sq hσ hD hxD (εb := (2 * β0 - d) / 16) (by linarith) hΔj hΔL (Cn := 4 * σ0sq ^ 2) hnz hint hI2 hI4
  exact nlbeta_hypNlBetaLocal_linkFamily_rep a (affLinkData hmβ) ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD
    hx A hK hfill hcK hKn _ _ _ hLoc H hH Ds hCm hmenv

end Aff

end MLEJets.NlBeta

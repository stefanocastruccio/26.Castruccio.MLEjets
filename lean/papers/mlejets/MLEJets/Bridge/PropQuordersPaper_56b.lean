import MLEJets.Bridge.P1CorVerifyDInfo51r
import MLEJets.Bridge.NlBetaQumleLocal51s
import MLEJets.NlBetaQuOrders

/-!
# `prop:quorders` (exact orders on quasi-uniform designs), the whole statement

Paper: `supp/part1.tex` l.613-618. Clause map of **`prop_quorders_paper_56b`** (a conjunction of the two cases):

*Smoothness known* (`quorders_known_paper_56b`, on the paper's local family `P : P1ScoreLocal'`, whose fields are
`ass:ellip` and `ass:score`(a); `ass:nlnondeg` = `hγd, hslow, hdiff, hgrad, hbl, hgr`):
* K1. first part of `ass:quasi` only: `∃ c > 0`, for large `n`, `∀ v`, `vᵀIₙv ≥ cΣ_av_a²∫_{|ω|<n^{1/d}}m_a²`;
* K2. first part of `ass:quasi` only: `ass:info` (`InfoAss`) (last sentence of the proposition);
* K3. whole of `ass:quasi`: mass at high frequencies, moments of every order, points `n^{-C}` apart.

*Smoothness unknown* (`quorders_unknown_paper_56b`, on the paper's local family `L : NlBetaLocal`; `ass:nlbeta`(i) =
fields and `hLd, hLb, hsdiff, hsenv, hsgrad, hβgrad`, `ass:nlbeta`(ii) = `hbl, hgr`; centring `𝓛ₙ = (1/d)log n`):
* U1. first part of `ass:quasi` only: the lower bound for all `v`, with `m_β = 1 + |log{(1+|ω|)n^{-1/d}}|`;
* U2. whole of `ass:quasi`: `ass:info`: diagonal orders, `λ_min(Γₙ) ≥ c`, `∫m_β⁴dμ_T ≤ Cn`, points `n^{-C}` apart;
* U3. whole of `ass:quasi`: `μ_T(|ω| > Mn^{1/d}) ≤ CM^{d-2β₀}n` for `M ≥ 1`, `∫m_β^kdμ_T ≤ C_kn` for every `k`.

The model `Pe` (known) and the global family `P` (unknown) are extensions of the paper's local families, equal to
them near `Θ`; only their values at the truth enter `Iₙ` and `μ_T`. A global `P` as required exists by
`NlBetaLocal.exists_extend` (part of `prop_quorders_paper_56b`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Skeleton.LK MLEJets.Part1Lower GaussianLean.Taper GaussianLean.Christoffel MLEJets.NlBeta
open scoped ENNReal

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "wR" => GaussianLean.R1.wP

/-- The consequences of the separation of `ass:quasi` in `prop:quorders`: mass of `μ_T = k_Tf₀λ` above `Mn^{1/d}`,
moments of `m_β` of every order, and the points `n^{-C}` apart. -/
def QuasiMass56b (f0 : E → ℝ) (β0 : ℝ) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ n, 1 ≤ K n → ∀ M : ℝ, 1 ≤ M →
    volume.withDensity (christDens f0 (Finset.univ.image (x n))) {ω | M * (K n : ℝ) ^ (1 / (d : ℝ)) < ‖ω‖} ≤
      ENNReal.ofReal (C * M ^ ((d : ℝ) - 2 * β0) * K n)) ∧
  (∀ k : ℕ, ∃ Ck : ℝ, ∀ n, 1 ≤ K n →
    ∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (K n : ℝ) d ω ^ k)
      ∂(volume.withDensity (christDens f0 (Finset.univ.image (x n)))) ≤ ENNReal.ofReal (Ck * K n)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ j k, j ≠ k → (K n : ℝ) ^ (-C) ≤ dist (x n j) (x n k))

/-- **`prop:quorders`, second sentence**, from two-sided power bounds and the separation of `ass:quasi`. -/
theorem quasiMass_of_sep_56b (hd : 1 ≤ d) {β0 c0 C0 : ℝ} (hβd : (d : ℝ) < 2 * β0) (hc0 : 0 < c0) {f0 : E → ℝ}
    (hfm : Measurable f0) (hflo : ∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β0)) ≤ f0 ω)
    (hfhi : ∀ ω, f0 ω ≤ C0 * (1 + ‖ω‖) ^ (-(2 * β0)))
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n)) (hKt : Tendsto K atTop atTop)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (K n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k)) :
    QuasiMass56b f0 β0 K x := by
  classical
  have : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hcard : ∀ n, (Finset.univ.image (x n)).card = K n := fun n => by
    rw [Finset.card_image_of_injective _ (hx n)]; simp
  have hTD : ∀ n, ∀ t ∈ Finset.univ.image (x n), t ∈ D := fun n t ht => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j
  have hTsep : ∀ n, ∀ t ∈ Finset.univ.image (x n), ∀ s ∈ Finset.univ.image (x n), t ≠ s →
      cs * ((Finset.univ.image (x n)).card : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist t s := by
    intro n t ht s hs hts
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
    rw [hcard]
    exact hsep n j k (fun h => hts (by rw [h]))
  have hmom : ∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, ∀ n, 1 ≤ K n →
      ∫⁻ ω, ENNReal.ofReal (MLEJets.Part1Partials.mBeta (K n : ℝ) d ω ^ k)
        ∂(volume.withDensity (christDens f0 (Finset.univ.image (x n)))) ≤ ENNReal.ofReal (Ck * K n) := by
    intro k hk
    obtain ⟨Ck, h⟩ := Wendland.quorders_moment_sep (d := d) hd hβd hc0 hfm hflo hfhi hcs hDb hk
    refine ⟨Ck, fun n hn => ?_⟩
    have := h (Finset.univ.image (x n)) (by rw [hcard]; exact hn) (hTD n) (hTsep n)
    rwa [hcard] at this
  refine ⟨?_, ?_, 1 / (d : ℝ) + 1, by positivity, ?_⟩
  · obtain ⟨C, hC, h⟩ := Wendland.quorders_mass_high_sep (d := d) hd hβd hc0 hfm hflo hfhi hcs
    refine ⟨C, hC, fun n hn M hM => ?_⟩
    have := h (Finset.univ.image (x n)) (by rw [hcard]; exact hn) (hTsep n) M hM
    rwa [hcard] at this
  · intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨C1, h1⟩ := hmom 1 le_rfl
      refine ⟨C1, fun n hn => le_trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_) (h1 n hn)⟩
      rw [pow_zero, pow_one]
      unfold MLEJets.Part1Partials.mBeta
      linarith [abs_nonneg (Real.log ((1 + ‖ω‖) * (K n : ℝ) ^ (-(1 / (d : ℝ)))))]
    · exact hmom k hk
  · filter_upwards [(tendsto_natCast_atTop_atTop.comp hKt).eventually_ge_atTop (1 / cs),
      hKt.eventually_ge_atTop 1] with n hn hn1 j k hjk
    exact MLEJets.Part1Partials.quorders_sep hcs (by exact_mod_cast hn1) hn (hsep n j k hjk)

namespace P1ScoreFamily

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d)

/-- **`prop:quorders`, lower bound for all `v`, smoothness known**, from `ass:nlnondeg` and the first part of
`ass:quasi`. -/
theorem quorders_lower_known_56b (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wR (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, v b * P.sc b ω) ^ 2)
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n)) (hKt : Tendsto K atTop atTop)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) {Cf : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Cf * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
      c * ∑ a, v a ^ 2 * P.Jm K n a ≤ v ⬝ᵥ (P.Iθ K x hx n *ᵥ v) := by
  obtain ⟨Q, Sf, τ, ε₀, hpb⟩ := P.quPbInputs_concrete hd hγd hslow hdiff hgrad hbl hgr hx hK₂
    (tendsto_natCast_atTop_atTop.comp hKt) hfill
  exact Part1Partials.quorders_lower hpb

end P1ScoreFamily

namespace P1ScoreLocal'

variable (P : P1ScoreLocal' q N d)

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ)
  (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

/-- **`prop:quorders`, smoothness known** (clauses K1-K3 of the module docstring). `Θ`, `R`, `Dset`, `O` and the atoms
only name the model. The truth `β₀ = s/2`. -/
theorem quorders_known_paper_56b (hd : 1 ≤ d)
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n))
    (hKt : Tendsto K atTop atTop) {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) {Cf : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Cf * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤
      Cg * wR (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b,
      cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, v b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
      c * ∑ a, v a ^ 2 * ∫ ω in ball (0 : E) ((K n : ℝ) ^ ((d : ℝ)⁻¹)), wR (P.γ a) ω ^ 2 ≤
        v ⬝ᵥ (P1ScoreFamily.Iθ (Pe) K x hx n *ᵥ v)) ∧
    InfoAss (P1ScoreFamily.model (Pe) K x hx Θ Dset O trE2 kl₁ kl₂) ∧
    (∀ cs : ℝ, 0 < cs → (∀ n j k, j ≠ k → cs * (K n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k)) →
      QuasiMass56b (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) (P.s / 2) K x) := by
  refine ⟨?_, P.cor_verify_d_info_paper_51r hR hΘc hΘcv hΘU hΘ hd hx hKt hDb hxD hK₂ hfill hγd hslow hdiff hgrad
    hbl hgr Dset O trE2 kl₁ kl₂, fun cs hcs hsep => ?_⟩
  · set Dr := P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ) with hDr
    have hθ0 : P.θ0 ∈ Θ := mem_of_mem_nhds hΘ
    obtain ⟨εm, hεm, hmarg⟩ := P.toLocal.retΘ_margin hΘc hΘcv hΘU hθ0
    have hΘW : Θ ⊆ Dr.W := fun θ hθ => hmarg θ hθ θ (by simpa using hεm)
    have hsc : ∀ a, (Pe).sc a = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := fun a => funext (ret_sc_q P Dr hR a)
    have hℓ0 : (Pe).ℓ (Pe).θ0 (Pe).η0 = P.ℓ P.θ0 P.η0 := funext (P.ret_ℓ_eq Dr hR (hΘW hθ0))
    have h := (Pe).quorders_lower_known_56b hd (fun a => hγd a) (by rw [hℓ0]; exact hslow)
      (fun b => by rw [hsc]; exact hdiff b)
      (by obtain ⟨Cg, h⟩ := hgrad; exact ⟨Cg, fun b ω => by rw [hsc]; exact h b ω⟩)
      (by obtain ⟨cb, hcb, h⟩ := hbl; exact ⟨cb, hcb, h.mono fun K' hK' b => by rw [hsc]; exact hK' b⟩)
      (by
        obtain ⟨lam, hlam, h⟩ := hgr
        exact ⟨lam, hlam, h.mono fun K' hK' v => by simp only [hsc]; exact hK' v⟩) hx hKt hK₂ hfill
    have eJ : ∀ n a, (Pe).Jm K n a = ∫ ω in ball (0 : E) ((K n : ℝ) ^ ((d : ℝ)⁻¹)), wR (P.γ a) ω ^ 2 :=
      fun n a => integral_congr_ae (Eventually.of_forall fun ω => (Part1Lower.wP_sq_eq_wN_sq (P.γ a) ω).symm)
    simp only [eJ] at h
    exact h
  · have e : 2 * (P.s / 2) = P.s := by ring
    exact quasiMass_of_sep_56b hd (by rw [e]; exact P.s_gt) P.c0_pos
      (Real.measurable_exp.comp (P.meas _ P.θ0_mem _ P.η0_mem)) (by rw [e]; exact P.lo) (by rw [e]; exact P.hi)
      hx hKt hDb hxD hcs hsep

end P1ScoreLocal'

end MLEJets.Bridge

namespace MLEJets.NlBeta.NlBetaLocal

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 MLEJets.Part1Lower GaussianLean.Taper

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {q r : ℕ} (L : NlBetaLocal q r d)

/-- **`prop:quorders`, smoothness unknown** (clauses U1-U3 of the module docstring), in the coordinates centred at
`𝓛ₙ = (1/d)log n`, for any global `NlBetaFamily` `P` that agrees with the paper's local family `L` near the truth. -/
theorem quorders_unknown_paper_56b (P : NlBetaFamily q r d) {Θc : Set (Fin q → ℝ)}
    (h0 : L.ϑ0 ∈ Θc) {δ : ℝ} (hδ : 0 < δ) (hϑ : P.ϑ0 = L.ϑ0) (hη : P.η0 = L.η0) (hiτ : P.iτ = L.iτ)
    (hiβ : P.iβ = L.iβ) (hβ0 : P.β0 = L.β0)
    (hagree : ∀ θ : Fin q → ℝ, (∃ θ' ∈ Θc, ‖θ - θ'‖ < δ) → ∀ η ∈ L.H', ∀ ω,
      P.ℓ θ η ω = L.ℓ θ η ω ∧ P.Dℓ θ η ω = L.Dℓ θ η ω)
    (hd : 1 ≤ d) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => L.ℓ L.ϑ0 L.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (L.sc b))
    (hsenv : ∀ b, b ≠ L.iτ → b ≠ L.iβ → ∀ ω, |L.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ L.iτ → b ≠ L.iβ → ∀ ω, ‖fderiv ℝ (L.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (L.sc L.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), L.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * L.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ L.iτ → b ≠ L.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), L.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hKt : Tendsto Kd atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ)))) :
    let Lc : ℕ → ℝ := fun n => 1 / (d : ℝ) * Real.log (Kd n)
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
      c * ∑ a, v a ^ 2 * P.menvβ Kd γ n a ≤ v ⬝ᵥ (P.Iβ Lc Kd x hx n *ᵥ v)) ∧
    ∀ cs : ℝ, 0 < cs →
      (∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k)) →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, (∀ a, c * P.menvβ Kd γ n a ≤ P.Iβ Lc Kd x hx n a a) ∧
        ∀ u : Fin q → ℝ, c * (u ⬝ᵥ u) ≤ quad (diagonal (fun a => 1 / √(P.Iβ Lc Kd x hx n a a)) *
          P.Iβ Lc Kd x hx n * diagonal (fun a => 1 / √(P.Iβ Lc Kd x hx n a a))) u) ∧
      QuasiMass56b (fun ω => Real.exp (L.ℓ L.ϑ0 L.η0 ω)) L.β0 Kd x := by
  intro Lc
  have hℓ := extend_ℓ0 P h0 hδ hϑ hη hagree
  have hsc := extend_sc P h0 hδ hϑ hη hagree
  have hsig := extend_sigK P h0 hδ hϑ hη hiβ hagree
  have hf0 : P.f0 = fun ω => Real.exp (L.ℓ L.ϑ0 L.η0 ω) := by
    funext ω; show Real.exp (P.ℓ P.ϑ0 P.η0 ω) = _; rw [hℓ]
  have hslow : SlowVar P.f0 := by rw [hf0]; exact slowVar_of_gradLog Lω hCL hLd hLb
  have hL : ∀ n, |Lc n - Real.log (Kd n) / d| ≤ (0 : ℝ) := fun n => by
    have : Lc n - Real.log (Kd n) / d = 0 := by simp only [Lc]; ring
    rw [this, abs_zero]
  have hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hKt
  rw [← hiτ] at hsenv hsgrad hbl
  rw [← hiβ] at hsenv hsgrad hbl hβgrad
  simp only [← hsc] at hsdiff hsenv hsgrad hbl hβgrad
  simp only [← hsig] at hgr
  refine ⟨P.nlbetaN_quorders_lower hd Lc Kd x hx hslow γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hK₂ hK hfill hL,
    fun cs hcs hsep => ⟨?_, ?_⟩⟩
  · exact (P.nlbetaN_quorders hd Lc Kd x hx hslow γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD hK₂ hK hfill hcs
      hsep hL).2.1
  · exact quasiMass_of_sep_56b hd L.dim_lt L.c0_pos
      (Real.measurable_exp.comp (L.meas _ L.ϑ0_mem _ L.η0_mem)) L.lo L.hi hx hKt hDb hxD hcs hsep

end MLEJets.NlBeta.NlBetaLocal

namespace MLEJets.Bridge

/-- **`prop:quorders`, the whole statement**: smoothness known, smoothness unknown, and the existence of the global
extension used in the unknown case (clause map in the module docstring; each conjunct is the full statement of the
named theorem). -/
theorem prop_quorders_paper_56b :
    (type_of% @P1ScoreLocal'.quorders_known_paper_56b) ∧
    (type_of% @MLEJets.NlBeta.NlBetaLocal.quorders_unknown_paper_56b) ∧
    (type_of% @MLEJets.NlBeta.NlBetaLocal.exists_extend) :=
  ⟨@P1ScoreLocal'.quorders_known_paper_56b, @MLEJets.NlBeta.NlBetaLocal.quorders_unknown_paper_56b,
    @MLEJets.NlBeta.NlBetaLocal.exists_extend⟩

end MLEJets.Bridge

#print axioms MLEJets.Bridge.prop_quorders_paper_56b

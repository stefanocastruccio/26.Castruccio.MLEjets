import MLEJets.Bridge.MaternNlBetaI_52t
import MLEJets.NlBetaFamily

/-!
# `ass:nlbeta`(i)–(iv) for Matérn, `d ≥ 4`, in the form of the fields of `NlBetaAss_52m`

The 52m package `NlBetaFamily.NlBetaAss_52m` (`MLEJets/Bridge/NlBetaAss_52m.lean`, work copy `r52d`, not imported here)
states `ass:nlbeta` for an `NlBetaFamily`. This file restates the Matérn results of `MaternNlBeta{I,II,III,IV}_52t` for
ANY `P : NlBetaFamily 3 r d` that is the Matérn family on an open set `Θ'` (`MaternOn_52t`: `iτ = 0`, `iβ = 2`, and
`ℓ_{ϑ,η}(ω) = τ − β log(a + |ω|²)` for `ϑ ∈ Θ'`, every nuisance value; the nuisance is inert since the range is a jet
coordinate), in the exact shape of the package fields:

| package field | here |
|---|---|
| `nearID` (iv) | **`MaternOn_52t.nearID_52t`** (`Q^{(K)}` as `QK`; `QK = QK_52m (fun _ => 2)` by unfolding under `iτ = 0`, `iβ = 2`) |
| `gram` (ii) | **`MaternOn_52t.gram_52t`** (`gs_52t` is `gramSys_52m` written out) |
| `nondeg_b` (ii) | **`MaternOn_52t.nondeg_b_52t`** (`γ_a = 2`) |
| `sep` (iii) | **`MaternOn_52t.sep_52t`** |
| `twoSided` (i) | **`MaternOn_52t.twoSided_52t`** |
| `Fβ`, `Fj` (i) | **`MaternOn_52t.F1_52t`** |
| `D2`, `F2jk`, `F2jβ`, `F2ββ` (i) | **`MaternOn_52t.D2_52t`**, **`MaternOn_52t.F2_52t`** (with `D2ℓ = mD2ℓ`) |
| `gradω` (i) | **`MaternOn_52t.gradω_52t`** |

`Dℓ = mDℓ` on `Θ'` (`MaternOn_52t.Dℓ_eq_52t`) follows from `d1` and the openness of `Θ'` (uniqueness of the derivative).
Not covered here: an `NlBetaFamily` instance for Matérn with `(τ, a, β)` (it needs global links for `a > 0` and
`β > d/2` as `linkNlBeta` does for `d ≤ 3`), `D2cont`, the nuisance fields (trivial for this family), and the setting
fields (`box`, `Θ ⊆ Θ'`, …) that only concern the choice of `Θ, Θ'`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.MaternNlBetaR52t

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1 MLEJets.NlBeta GaussianLean.Skeleton

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`P` is the Matérn `(τ, a, β)` family on the open set `Θ'`.** -/
structure MaternOn_52t {r : ℕ} (P : NlBetaFamily 3 r d) (Θ' : Set (Fin 3 → ℝ)) : Prop where
  iτ : P.iτ = 0
  iβ : P.iβ = 2
  isOpen : IsOpen Θ'
  mem0 : P.ϑ0 ∈ Θ'
  a_pos : ∀ θ ∈ Θ', 0 < θ 1
  ell : ∀ θ ∈ Θ', ∀ η ω, P.ℓ θ η ω = mEll θ ω

namespace MaternOn_52t

variable {r : ℕ} {P : NlBetaFamily 3 r d} {Θ' : Set (Fin 3 → ℝ)}

lemma β0_eq_52t (h : MaternOn_52t P Θ') : P.β0 = P.ϑ0 2 := by
  rw [← P.β0_eq, h.iβ]

/-- The score of `P` is the Matérn score on `Θ'`. -/
theorem Dℓ_eq_52t (h : MaternOn_52t P Θ') {θ : Fin 3 → ℝ} (hθ : θ ∈ Θ') (η : P2Vec r) (ω : E) :
    P.Dℓ θ η ω = mDℓ θ ω := by
  have hpos : 0 < θ 1 + ‖ω‖ ^ 2 := by have := h.a_pos θ hθ; positivity
  have h1 := P.d1 θ η ω
  have h2 : HasFDerivAt (fun t => P.ℓ t η ω) (mDℓ θ ω) θ :=
    (hasFDerivAt_mEll hpos).congr_of_eventuallyEq
      (Filter.eventually_of_mem (h.isOpen.mem_nhds hθ) fun t ht => h.ell t ht η ω)
  exact h1.unique h2

/-- **`ass:nlbeta`(iv)** (`nearID`), nuisance at `η₀`. -/
theorem nearID_52t (h : MaternOn_52t P Θ') (hd : 4 ≤ d) {Θ : Set (Fin 3 → ℝ)} (hΘΘ : Θ ⊆ Θ') {al au T : ℝ}
    (hal : 0 < al) (hβ0 : 0 < P.β0) (ha0 : al ≤ P.ϑ0 1 ∧ P.ϑ0 1 ≤ au)
    (hΘ : ∀ θ ∈ Θ, al ≤ θ 1 ∧ θ 1 ≤ au ∧ |θ 0 - P.ϑ0 0| ≤ T) :
    ∀ C0 : ℝ, ∃ c' C1 : ℝ, 0 < c' ∧ 0 < C1 ∧ ∀ᶠ K in atTop, ∀ θ ∈ Θ,
      |θ P.iβ - P.β0| ≤ C0 / Real.log K →
        c' * QK (d := d) K P.ϑ0 θ - C1 ≤
          ∫ ω in {ω : E | ‖ω‖ ≤ K}, (Real.exp (P.ℓ θ P.η0 ω - P.ℓ P.ϑ0 P.η0 ω) - 1) ^ 2 := by
  intro C0
  rw [h.β0_eq_52t] at hβ0 ⊢
  obtain ⟨c', C1, hc, hC, hev⟩ := matern_nearID_52t (d := d) hd hal hβ0 ha0 hΘ C0
  refine ⟨c', C1, hc, hC, hev.mono fun K hK θ hθ hβ => ?_⟩
  rw [h.iβ] at hβ
  have e : ∀ ω : E, P.ℓ θ P.η0 ω - P.ℓ P.ϑ0 P.η0 ω = mEll θ ω - mEll P.ϑ0 ω := fun ω => by
    rw [h.ell θ (hΘΘ hθ), h.ell P.ϑ0 h.mem0]
  simp only [e]
  exact hK θ hθ hβ

/-- **`ass:nlbeta`(iii)** (`sep`), every nuisance value. -/
theorem sep_52t (h : MaternOn_52t P Θ') (hd : 0 < d) {Θ : Set (Fin 3 → ℝ)} (hΘΘ : Θ ⊆ Θ') {H : Set (P2Vec r)}
    {au B : ℝ} (ha0 : P.ϑ0 1 ≤ au) (hβ0 : 0 < P.β0) (hΘ : ∀ θ ∈ Θ, θ 1 ≤ au ∧ |θ 2| ≤ B) :
    ∃ c > 0, ∀ᶠ K in atTop, ∀ θ ∈ Θ, ∀ η ∈ H, 1 / Real.log K ≤ |θ P.iβ - P.β0| → ∀ a : ℝ,
      c * min ((θ P.iβ - P.β0) ^ 2) 1 ≤
        K ^ (-(d : ℝ)) * ∫ ω in {ω : E | K / 2 ≤ ‖ω‖ ∧ ‖ω‖ ≤ K},
          min ((P.ℓ θ η ω - P.ℓ P.ϑ0 P.η0 ω - a) ^ 2) 1 := by
  rw [h.β0_eq_52t] at hβ0 ⊢
  rw [h.iβ]
  obtain ⟨c, hc, hev⟩ := matern_sep_52t (d := d) (Θ := Θ) (au := au) (B := B) hd
    ⟨h.a_pos _ h.mem0, ha0⟩ hβ0 fun θ hθ => ⟨h.a_pos θ (hΘΘ hθ), (hΘ θ hθ).1, (hΘ θ hθ).2⟩
  refine ⟨c, hc, hev.mono fun K hK θ hθ η _ hβ a => ?_⟩
  have e : ∀ ω : E, P.ℓ θ η ω - P.ℓ P.ϑ0 P.η0 ω - a = mEll θ ω - mEll P.ϑ0 ω - a := fun ω => by
    rw [h.ell θ (hΘΘ hθ), h.ell P.ϑ0 h.mem0]
  simp only [e]
  exact hK θ hθ hβ a

/-- The score system of `ass:nlbeta`(ii) written as in `gramSys_52m`. -/
def gs_52t (P : NlBetaFamily 3 r d) (K : ℝ) (a : Fin 3) (ω : E) : ℝ :=
  if a = P.iτ then 1 else if a = P.iβ then P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) + 2 * Real.log K
  else P.Dℓ P.ϑ0 P.η0 ω (Pi.single a 1)

lemma gs_eq_52t (h : MaternOn_52t P Θ') (K : ℝ) (a : Fin 3) (ω : E) :
    gs_52t P K a ω = gramSys P.ϑ0 K a ω := by
  have hD := h.Dℓ_eq_52t h.mem0 P.η0 ω
  simp only [gs_52t, gramSys, h.iτ, h.iβ]
  rw [hD]
  fin_cases a
  · simp
  · simp [mDℓ_a]
  · simp [mDℓ_beta]

/-- **`ass:nlbeta`(ii), Gram part** (`gram`). -/
theorem gram_52t (h : MaternOn_52t P Θ') (hd : 4 ≤ d) (hβ0 : 0 < P.β0) :
    ∃ c > 0, ∀ᶠ K in atTop, ∀ v : Fin 3 → ℝ,
      c * ∑ a, v a ^ 2 * ∫ ω in (bandK K : Set E), gs_52t P K a ω ^ 2 ≤
        ∫ ω in (bandK K : Set E), (∑ a, v a * gs_52t P K a ω) ^ 2 := by
  rw [h.β0_eq_52t] at hβ0
  obtain ⟨c, hc, hev⟩ := matern_gram_52t (d := d) hd (h.a_pos _ h.mem0) hβ0
  refine ⟨c, hc, hev.mono fun K hK v => ?_⟩
  simp only [h.gs_eq_52t]
  exact hK v

/-- **`ass:nlbeta`(ii), `b_j` part** (`nondeg_b`, `γ_a = 2`). -/
theorem nondeg_b_52t (h : MaternOn_52t P Θ') (hβ0 : 0 < P.β0) (K : ℝ) :
    ∀ j : Fin 3, j ≠ P.iτ → j ≠ P.iβ →
      P.ϑ0 2 ^ 2 / max (P.ϑ0 1) 1 ^ 2 * ∫ ω in (bandK K : Set E), GaussianLean.R1.wP 2 ω ^ 2 ≤
        ∫ ω in (bandK K : Set E), P.Dℓ P.ϑ0 P.η0 ω (Pi.single j 1) ^ 2 := by
  intro j hjτ hjβ
  rw [h.iτ] at hjτ
  rw [h.iβ] at hjβ
  rw [h.β0_eq_52t] at hβ0
  have hj : j = 1 := by fin_cases j <;> simp_all
  subst hj
  have e : ∀ ω : E, P.Dℓ P.ϑ0 P.η0 ω (Pi.single 1 1) = gramSys P.ϑ0 K 1 ω := fun ω => by
    rw [h.Dℓ_eq_52t h.mem0 P.η0 ω, mDℓ_a]; simp [gramSys]
  simp only [e]
  exact matern_nondeg_b_52t (h.a_pos _ h.mem0) hβ0 K

/-- **`ass:nlbeta`(i): two-sided bound** (`twoSided`) on any part of `Θ'` with `a ∈ [a_l,a_u]`, `β ∈ [0,β_u]`,
`τ ∈ [τ_l,τ_u]`, every nuisance value. -/
theorem twoSided_52t (h : MaternOn_52t P Θ') {al au βu τl τu : ℝ} (hal : 0 < al) {θ : Fin 3 → ℝ} (hθ : θ ∈ Θ')
    (ha : al ≤ θ 1) (hau : θ 1 ≤ au) (hβ : 0 ≤ θ 2) (hβu : θ 2 ≤ βu) (hτl : τl ≤ θ 0) (hτu : θ 0 ≤ τu)
    (η : P2Vec r) (ω : E) :
    Real.exp τl * max au 1 ^ (-βu) * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) ≤ Real.exp (P.ℓ θ η ω) ∧
      Real.exp (P.ℓ θ η ω) ≤ Real.exp τu * (2 / min al 1) ^ βu * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) := by
  rw [h.iβ, h.ell θ hθ]
  exact matern_twoSided_52t hal ha hau hβ hβu hτl hτu ω

/-- **`ass:F`(i)** (`Fβ`, `Fj`) on `Θ'`, every nuisance value. -/
theorem F1_52t (h : MaternOn_52t P Θ') {al B : ℝ} (hal : 0 < al) {θ : Fin 3 → ℝ} (hθ : θ ∈ Θ')
    (ha : al ≤ θ 1) (hB : |θ 2| ≤ B) (η : P2Vec r) (ω : E) :
    |P.Dℓ θ η ω (Pi.single P.iβ 1) + Real.log (1 + ‖ω‖ ^ 2)| ≤ |1 - θ 1| / min 1 al ∧
      ∀ j, j ≠ P.iτ → j ≠ P.iβ →
        |P.Dℓ θ η ω (Pi.single j 1)| ≤ B * (2 * (1 + 1 / al)) * GaussianLean.R1.wP 2 ω := by
  rw [h.Dℓ_eq_52t hθ]
  obtain ⟨h1, h2⟩ := matern_F1_52t (d := d) hal ha hB ω
  refine ⟨by rw [h.iβ]; exact h1, fun j hjτ hjβ => ?_⟩
  rw [h.iτ] at hjτ
  rw [h.iβ] at hjβ
  have hj : j = 1 := by fin_cases j <;> simp_all
  subst hj; exact h2

/-- **`ass:F`(ii), the derivative** (`D2`) with `D2ℓ = mD2ℓ`, on `Θ'`, every nuisance value. -/
theorem D2_52t (h : MaternOn_52t P Θ') {θ : Fin 3 → ℝ} (hθ : θ ∈ Θ') (η : P2Vec r) (ω : E) (a : Fin 3) :
    HasFDerivAt (fun t => P.Dℓ t η ω (Pi.single a 1)) (mD2ℓ θ ω a) θ := by
  have hpos : 0 < θ 1 + ‖ω‖ ^ 2 := by have := h.a_pos θ hθ; positivity
  refine (hasFDerivAt_mDℓ hpos a).congr_of_eventuallyEq
    (Filter.eventually_of_mem (h.isOpen.mem_nhds hθ) fun t ht => ?_)
  show P.Dℓ t η ω (Pi.single a 1) = mDℓ t ω (Pi.single a 1)
  rw [h.Dℓ_eq_52t ht]

/-- **`ass:F`(ii), the bounds** (`F2jk`, `F2jβ`, `F2ββ`) for `D2ℓ = mD2ℓ`; the second derivatives involving `τ`
vanish. -/
theorem F2_52t (h : MaternOn_52t P Θ') {al B : ℝ} (hal : 0 < al) {θ : Fin 3 → ℝ} (ha : al ≤ θ 1)
    (hB : |θ 2| ≤ B) (ω : E) :
    (∀ j k : Fin 3, j ≠ P.iτ → j ≠ P.iβ → k ≠ P.iτ → k ≠ P.iβ →
      |mD2ℓ θ ω j (Pi.single k 1)| ≤
        (B + 1) * (2 * (1 + 1 / al)) ^ 2 * (GaussianLean.R1.wP 2 ω * GaussianLean.R1.wP 2 ω)) ∧
    (∀ j : Fin 3, j ≠ P.iτ → j ≠ P.iβ →
      |mD2ℓ θ ω j (Pi.single P.iβ 1)| ≤ 2 * (1 + 1 / al) * GaussianLean.R1.wP 2 ω ∧
      |mD2ℓ θ ω P.iβ (Pi.single j 1)| ≤ 2 * (1 + 1 / al) * GaussianLean.R1.wP 2 ω) ∧
    mD2ℓ θ ω P.iβ (Pi.single P.iβ 1) = 0 := by
  obtain ⟨h11, h12, h21, h22, -⟩ := matern_F2_52t (d := d) hal ha hB ω
  rw [h.iτ, h.iβ]
  refine ⟨fun j k hj1 hj2 hk1 hk2 => ?_, fun j hj1 hj2 => ?_, h22⟩
  · have hj : j = 1 := by fin_cases j <;> simp_all
    have hk : k = 1 := by fin_cases k <;> simp_all
    subst hj; subst hk; exact h11
  · have hj : j = 1 := by fin_cases j <;> simp_all
    subst hj; exact ⟨h12, h21⟩

/-- **`|∇_ω log f| ≤ C(1+|ω|)^{-1}`** (`gradω`) on `Θ'`, every nuisance value. -/
theorem gradω_52t (h : MaternOn_52t P Θ') {al : ℝ} (hal : 0 < al) {θ : Fin 3 → ℝ} (hθ : θ ∈ Θ')
    (ha : al ≤ θ 1) (η : P2Vec r) (ω : E) :
    ∃ G : E →L[ℝ] ℝ, HasFDerivAt (P.ℓ θ η) G ω ∧ ‖G‖ ≤ 2 * |θ 2| * (2 + 1 / al) * (1 + ‖ω‖)⁻¹ := by
  obtain ⟨G, hG, hGn⟩ := matern_gradω_52t (d := d) hal ha ω
  have e : P.ℓ θ η = mEll θ := funext fun ω => h.ell θ hθ η ω
  exact ⟨G, e ▸ hG, hGn⟩

end MaternOn_52t

end MLEJets.Bridge.MaternNlBetaR52t

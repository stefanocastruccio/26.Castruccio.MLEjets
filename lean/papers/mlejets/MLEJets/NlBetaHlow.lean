import MLEJets.NlBetaJetLower
import MLEJets.NlBetaBlock
import MLEJets.NlBetaConcl
import MLEJets.Bridge.P2NoisyCov

/-!
# `prop:nlbeta`(a): `hlow` of `nlbeta_infoConcl` from the jet-block bound and the noise decoupling

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a), end of *Lower bound*:

> "In direction `v`, `s_v = v'_τ + v_β s_β^{(K')} + Σ_a v_as_a` with `v'_τ = v_τ + 2v_β log M`, a linear change with
> bounded inverse. […] gives `vᵀIₙv ≥ cB(v) ≥ c{(v_τ²+v_β²)N_n^d + Σ_a v_a²∫_{|ω|≤N_n}m_a²}`. Proposition
> `prop:nlnoise` (last sentence) decouples the noise variance, and Assumption `ass:infoeps` follows as for
> Proposition `prop:nlorders`."

* `sum_sq_le_centred`: `Σ_bv_b² ≤ (2Λ² + 2)(c_v² + (Σ_{b≠τ}|v_b|)²)` for `c_v = v_τ + λv_β`, `|λ| ≤ Λ` (the bounded
  inverse of the linear change `v'_τ = v_τ + λv_β`).
* **`hlow_of_jet`**: from the jet-block bound `c'(c_v² + Σ_v²)K'^d ≤ vᵀIₙv` (`nlbeta_jet_lower`), `K'_n ≥ c_KN_n`,
  `I_{n,ee} ≥ c_e n_obs` and the decoupling `|I_{n,ae} + I_{n,ea}| ≤ 2δ(N_n^d n_obs)^{1/2}` for every `δ > 0`
  eventually (`prop:nlnoise`), the weighted lower bound `c''Σ_av_a²w_{n,a} ≤ vᵀIₙv` with `w_{n,a} = N_n^d` on the jet
  and `w_{n,e} = n_obs` (`quad_lower_add_coord`).
* **`nlbeta_infoConcl_of_jet`**: `NlBetaInfoConcl` on the noisy model from these inputs and the diagonal upper
  bounds of the coordinates other than `τ^c`, `β` (`nlbeta_infoConcl`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology Matrix

/-- `Σ_bv_b² ≤ (2Λ² + 2)(c_v² + (Σ_{b≠τ}|v_b|)²)` for `c_v = v_τ + λv_β`, `|λ| ≤ Λ`, `τ ≠ β`. -/
lemma sum_sq_le_centred {q : ℕ} (iτ iβ : Fin q) (hτβ : iτ ≠ iβ) (u : Fin q → ℝ) {lam Λ : ℝ} (hlam : |lam| ≤ Λ) :
    ∑ b, u b ^ 2 ≤ (2 * Λ ^ 2 + 2) *
      ((u iτ + lam * u iβ) ^ 2 + (∑ b ∈ Finset.univ.erase iτ, |u b|) ^ 2) := by
  set S := (∑ b ∈ Finset.univ.erase iτ, |u b|) ^ 2
  have h1 : ∑ b ∈ Finset.univ.erase iτ, u b ^ 2 ≤ S := by
    have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ.erase iτ) (f := fun b => |u b|)
      (fun b _ => abs_nonneg _)
    simpa only [sq_abs] using this
  have hβS : u iβ ^ 2 ≤ S := by
    refine le_trans ?_ h1
    have := Finset.single_le_sum (s := Finset.univ.erase iτ) (f := fun b => u b ^ 2)
      (fun b _ => sq_nonneg _) (Finset.mem_erase.2 ⟨hτβ.symm, Finset.mem_univ _⟩)
    exact this
  have hsplit : ∑ b, u b ^ 2 = u iτ ^ 2 + ∑ b ∈ Finset.univ.erase iτ, u b ^ 2 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have hl2 : lam ^ 2 ≤ Λ ^ 2 := by
    have := sq_abs lam ▸ pow_le_pow_left₀ (abs_nonneg lam) hlam 2; linarith
  have hτ : u iτ ^ 2 ≤ 2 * (u iτ + lam * u iβ) ^ 2 + 2 * Λ ^ 2 * u iβ ^ 2 := by
    have : u iτ = (u iτ + lam * u iβ) - lam * u iβ := by ring
    have h2 : u iτ ^ 2 ≤ 2 * (u iτ + lam * u iβ) ^ 2 + 2 * (lam * u iβ) ^ 2 := by
      nlinarith [sq_nonneg (u iτ + lam * u iβ + lam * u iβ)]
    have h3 : (lam * u iβ) ^ 2 ≤ Λ ^ 2 * u iβ ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hl2 (sq_nonneg _)
    linarith
  have hS0 : 0 ≤ S := sq_nonneg _
  have hc0 := sq_nonneg (u iτ + lam * u iβ)
  have hΛ := sq_nonneg Λ
  rw [hsplit]
  nlinarith

/-- **`hlow` from the jet-block bound and the noise decoupling** (see the module docstring). -/
theorem hlow_of_jet {q d : ℕ} (I : ℕ → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (iτ iβ : Fin q) (hτβ : iτ ≠ iβ)
    (N Kp nobs lam : ℕ → ℝ) (c : ℕ → (Fin (q + 1) → ℝ) → ℝ) {Λ cK c' ce : ℝ}
    (hc' : 0 < c') (hcK : 0 < cK) (hce : 0 < ce) (hN : ∀ n, 0 ≤ N n) (hnobs : ∀ n, 0 ≤ nobs n)
    (hc : ∀ n v, c n v = v (Fin.castSucc iτ) + lam n * v (Fin.castSucc iβ)) (hlam : ∀ n, |lam n| ≤ Λ)
    (hKp : ∀ᶠ n in atTop, cK * N n ≤ Kp n)
    (hjet : ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c' * ((c n v) ^ 2 + (∑ b ∈ Finset.univ.erase iτ, |v (Fin.castSucc b)|) ^ 2) * Kp n ^ d ≤
        v ⬝ᵥ (I n *ᵥ v))
    (hee : ∀ᶠ n in atTop, ce * nobs n ≤ I n (Fin.last q) (Fin.last q))
    (hcross : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ a, a ≠ Fin.last q →
      |I n a (Fin.last q) + I n (Fin.last q) a| ≤ 2 * δ * Real.sqrt (N n ^ d * nobs n)) :
    ∃ c'' : ℝ, 0 < c'' ∧ ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ,
      c'' * ∑ a, v a ^ 2 * Fin.lastCases (nobs n) (fun _ => N n ^ d) a ≤ v ⬝ᵥ (I n *ᵥ v) := by
  set M := 2 * Λ ^ 2 + 2
  have hM : 0 < M := by positivity
  set c₁ := c' * cK ^ d / M
  have hc₁ : 0 < c₁ := by positivity
  set δ := Real.sqrt (c₁ * ce / (4 * (q + 1)))
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hδ2 : δ ^ 2 * (Fintype.card (Fin (q + 1)) : ℝ) ≤ c₁ * ce / 4 := by
    rw [Real.sq_sqrt (by positivity), Fintype.card_fin]
    push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨min c₁ ce / 2, by positivity, ?_⟩
  filter_upwards [hKp, hjet, hee, hcross δ hδ] with n hKpn hjn heen hcn v
  set w : Fin (q + 1) → ℝ := fun a => Fin.lastCases (nobs n) (fun _ => N n ^ d) a
  have hw : ∀ a, 0 ≤ w a := fun a => by
    refine Fin.lastCases ?_ (fun b => ?_) a
    · simp only [w, Fin.lastCases_last]; exact hnobs n
    · simp only [w, Fin.lastCases_castSucc]; exact pow_nonneg (hN n) d
  have hwe : w (Fin.last q) = nobs n := by simp only [w, Fin.lastCases_last]
  have hwj : ∀ b : Fin q, w (Fin.castSucc b) = N n ^ d := fun b => by simp only [w, Fin.lastCases_castSucc]
  refine quad_lower_add_coord (I n) (Fin.last q) w hw hc₁ hce hδ.le (fun u hu => ?_) (by rw [hwe]; exact heen)
    (fun a ha => ?_) hδ2 v
  · -- the jet block in the weights `N^d`
    have hJ := hjn u hu
    rw [Fin.sum_univ_castSucc, hu]
    simp only [hwj, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
    have hsq := sum_sq_le_centred iτ iβ hτβ (fun b => u (Fin.castSucc b)) (hlam n)
    rw [← hc n u] at hsq
    have hKd : (cK * N n) ^ d ≤ Kp n ^ d := pow_le_pow_left₀ (by have := hN n; positivity) hKpn d
    rw [mul_pow] at hKd
    have hN0 : 0 ≤ N n ^ d := pow_nonneg (hN n) d
    set Q := (c n u) ^ 2 + (∑ b ∈ Finset.univ.erase iτ, |u (Fin.castSucc b)|) ^ 2
    have hQ : 0 ≤ Q := by positivity
    calc c₁ * ∑ b : Fin q, u (Fin.castSucc b) ^ 2 * N n ^ d
        = c' * cK ^ d / M * (∑ b : Fin q, u (Fin.castSucc b) ^ 2) * N n ^ d := by
          rw [← Finset.sum_mul]; ring
      _ ≤ c' * cK ^ d / M * (M * Q) * N n ^ d := by
          gcongr
      _ = c' * Q * (cK ^ d * N n ^ d) := by field_simp
      _ ≤ c' * Q * Kp n ^ d := mul_le_mul_of_nonneg_left hKd (by positivity)
      _ ≤ _ := hJ
  · -- the cross entries
    obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 ha
    rw [hwj, hwe]
    exact hcn _ ha

namespace NlBetaFamily

variable {d q r : ℕ} (P : NlBetaFamily q r d) (L : ℕ → ℝ) (K : ℕ → ℕ)
  (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **`prop:nlbeta`(a) on the noisy model from the jet-block bound and the noise decoupling**: `NlBetaInfoConcl`
(`N_n = K_n^{1/(2β₀)}`) from `nlbeta_jet_lower`'s conclusion `hjet` (with `c_v = v_τ + λ_nv_β`, `|λ_n| ≤ Λ`,
`K'_n ≥ c_KN_n`), the noise information `I_{n,ee} ≥ c_e n` and the decoupling `hcross` (`prop:nlnoise`), and the
diagonal upper bounds `I_{n,bb} ≤ C N_n^d` of the jet coordinates other than `τ^c`, `β`; the noise coordinate's
upper bound `I_{n,ee} ≤ n/(2σ⁴)` is `nlnoise_finite`. -/
theorem nlbeta_infoConcl_of_jet (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (A : MLEJets.Bridge.P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop)
    (Kp lam : ℕ → ℝ) (c : ℕ → (Fin (q + 1) → ℝ) → ℝ) {Λ cK c' ce Cj : ℝ}
    (hc' : 0 < c') (hcK : 0 < cK) (hce : 0 < ce)
    (hc : ∀ n v, c n v = v (Fin.castSucc P.iτ) + lam n * v (Fin.castSucc P.iβ)) (hlam : ∀ n, |lam n| ≤ Λ)
    (hKp : ∀ᶠ n in atTop, cK * noiseFreq P.β0 (K n) ≤ Kp n)
    (hjet : ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
      c' * ((c n v) ^ 2 + (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) ^ 2) * Kp n ^ d ≤
        v ⬝ᵥ (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 *ᵥ v))
    (hee : ∀ᶠ n in atTop, ce * (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ) ≤
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.last q) (Fin.last q))
    (hcross : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ a, a ≠ Fin.last q →
      |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          a (Fin.last q) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.last q) a| ≤
        2 * δ * Real.sqrt (noiseFreq P.β0 (K n) ^ d * (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ)))
    (hupJ : ∀ᶠ n in atTop, ∀ b : Fin q, b ≠ P.iτ → b ≠ P.iβ →
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc b) (Fin.castSucc b) ≤ Cj * noiseFreq P.β0 (K n) ^ d) :
    NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d := by
  set C := P.noisyCov L K xd Δ hΔ σ0sq hσ
  set M := C.toModel A
  have hN : ∀ n, 0 ≤ noiseFreq P.β0 (K n) := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨c'', hc'', hlow⟩ := hlow_of_jet (fun n => M.Info n 0 M.η0) P.iτ P.iβ P.τβ
    (fun n => noiseFreq P.β0 (K n)) Kp (fun n => (M.N n : ℝ)) lam c hc' hcK hce hN (fun n => Nat.cast_nonneg _)
    hc hlam hKp hjet hee hcross
  set w : ℕ → Fin (q + 1) → ℝ := fun n a => Fin.lastCases (M.N n : ℝ) (fun _ => noiseFreq P.β0 (K n) ^ d) a
  have hw0 : ∀ n a, 0 ≤ w n a := fun n a => by
    refine Fin.lastCases ?_ (fun b => ?_) a
    · simp only [w, Fin.lastCases_last]; exact Nat.cast_nonneg _
    · simp only [w, Fin.lastCases_castSucc]; exact pow_nonneg (hN n) d
  refine P.nlbeta_infoConcl L K xd Δ hΔ σ0sq hσ hd hL hD hxD A hK w (C := max Cj (1 / (2 * σ0sq ^ 2))) hc''
    (fun n => by simp only [w, Fin.lastCases_castSucc]) (fun n => by simp only [w, Fin.lastCases_castSucc]) hw0
    hlow ?_
  filter_upwards [hupJ] with n hu a haτ haβ
  refine Fin.lastCases ?_ (fun b hτ hβ => ?_) a haτ haβ
  · intro _ _
    have h := (C.nlnoise_finite A n).1.2.1
    simp only [w, Fin.lastCases_last]
    have hle : M.Info n 0 M.η0 (Fin.last q) (Fin.last q) ≤ (M.N n : ℝ) / (2 * σ0sq ^ 2) := by
      have : C.σ0sq = σ0sq := rfl
      have he : C.e = Fin.last q := rfl
      rw [this, he] at h
      linarith
    refine hle.trans ?_
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
  · have hb1 : b ≠ P.iτ := fun h => hτ (by rw [h])
    have hb2 : b ≠ P.iβ := fun h => hβ (by rw [h])
    simp only [w, Fin.lastCases_castSucc]
    exact (hu b hb1 hb2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (hN n) d))

end NlBetaFamily

end MLEJets.NlBeta
